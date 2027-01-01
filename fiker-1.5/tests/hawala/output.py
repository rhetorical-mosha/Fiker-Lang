"""فکر لینگ کا Output، مرحلہ 7: ہر سطر کا جواب، دلیل یا ایرر دکھانا

فائل چلائیں:      python3 output.py misal.txt
                  جواب سامنے آ جاتا ہے، اور فائل کے ساتھ misal.output.html بنتا ہے جو فون پر کھلتا ہے
خود لکھ کر دیکھیں: python3 output.py
پچھلے چھ مرحلے: evaluator، kernel، elaborator، resolver، parser اور lexer، ساتھ والے فولڈروں میں

Output خود کوئی فیصلہ نہیں کرتا۔ فیصلہ Kernel کا اور حساب Evaluator کا ہے، یہاں صرف دکھایا جاتا ہے۔
"""

import re
import sys
import unicodedata
from collections import Counter
from dataclasses import dataclass, fields, is_dataclass
from html import escape
from pathlib import Path

for _name in ("evaluator", "Evaluator"):
    sys.path.append(str(Path(__file__).resolve().parent.parent / _name))

from evaluator import NO_NUMBER, evaluate       # پہلے یہی، باقی مرحلوں کے فولڈر یہ ساتھ لاتا ہے
from elaborator import Role, Same
from kernel import SHOWN, Answer, few, numbers, proof_rows, text
from lexer import INVISIBLE
from parser import Constant, LibraryUse, parse
from resolver import Job, describe

ACCEPTED, REFUSED, ERROR = "قبول", "رد", "ایرر"

# ہر لفظ کا رنگ۔ ترتیب وہی ہے جس میں خلاصہ گنتا ہے۔
COLOURS = {ACCEPTED: "plain", "ثابت": "good", "ہاں": "good", "نہیں": "told", "قیمت": "told",
           "معلوم نہیں": "open", "ابھی طے نہیں": "open", REFUSED: "bad", ERROR: "bad"}


# «بعض» اندر سے «ایسا نہیں کہ ہر …» ہے۔ دو نوعوں والی سادہ بات کو سادہ جملہ بنا کر دکھایا جاتا ہے۔
# آگے «اور» یا «یا» ہو تو بات سادہ نہیں، اسے ویسا ہی رہنے دیا جاتا ہے۔
SOME = re.compile(r"ایسا نہیں کہ ہر (\w): اگر \1 ([^\s\[\]]+) ہے تو \1 ([^\s\[\]]+)( نہیں)? ہے(?! اور | یا )")


# ================================================================ جمع کرنا


@dataclass(frozen=True)
class Row:
    """ایک سطر اور اس کے بارے میں سب کچھ"""
    line: int
    source: str             # جیسی لکھی گئی
    word: str               # قبول، ثابت، رد، ہاں …
    role: str = ""          # حکم، نتیجہ، سوال … غلط لکھی سطر پر خالی
    means: str = ""         # جس بات کا جواب آیا، اردو میں
    value: object = None    # Evaluator کا Value
    notes: tuple = ()       # وجہ یا نوٹ
    figure: str = ""        # دلیل کی شکل اور ضرب کا نام، چار شکلوں میں سے ہو تو
    steps: tuple = ()       # دلیل: (بات، کہاں سے)
    general: str = ""       # ثبوت ختم ہونے پر جو ثابت رہا
    errors: tuple = ()
    marks: tuple = ()       # غلط ٹکڑے کی جگہ: (شروع، آخر)
    modality: str = ""      # جواب کی جہت: ضروری یا ہمیشہ، ورنہ خالی


@dataclass(frozen=True)
class Report:
    rows: list
    names: list             # ناموں کی فہرست، ہر نام کی ایک سطر

    def count(self):
        """(لفظ، گنتی)، صرف وہ لفظ جو آئے"""
        found = Counter(row.word for row in self.rows)
        return [(word, found[word]) for word in COLOURS if found[word]]

    def wrong(self):
        """وہ سطریں جنہیں ٹھیک کرنا ہے"""
        return [row.line for row in self.rows if COLOURS[row.word] == "bad"]

    def headline(self, show=str):
        """ایک جملے میں حال۔ show ہر سطر نمبر کو لکھتا ہے، صفحے پر وہ لنک بن جاتا ہے۔"""
        if not self.rows:
            return "کوئی سطر نہیں لکھی گئی۔"
        wrong = [show(line) for line in self.wrong()]
        if not wrong:
            return "کوئی ایرر نہیں۔"
        if len(wrong) > 6:
            return f"{len(wrong)} سطریں ٹھیک نہیں: {few(wrong)}۔"
        return f"سطر {numbers(wrong)} ٹھیک نہیں۔"


def report(source):
    """پوری عبارت لیتا ہے، Report دیتا ہے: ہر لکھی ہوئی سطر ایک بار، اپنے نمبر اور ترتیب سے۔"""
    result = evaluate(source)
    verdicts = {verdict.line: verdict for verdict in result.verdicts}
    values = {value.line: value for value in result.values}
    opened = _library_lines(source)
    rows = []
    for number, line in enumerate(unicodedata.normalize("NFC", source).splitlines(), 1):
        if line.strip("".join(INVISIBLE) + " \t"):
            errors = [error for error in result.errors if error.line == number]
            rows.append(_row(number, line.strip(), len(line) - len(line.lstrip()), verdicts.get(number),
                             values.get(number), errors, number in opened))
    return Report(rows, [_name(name, result.verdicts) for name in result.names])


def _name(name, verdicts):
    """ناموں کی فہرست کی ایک سطر۔ کانسٹنٹ کی قیمت : سے رکھی جاتی ہے، مگر ا = 5 لکھنے والا «قیمت نہیں رکھی» سے الجھے گا"""
    if name.job is Job.CONSTANT and not name.defined:
        for verdict in verdicts:
            for fact in verdict.facts if verdict.role is Role.CLAIM else ():
                if isinstance(fact, Same) and Constant(name.text, None) in (fact.left, fact.right):
                    return f"{name.text}: {name.job.value}، سطر {verdict.line} میں {text(fact)}"
    return describe(name)


def _library_lines(source):
    """وہ سطریں جن میں لائبریری کا لفظ استعمال ہوا"""
    def uses(node):
        if isinstance(node, LibraryUse):
            return True
        if isinstance(node, (tuple, list)):
            return any(map(uses, node))
        return is_dataclass(node) and any(uses(getattr(node, field.name)) for field in fields(node))

    return {line.line for line in parse(source)[0] if uses(line)}


def _row(number, line, margin, verdict, value, errors, library=False):
    marks = tuple(sorted({place for error in errors if (place := _place(error, line, margin))}))
    if not verdict:
        return Row(number, line, ERROR, errors=tuple(map(_said, errors)), marks=marks)
    answer = verdict.answer.value if verdict.answer else ACCEPTED
    if answer == REFUSED:               # Kernel یہی وجہ ایرر میں بھی لکھتا ہے، یہاں ایک بار کافی ہے
        errors = [error for error in errors if verdict.notes[0] not in error.message]
    role = Role.QUESTION if verdict.role is Role.ASK else verdict.role
    notes = tuple(unknown_reason(verdict, plainly(note)) for note in verdict.notes
                  if not value or note not in _worth(value))
    word = ERROR if errors and answer != REFUSED else answer
    means = opened_meaning(verdict) if library else _means(verdict)
    return Row(number, line, word, role.value, means, value, notes, str(verdict.figure or ""), _steps(verdict),
               plainly(text(verdict.general)) if verdict.general else "",
               tuple(plainly(_said(error)) for error in errors), marks,
               modality_text(verdict) if word != ERROR else "")


def plainly(said):
    """«ایسا نہیں کہ ہر س: اگر س ا ہے تو س ب نہیں ہے» کی جگہ «بعض ا ب ہے»"""
    return SOME.sub(lambda found: f"بعض {found[2]} {found[3]}{'' if found[4] else ' نہیں'} ہے", said)


def opened_meaning(verdict):
    """لائبریری کے لفظ والی سطر کا کھلا مطلب، تاکہ لفظ کا نام دھوکا نہ دے"""
    if not verdict.facts:
        return ""
    fact = plainly("؛ ".join(map(text, verdict.facts)))
    return f"کھلا مطلب: کیا {fact}؟" if verdict.role is Role.QUESTION else f"کھلا مطلب: {fact}"


def modality_text(verdict):
    """جواب کی جہت۔ رد اور «معلوم نہیں» کے ساتھ کوئی جہت نہیں دکھائی جاتی۔"""
    given = verdict.answer in (Answer.PROVED, Answer.YES, Answer.NO, Answer.FOUND)
    return SHOWN[verdict.modality] if given and verdict.modality else ""


def unknown_reason(verdict, note):
    """«معلوم نہیں» کے نیچے کی بات کو وجہ کہہ کر دکھانا"""
    return f"وجہ: {note}" if verdict.answer is Answer.UNKNOWN else note


def _means(verdict):
    """پوچھی یا نکالی گئی بات۔ سوال پوچھنے کی شکل میں رہتا ہے، ورنہ «نہیں» کے نیچے وہ جواب لگے گا"""
    if not verdict.answer or verdict.role is Role.ASK:      # قیمت کے سوال میں جواب خود قیمت ہے
        return ""
    fact = plainly("؛ ".join(map(text, verdict.facts)))
    return f"کیا {fact}؟" if verdict.role is Role.QUESTION else f"یعنی {fact}"


def _steps(verdict):
    """دلیل کے قدم: (بات، کہاں سے)۔ ہاں، نہیں اور قیمت ثبوت کے بغیر بھی آ سکتے ہیں۔"""
    if not verdict.proof:
        return ()
    return tuple((plainly(fact), why) for fact, why in proof_rows(verdict.proof))


def _said(error):
    """ایرر کی عبارت سطر نمبر کے بغیر، وہ ساتھ ہی لکھا ہوتا ہے"""
    rest = str(error).removeprefix(f"سطر {error.line}")
    return rest[2:] if rest[0] in "،:" else f"سطر{rest}"


def _place(error, line, margin):
    """غلط ٹکڑا سطر میں کہاں سے کہاں تک ہے، پوری سطر کی غلطی ہو تو None"""
    start = error.column - 1 - margin
    end = start + len(error.text)
    return (start, end) if error.text and line[start:end] == error.text else None


# ================================================================ سادہ لکھائی


def _total(result):
    many = len(result.rows)
    return f"{many} {'سطر' if many == 1 else 'سطریں'}: " + "، ".join(f"{count} {word}" for word, count in result.count())


def _worth(value):
    return value.text + (f"، تقریباً {value.approx}" if value.approx else "")


def _plain_row(row):
    yield (f"سطر {row.line}" + (f"، {row.role}" if row.role else "") + f": {row.word}"
           + (f"، {row.modality}" if row.modality else ""))
    yield f"  {row.source}"
    if row.value:
        yield f"  {_worth(row.value)}"
    yield from (f"  {line}" for line in (row.means, *row.errors, *row.notes, row.figure) if line)
    yield from (f"  {at}. {fact} ({why})" for at, (fact, why) in enumerate(row.steps, 1))
    if row.general:
        yield f"  ثبوت ختم۔ اب ثابت ہے: {row.general}"


def plain(result):
    """پوری رپورٹ عام سطروں میں"""
    parts = [result.headline() + (f"\n{_total(result)}" if result.rows else "")]
    parts += ["\n".join(_plain_row(row)) for row in result.rows]
    if result.names:
        parts.append("\n  ".join(["نام:", *result.names]))
    return "\n\n".join(parts)


# ================================================================ صفحہ

STYLE = """
:root { color-scheme: light dark; --page: #fbfaf7; --ink: #1d1f24; --soft: #666b75; --rule: #dedbd2; --wash: #fbeae7;
        --good: #17683a; --bad: #a92a1c; --open: #855300; --told: #1f55a5; }
@media (prefers-color-scheme: dark) {
  :root { --page: #15171b; --ink: #eceae4; --soft: #a0a5af; --rule: #32363e; --wash: #35201d;
          --good: #71cc93; --bad: #ff9d8c; --open: #e9b45c; --told: #93bbff; } }
* { box-sizing: border-box; }
body { margin: 0 auto; max-width: 44rem; padding: 1.25rem 1rem 3rem; background: var(--page); color: var(--ink);
       font: 1rem/1.9 "Noto Naskh Arabic", "Noto Sans Arabic", "Geeza Pro", Tahoma, Arial, sans-serif;
       overflow-wrap: break-word; }
h1 { margin: 0; font-size: 1rem; font-weight: 400; color: var(--soft); }
.headline { margin: 0; font-size: 1.6rem; font-weight: 700; line-height: 1.6; }
.total { margin: 0 0 1.25rem; } .total span { white-space: nowrap; }
.good b, b.good { color: var(--good); } .bad b, b.bad { color: var(--bad); }
.open b, b.open { color: var(--open); } .told b, b.told { color: var(--told); }
.plain b, b.plain { color: var(--soft); font-weight: 400; }
a { color: inherit; text-underline-offset: .3em; }
.row, .names { padding: .6rem .5rem; border-top: 1px solid var(--rule); scroll-margin-top: .5rem; }
.line { display: flex; gap: .5rem; align-items: baseline; }
.row.bad { background: var(--wash); }
.number, small, summary, .role { color: var(--soft); font-size: .875rem; } small { display: inline-block; }
.number { flex: 0 0 1.75rem; } .word { flex: none; }
.code { flex: 1; font-family: "Noto Naskh Arabic", "Scheherazade New", Amiri, "Geeza Pro", "Traditional Arabic", serif;
        font-size: 1.35rem; line-height: 2; }
.code u { text-decoration: underline wavy var(--bad) 2px; text-underline-offset: .35em; }
.more { margin-inline-start: 2.25rem; } .more p { margin: 0 0 .35rem; }
.value { font-size: 1.5rem; font-weight: 700; color: var(--told); }
summary { cursor: pointer; padding: .35rem 0; }
ol, ul { margin: 0; padding-inline-start: 1.5rem; } li { padding-bottom: .3rem; } li::marker { color: var(--soft); }
@media print { .row { break-inside: avoid; } }
"""


def _marked(row):
    """سطر کی عبارت، غلط ٹکڑوں کے نیچے لکیر کے ساتھ"""
    parts, at = [], 0
    for start, end in row.marks:
        parts += [escape(row.source[at:start]), f"<u>{escape(row.source[start:end])}</u>"]
        at = end
    return "".join(parts) + escape(row.source[at:])


def _numbers(worth):
    """عدد بائیں سے دائیں لکھا جاتا ہے۔ «3 یا −3» میں ہر عدد الگ، تاکہ پہلا جواب دائیں طرف ہی رہے"""
    return " یا ".join('<bdi' + ("" if one == NO_NUMBER else ' dir="ltr"') + f">{escape(one)}</bdi>" for one in worth.split(" یا "))


def _page_row(row):
    more = []
    if row.value:
        near = f" <small>تقریباً {_numbers(row.value.approx)}</small>" if row.value.approx else ""
        more.append(f'<p><span class="value">{_numbers(row.value.text)}</span>{near}</p>')
    more += [f"<p>{escape(line)}</p>" for line in (row.means, *row.errors, *row.notes, row.figure) if line]
    if row.steps:
        title = "الٹ کی دلیل" if row.word == REFUSED else "دلیل"
        steps = "".join(f"<li>{escape(fact)} <small>{escape(why)}</small></li>" for fact, why in row.steps)
        more.append(f"<details open><summary>{title}، {len(row.steps)} قدم</summary><ol>{steps}</ol></details>")
    if row.general:
        more.append(f"<p>ثبوت ختم۔ اب ثابت ہے: {escape(row.general)}</p>")
    return (f'<section class="row {COLOURS[row.word]}" id="line-{row.line}"><div class="line"><span class="number">{row.line}</span>'
            f'<span class="code">{_marked(row)}</span>'
            f'<span class="word"><span class="role">{row.role}</span> <b>{row.word}</b>'
            + (f"، {row.modality}" if row.modality else "") + '</span></div>'
            + (f'<div class="more">{"".join(more)}</div>' if more else "") + "</section>")


def page(result, title="فکر"):
    """پوری رپورٹ ایک HTML صفحے میں۔ باہر سے کچھ نہیں منگواتا، اس لیے انٹرنیٹ کے بغیر کھلتا ہے۔"""
    head = result.headline(lambda line: f'<a href="#line-{line}">{line}</a>')
    total = "، ".join(f'<span>{count} <b class="{COLOURS[word]}">{word}</b></span>' for word, count in result.count())
    names = "".join(f"<li>{escape(name)}</li>" for name in result.names)
    return "\n".join([
        '<!DOCTYPE html>', '<html lang="ur" dir="rtl">', '<head>', '<meta charset="utf-8">',
        '<meta name="viewport" content="width=device-width, initial-scale=1">',
        f"<title>{escape(title)}</title>", f"<style>{STYLE}</style>", "</head>", "<body>",
        f"<h1><bdi>{escape(title)}</bdi></h1>", f'<p class="headline">{head}</p>', f'<p class="total">{total}</p>',
        *map(_page_row, result.rows),
        f'<details class="names"><summary>نام، {len(result.names)}</summary><ul>{names}</ul></details>' if names else "",
        "</body>", "</html>", ""])


# ================================================================ چلانا


def read(path):
    """فائل کی عبارت، نہ پڑھی جائے تو صاف پیغام کے ساتھ رکنا"""
    try:
        return path.read_text(encoding="utf-8-sig")
    except UnicodeDecodeError:
        sys.exit(f"{path.name} سادہ عبارت کی فائل نہیں۔ اسے UTF-8 والی .txt فائل بنا کر رکھیں")
    except FileNotFoundError:
        sys.exit(f"{path} نام کی فائل نہیں ملی۔ نام اور فولڈر دیکھ لیں")
    except OSError as problem:
        sys.exit(f"{path} نہیں کھلی: {problem.strerror}")


def run(path):
    """فائل کا جواب سامنے لکھتا ہے اور صفحہ فائل کے ساتھ رکھتا ہے"""
    result = report(read(path))
    print(plain(result))
    target = path.with_name(f"{path.stem}.output.html")
    try:
        target.write_text(page(result, path.stem), encoding="utf-8")
        print(f"\nصفحہ: {target}")
    except OSError as problem:
        print(f"\nصفحہ نہیں بنا، {target} پر لکھا نہیں جا سکا: {problem.strerror}")


def main():
    if len(sys.argv) > 1:
        run(Path(sys.argv[1]))
        return
    print("سطریں لکھیں۔ خالی سطر پر سب کا جواب آئے گا۔ بند کرنے کے لیے شروع میں ہی خالی سطر چھوڑیں۔")
    while True:
        lines = []
        try:
            while line := input("> ").strip():
                lines.append(line)
        except (EOFError, KeyboardInterrupt):
            print()
        if not lines:
            break
        print(plain(report("\n".join(lines))))


if __name__ == "__main__":
    main()
