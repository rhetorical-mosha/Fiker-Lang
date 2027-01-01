"""فکر لینگ کا Resolver

سب سطریں ملا کر دیکھتا ہے: ہر لفظ کو اس کی تعریف سے جوڑتا ہے، اور ناموں کی فہرست بناتا ہے۔
ہر لفظ اور فرد استعمال سے پہلے بتایا گیا ہو (تعارف یا تعریف سے)۔ کانسٹنٹ والے حرفوں اور شيء کا تعارف نہیں ہوتا۔
دور والی تعریف، دوسری تعریف، اور ایک لفظ کے دو کام پکڑتا ہے، اور لائبریری کے لفظوں کی فہرست رکھتا ہے۔
بات کا سچ ہونا Kernel دیکھے گا۔

    python3 resolver.py            خود سطریں لکھ کر آزمائیں
    python3 resolver.py فائل.txt   پوری فائل پڑھیں

parser.py اور lexer.py اسی فولڈر میں ہوں، یا ساتھ والے parser اور lexer نام کے فولڈروں میں۔
"""

import sys
from collections import defaultdict, deque
from dataclasses import dataclass
from enum import Enum
from itertools import combinations
from pathlib import Path
from typing import NamedTuple

for _name in ("parser", "Parser"):
    sys.path.append(str(Path(__file__).resolve().parent.parent / _name))

from parser import (CATEGORIES, And, Arithmetic, Assume, Claim, Compare, Constant, Equal, Every, If,
                    Individual, Introduction, Is, LibraryDefinition, LibraryUse, Listed, Negative, NoneOf, Not, Or,
                    ParseError, Quantity, Question, Relation, RelationDefinition, Root, SomeOf, Therefore,
                    UnitDefinition, ValueDefinition, ValueQuestion, Word, WordDefinition, outline, parse)

# ---------------------------------------------------------------- نام


class Job(Enum):
    """نام کا کام۔ جنس اور فصل بھی نوع میں گنے جاتے ہیں، کیونکہ تینوں ایک ہی طرح کے لفظ ہیں۔"""
    KIND = "نوع"
    RELATION = "نسبت"
    CONSTANT = "کانسٹنٹ"
    INDIVIDUAL = "فرد"
    MEASURE = "پیمانہ"
    UNIT = "اکائی"
    LIBRARY = "لائبریری کا لفظ"


THING = "THING"                                                 # شيء، زبان کا اپنا لفظ
CATEGORY_JOBS = dict(zip(CATEGORIES, (Job.KIND, Job.INDIVIDUAL, Job.RELATION, Job.MEASURE)))
# حساب اور گنتی میں آنے والا لفظ ان میں سے کوئی بھی ہو سکتا ہے، اس لیے وہاں کام طے نہیں کیا جاتا
COUNTED = (Job.KIND, Job.MEASURE, Job.UNIT)
# جن کاموں کا تعارف لازمی نہیں
FREE = (Job.CONSTANT,)


@dataclass(eq=False)
class Name:
    """فہرست کا ایک نام۔ یہ نام جہاں جہاں آیا، سب جگہ سے یہی ایک چیز ملتی ہے۔"""
    text: str
    job: Job
    sides: int                          # نسبت کے فریق یا لائبریری کے لفظ کی خالی جگہیں، باقی ناموں میں 0
    line: int                           # کام اور فریق اس سطر سے طے ہوئے
    defined: int = 0                    # تعریف والی سطر، 0 ہو تو تعریف نہیں ہے
    definition: object = None           # تعریف کا ڈھانچہ، تعریف میں غلطی ہو تو خالی
    made_of: tuple = ()                 # تعریف میں آنے والے نام
    introduced: int = 0                 # پہلی بار بتانے والی سطر (تعارف یا تعریف)، 0 ہو تو نہیں بتایا گیا
    dimension: str = ""                 # اکائی کا بنیادی پیمانہ، DIMENSIONS میں سے
    builtin: bool = False               # زبان کا اپنا لفظ (شيء)


class Found(NamedTuple):
    """ایک سطر میں کسی نام کا ایک بار آنا۔"""
    node: object
    job: Job                            # None: گنتی یا حساب میں آیا لفظ، COUNTED میں سے کوئی
    sides: int = 0


def found_in(line):
    """سطر کے سب نام، لکھنے کی ترتیب میں۔ ویری ایبل، عدد، قسم کا لفظ اور خالی جگہیں نام نہیں گنے جاتے۔"""
    holes = line.holes if isinstance(line, LibraryDefinition) else ()
    found, waiting = [], [line]
    while waiting:
        match waiting.pop():
            case WordDefinition(word, genus, differences):
                found += [Found(w, Job.KIND) for w in (word, genus, *differences)]
            case RelationDefinition(name, sides, meaning):
                found.append(Found(name, Job.RELATION, len(sides)))
                waiting.append(meaning)
            case ValueDefinition(constant, value):
                waiting += [constant, value]
            case Introduction(name, category):
                job = CATEGORY_JOBS.get(category.letters, Job.UNIT)     # باقی قسمیں بنیادی پیمانے ہیں
                found.append(Found(name, job))
            case UnitDefinition(unit, _, base):
                found += [Found(unit, Job.UNIT), Found(base, None)]
            case LibraryDefinition(name, _, meaning):
                found.append(Found(name, Job.LIBRARY, len(holes)))
                waiting.append(meaning)
            case LibraryUse(name, args):
                found.append(Found(name, Job.LIBRARY, len(args)))
                waiting += args
            case Claim(asked) | Assume(asked) | Therefore(asked) | Question(asked) | ValueQuestion(asked):
                waiting.append(asked)
            case Not(inner) | Negative(inner) | Root(inner):
                waiting.append(inner)
            case (If(left, right) | Equal(left, right) | Compare(_, left, right)
                  | Arithmetic(_, left, right)):
                waiting += [left, right]
            case And(parts) | Or(parts) | Listed(parts):
                waiting += parts
            case Is(subject, kind):
                found.append(Found(kind, Job.KIND))
                waiting.append(subject)
            case Relation(name, sides):
                found.append(Found(name, Job.RELATION, len(sides)))
                waiting += sides
            case Every(kind) | SomeOf(kind) | NoneOf(kind):
                found.append(Found(kind, Job.KIND))
            case Quantity(_, kind):
                found.append(Found(kind, None))
            case Word() as word:                # حساب میں لفظ، یا لائبریری کے لفظ کی چیز
                found.append(Found(word, None))
            case Constant() as constant:
                found.append(Found(constant, Job.CONSTANT))
            case Individual() as individual:
                found.append(Found(individual, Job.INDIVIDUAL))
    found = [item for item in found if not (isinstance(item.node, Word) and item.node.letters in holes)]
    return sorted(found, key=lambda item: item.node.place.piece)


def new_name(line):
    """سطر جس نام کی تعریف کرتی ہے۔ تعریف والی سطر نہ ہو تو None۔ تعارف تعریف نہیں ہے۔"""
    match line:
        case WordDefinition():
            return line.word
        case RelationDefinition() | LibraryDefinition():
            return line.name
        case UnitDefinition():
            return line.unit
        case ValueDefinition():
            return line.constant


def told_name(line):
    """سطر جس نام کو بتاتی ہے: تعارف یا تعریف والا نام، ورنہ None۔"""
    return line.name if isinstance(line, Introduction) else new_name(line)


# ---------------------------------------------------------------- اعراب سے لفظ پہچاننا


def _agree(a, b):
    """دونوں ایک ہی لفظ ہو سکتے ہیں: جس حرف پر دونوں میں اعراب لکھا ہے، ایک جیسا ہے۔"""
    return all(not x or not y or x == y for x, y in zip(a.marks, b.marks))


def _fuller(a, b):
    """a میں b والے سب اعراب ہیں اور کچھ زیادہ بھی۔"""
    return a.marks != b.marks and all(not y or x == y for x, y in zip(a.marks, b.marks))


def meanings(words):
    """ہر لکھائی سے کون سا لفظ مراد ہے: (طے ہو گئیں، طے نہیں ہوئیں)

    كَتِبٌ اور كِتَبٌ دو الگ لفظ ہیں۔ صرف كتبٌ لکھا ہو تو وہ ان میں سے کوئی بھی ہو سکتا ہے،
    اس لیے طے نہیں ہوتا۔ دونوں میں سے ایک ہی موجود ہو تو كتبٌ وہی ہے۔
    """
    alike = defaultdict(list)
    for word in dict.fromkeys(words):
        alike[word.letters].append(word)
    clear, unclear = {}, {}
    for group in alike.values():
        for word in group:
            near = [w for w in group if _agree(w, word)]
            if all(_agree(a, b) for a, b in combinations(near, 2)):
                marks = tuple(max(pair) for pair in zip(*(w.marks for w in near)))
                fullest = max(near, key=lambda w: sum(map(bool, w.marks)))
                clear[word] = Word(word.letters, marks, fullest.place)
            else:
                unclear[word] = [w for w in near if w != word and not any(_fuller(x, w) for x in near)]
    return clear, unclear


# ---------------------------------------------------------------- غلطی اور جواب


@dataclass(frozen=True)
class ResolveError(ParseError):
    """پچھلے مرحلوں کی غلطی جیسی ہی شکل میں۔"""


@dataclass(frozen=True)
class Resolved:
    lines: list                         # Parser کے ڈھانچے، غلطی والی سطروں کے بغیر
    names: list                         # سب نام، پہلی بار آنے کی ترتیب میں
    errors: list
    links: dict                         # (سطر، ٹکڑا) سے نام

    def name(self, node):
        """ڈھانچے کا کوئی لفظ، کانسٹنٹ یا فرد دیں تو فہرست میں اس کا نام ملتا ہے۔
        قسم کے لفظ (نوعٌ) اور خالی جگہ کے حرف نام نہیں ہیں۔"""
        return self.links[node.place.line, node.place.piece]

    def kind_of(self, node):
        """نام کی قسم: نوع، فرد، نسبت، پیمانہ، اکائی، کانسٹنٹ یا لائبریری کا لفظ۔"""
        return self.name(node).job

    def library_words(self):
        """عبارت میں بتائے گئے لائبریری کے لفظ، {لکھائی: نام}۔ مطلب name.definition میں ہے۔"""
        return library_words(self.names)


# ---------------------------------------------------------------- Resolver


class Resolver:
    """پہلے سب سطروں کے نام جمع ہوتے ہیں، پھر جانچ ہوتی ہے۔ اس لیے تعریف کہیں بھی لکھی جا سکتی ہے۔"""

    def __init__(self, lines, errors):
        self.lines = lines
        self.found = {line.line: found_in(line) for line in lines}
        self.clear, self.unclear = meanings(
            item.node for items in self.found.values() for item in items if isinstance(item.node, Word))
        self.names = {}
        self.earlier = errors           # Lexer اور Parser کی غلطیاں
        self.errors = {}                # سطر سے اس کی غلطیاں
        self.used = set()               # جو نام کسی مانی ہوئی تعریف میں آ چکے

    def run(self):
        self.collect()
        for line in self.lines:
            self.check(line)
        for line in self.lines:
            self.check_introduced(line)
        for line in self.lines:
            if new_name(line) and line.line not in self.errors:
                self.define(line)
        links = {(number, item.node.place.piece): self.name(item.node)
                 for number, items in self.found.items() for item in items}
        return Resolved([line for line in self.lines if line.line not in self.errors],
                        [name for name in dict.fromkeys(links.values()) if name],
                        sorted(sum(self.errors.values(), self.earlier), key=lambda e: (e.line, e.piece)), links)

    def key(self, node):
        """نام کی پہچان۔ لفظ ہو تو پورے اعراب کے ساتھ، اور لفظ طے نہ ہو سکے تو None۔"""
        return self.clear.get(node) if isinstance(node, Word) else node

    def name(self, node):
        """فہرست والا نام، یا None۔"""
        return self.names.get(self.key(node))

    def fail(self, line, node, message):
        place = node.place
        error = ResolveError(message, place.text, place.line, place.column, place.piece)
        errors = self.errors.setdefault(line.line, [])
        if all((error.text, message) != (e.text, e.message) for e in errors):
            errors.append(error)        # ایک ہی بات ایک سطر میں دو بار نہیں بتائی جاتی

    # نام جمع کرنا

    def collect(self):
        """کام اور فریق پہلی بتانے والی سطر (تعارف یا تعریف) سے طے ہوتے ہیں،
        کسی نے نہ بتایا ہو تو اس سطر سے جہاں نام پہلی بار آیا۔"""
        for line in self.lines:
            told = told_name(line)
            for item in self.found[line.line]:
                if item.node is told:
                    self.add(item, line)
        for line in self.lines:
            for item in self.found[line.line]:
                self.add(item)

    def add(self, item, telling=None):
        """نام فہرست میں ڈالتا ہے۔ telling: وہ سطر جو اسے بتا رہی ہے۔"""
        key = self.key(item.node)
        if not key:
            return
        name = self.names.get(key)
        if name is None:
            builtin = isinstance(key, Word) and key.letters == THING
            job = item.job or Job.KIND
            name = self.names[key] = Name(_show(key), job, item.sides, item.node.place.line, builtin=builtin)
            if telling:
                name.introduced = telling.line
                if isinstance(telling, Introduction) and job is Job.UNIT:
                    name.dimension = telling.category.letters
        if not telling or item.job is not name.job:
            return                              # کام الگ ہو تو check بتائے گا
        if new_name(telling) is item.node and not name.defined:
            name.defined = telling.line
            if not name.sides:                  # تعارف میں نسبت کے فریق نہیں لکھے جاتے
                name.sides, name.line = item.sides, telling.line

    # جانچ

    def check(self, line):
        """اعراب، کام، فریق، دوسری تعریف اور دوسرا تعارف۔"""
        new, told = new_name(line), told_name(line)
        for node, job, sides in self.found[line.line]:
            name = self.name(node)
            if name is None:
                words = "، ".join(f"{_show(w)} (سطر {w.place.line})" for w in self.unclear[node])
                self.fail(line, node, f"سے کون سا لفظ مراد ہے؟ ان حروف کے کئی لفظ ہیں: {words}۔ اندر کا اعراب بھی لکھیں")
                continue
            where = "اسی سطر" if name.line == line.line else f"سطر {name.line}"
            if name.builtin and node is told:
                self.fail(line, node, "زبان کا اپنا لفظ ہے، اس کا تعارف یا تعریف نہیں لکھی جاتی")
            elif not (job is name.job or job is None and name.job in COUNTED):
                said = job.value if job else "گنتی یا حساب"
                self.fail(line, node, f"یہاں {said} ہے، مگر {where} میں {name.job.value}۔ "
                                      "ایک لفظ کا ایک ہی کام ہوتا ہے، دوسری چیز کے لیے الگ لفظ لکھیں")
            elif sides != name.sides and not (isinstance(line, Introduction) and node is told):
                if name.sides == 0 and name.job is Job.RELATION:
                    name.sides, name.line = sides, line.line     # تعارف کے بعد پہلا استعمال فریق طے کرتا ہے
                elif name.job is Job.LIBRARY:
                    self.fail(line, node, f"کو {name.sides} چیزیں چاہییں، یہاں {sides} ہیں")
                else:
                    self.fail(line, node, f"یہاں {sides} فریقوں کے ساتھ ہے، مگر {where} میں {name.sides} کے ساتھ۔ "
                                          "ایک نسبت کے فریق ہر جگہ اتنے ہی ہوتے ہیں")
            elif node is new and name.defined != line.line:
                self.fail(line, node,
                          f"کی قیمت سطر {name.defined} میں رکھی جا چکی ہے، کانسٹنٹ کی قیمت پھر نہیں بدلتی"
                          if job is Job.CONSTANT else
                          f"کی تعریف سطر {name.defined} میں آ چکی ہے، ایک لفظ کی ایک ہی تعریف ہوتی ہے")
            elif isinstance(line, Introduction) and node is told:
                self.check_introduction(line, name)
        if isinstance(line, UnitDefinition):
            self.check_unit(line)

    def check_introduction(self, line, name):
        if name.introduced != line.line:
            self.fail(line, line.name, f"سطر {name.introduced} میں بتایا جا چکا ہے، ہر چیز ایک بار بتائی جاتی ہے")
        elif line.category.letters == "فرد" and isinstance(line.name, Word):
            self.fail(line, line.name, "لفظ ہے، فرد کا نام ' ' میں لکھا جاتا ہے، جیسے 'زيد' : فردٌ")

    def check_unit(self, line):
        """اکائی کی بنیاد بھی اکائی (یا پیمانہ) ہو، اور دونوں ایک ہی بنیادی پیمانے کی۔"""
        unit, base = self.name(line.unit), self.name(line.base)
        if not unit or not base or not base.introduced:
            return                              # تعارف نہ ہو تو check_introduced بتائے گا
        if base.job not in (Job.UNIT, Job.MEASURE):
            self.fail(line, line.base, f"{base.job.value} ہے، اکائی کسی اکائی سے ہی بنتی ہے")
        elif unit.dimension and base.dimension and unit.dimension != base.dimension:
            self.fail(line, line.base, f"{base.dimension} کی اکائی ہے، اور {unit.text} {unit.dimension} کی")

    def check_introduced(self, line):
        """جو لفظ یا فرد اس سطر میں استعمال ہوا ہے، وہ اس سطر تک بتایا جا چکا ہو۔"""
        for node, job, _ in self.found[line.line]:
            name = self.name(node)
            if not name or name.builtin or name.job in FREE or node is told_name(line):
                continue
            if 0 < name.introduced <= line.line:
                continue
            if name.introduced:
                self.fail(line, node, f"سطر {name.introduced} میں بتایا گیا ہے، استعمال سے پہلے بتائیں")
            elif isinstance(line, UnitDefinition) and node is line.base:
                self.fail(line, node, f"کا تعارف نہیں۔ بنیادی اکائی پہلے بتائیں، جیسے {name.text}ٌ : طولٌ")
            elif name.job is Job.INDIVIDUAL:
                self.fail(line, node, f"کا تعارف نہیں۔ اوپر لکھیں: {name.text} : فردٌ")
            elif name.job is Job.RELATION:
                self.fail(line, node, f"کا تعارف نہیں۔ اوپر لکھیں: {name.text}ٌ : نسبةٌ، یا اس کی تعریف")
            else:
                self.fail(line, node, f"کا تعارف نہیں۔ اوپر لکھیں: {name.text}ٌ : نوعٌ، یا اس کی تعریف")

    # تعریف جوڑنا اور دور پکڑنا

    def define(self, line):
        """تعریف کو نام سے جوڑتا ہے۔ جو تعریف دور پورا کرے وہ نہیں جڑتی، اس لیے آگے دور نہیں ملتا۔"""
        new = new_name(line)
        name = self.name(new)
        parts = dict.fromkeys(self.name(item.node) for item in self.found[line.line] if item.node is not new)
        if name in self.used or name in parts:
            path = _loop(name, parts)
            if path:
                node = next(item.node for item in self.found[line.line]
                            if item.node is not new and self.name(item.node) is path[1])
                self.fail(line, node, _loop_message(path))
                return
        name.definition, name.made_of = line, tuple(parts)
        self.used.update(parts)
        if isinstance(line, UnitDefinition):
            name.dimension = name.dimension or self.name(line.base).dimension


def _loop(name, parts):
    """parts سے تعریفوں کے پیچھے چلتے ہوئے name تک کا سب سے چھوٹا راستہ۔ نہ ہو تو None۔"""
    came_from = dict.fromkeys(parts, name)
    waiting = deque(parts)
    while waiting:
        here = waiting.popleft()
        if here is name:
            path = [name]
            while len(path) == 1 or path[-1] is not name:
                path.append(came_from[path[-1]])
            return path[::-1]
        for part in here.made_of:
            if part not in came_from:
                came_from[part] = here
                waiting.append(part)


def _loop_message(path):
    what = "قیمت" if path[0].job is Job.CONSTANT else "تعریف"
    if len(path) == 2:
        return f"اپنی ہی {what} میں آیا ہے۔ {what} دوسری چیزوں سے ہوتی ہے"
    steps = "، ".join(f"{a.text} کی {what} میں {b.text} ہے (سطر {a.defined})" for a, b in zip(path, path[1:]))
    return f"سے دور بنتا ہے: {steps}"


def library_words(names):
    """ناموں میں سے لائبریری کے وہ لفظ جن کی تعریف مانی گئی، {لکھائی: نام}۔"""
    return {name.text: name for name in names if name.job is Job.LIBRARY and name.definition}


def resolve(source):
    """پوری عبارت لیتا ہے، Resolved دیتا ہے۔ اگلا مرحلہ یہی بلائے گا۔"""
    return Resolver(*parse(source)).run()


# ---------------------------------------------------------------- دکھانا


def _show(node):
    """نام جیسا لکھا گیا، آخری اعراب کے بغیر۔"""
    return node.letter if isinstance(node, Constant) else outline(node)[0]


def describe(name):
    """فہرست کی ایک سطر۔"""
    if name.builtin:
        return f"{name.text}: زبان کا لفظ"
    missing = "" if name.introduced or name.job in FREE else "، تعارف نہیں"
    if name.job is Job.INDIVIDUAL:
        return f"{name.text}: فرد{missing}"
    text = f"{name.text}: {name.job.value}"
    if name.job is Job.RELATION and name.sides:
        text += f"، {name.sides} فریق"
    if name.job is Job.LIBRARY:
        text += f"، {name.sides} خالی جگہیں"
    if name.dimension:
        text += f" ({name.dimension})"
    constant = name.job is Job.CONSTANT
    if name.definition:
        text += f"، {'قیمت' if constant else 'تعریف'} سطر {name.defined} میں"
        return text + (f" ({'، '.join(part.text for part in name.made_of)} سے)" if name.made_of else "")
    if name.defined:
        return text + f"، سطر {name.defined} میں غلطی ہے"
    return text + ("، قیمت نہیں رکھی" if constant else missing or "، بنیادی لفظ")


def show(source):
    result = resolve(source)
    for name in result.names:
        print(describe(name))
    for error in result.errors:
        print("غلطی:", error)


def main():
    if len(sys.argv) > 1:
        with open(sys.argv[1], encoding="utf-8-sig") as f:
            show(f.read())
        return
    print("سطریں لکھیں۔ خالی سطر پر سب کی جانچ ہوگی۔ بند کرنے کے لیے شروع میں ہی خالی سطر چھوڑیں۔")
    while True:
        lines = []
        try:
            while line := input("> ").strip():
                lines.append(line)
        except (EOFError, KeyboardInterrupt):
            print()
        if not lines:
            break
        show("\n".join(lines))


if __name__ == "__main__":
    main()
