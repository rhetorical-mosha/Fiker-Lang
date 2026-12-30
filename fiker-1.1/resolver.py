"""فکر لینگ کا Resolver

سب سطریں ملا کر دیکھتا ہے: ہر لفظ کو اس کی تعریف سے جوڑتا ہے، اور ناموں کی فہرست بناتا ہے۔
دور والی تعریف، دوسری تعریف، اور ایک لفظ کے دو کام پکڑتا ہے۔ بات کا سچ ہونا Kernel دیکھے گا۔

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

from parser import (And, Arithmetic, Assume, Claim, Compare, Constant, Equal, Every, If, Individual, Is, Listed,
                    Negative, Not, Or, ParseError, Question, Relation, RelationDefinition, Root, Therefore,
                    ValueDefinition, ValueQuestion, Word, WordDefinition, outline, parse)

# ---------------------------------------------------------------- نام


class Job(Enum):
    """نام کا کام۔ جنس اور فصل بھی نوع میں گنے جاتے ہیں، کیونکہ تینوں ایک ہی طرح کے لفظ ہیں۔"""
    KIND = "نوع"
    RELATION = "نسبت"
    CONSTANT = "کانسٹنٹ"
    INDIVIDUAL = "فرد"


@dataclass(eq=False)
class Name:
    """فہرست کا ایک نام۔ یہ نام جہاں جہاں آیا، سب جگہ سے یہی ایک چیز ملتی ہے۔"""
    text: str
    job: Job
    sides: int                          # نسبت کے فریق، باقی ناموں میں 0
    line: int                           # کام اور فریق اس سطر سے طے ہوئے
    defined: int = 0                    # تعریف والی سطر، 0 ہو تو تعریف نہیں ہے
    definition: object = None           # تعریف کا ڈھانچہ، تعریف میں غلطی ہو تو خالی
    made_of: tuple = ()                 # تعریف میں آنے والے نام


class Found(NamedTuple):
    """ایک سطر میں کسی نام کا ایک بار آنا۔"""
    node: object
    job: Job
    sides: int = 0


def found_in(line):
    """سطر کے سب نام، لکھنے کی ترتیب میں۔ ویری ایبل اور عدد نام نہیں گنے جاتے۔"""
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
            case Every(kind):
                found.append(Found(kind, Job.KIND))
            case Constant() as constant:
                found.append(Found(constant, Job.CONSTANT))
            case Individual() as individual:
                found.append(Found(individual, Job.INDIVIDUAL))
    return sorted(found, key=lambda item: item.node.place.piece)


def new_name(line):
    """سطر جس نام کی تعریف کرتی ہے۔ تعریف والی سطر نہ ہو تو None۔"""
    match line:
        case WordDefinition():
            return line.word
        case RelationDefinition():
            return line.name
        case ValueDefinition():
            return line.constant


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
        """ڈھانچے کا کوئی لفظ، کانسٹنٹ یا فرد دیں تو فہرست میں اس کا نام ملتا ہے۔"""
        return self.links[node.place.line, node.place.piece]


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
        """تعریف ہو تو کام اور فریق اسی سے طے ہوتے ہیں، ورنہ اس سطر سے جہاں نام پہلی بار آیا۔"""
        for line in self.lines:
            new = new_name(line)
            for item in self.found[line.line]:
                if item.node is new:
                    self.add(item, defined=line.line)
        for line in self.lines:
            for item in self.found[line.line]:
                self.add(item)

    def add(self, item, defined=0):
        key = self.key(item.node)
        if key and key not in self.names:
            self.names[key] = Name(_show(key), item.job, item.sides, item.node.place.line, defined)

    # جانچ

    def check(self, line):
        """اعراب، کام، فریق اور دوسری تعریف۔"""
        new = new_name(line)
        for node, job, sides in self.found[line.line]:
            name = self.name(node)
            if name is None:
                words = "، ".join(f"{_show(w)} (سطر {w.place.line})" for w in self.unclear[node])
                self.fail(line, node, f"سے کون سا لفظ مراد ہے؟ ان حروف کے کئی لفظ ہیں: {words}۔ اندر کا اعراب بھی لکھیں")
                continue
            where = "اسی سطر" if name.line == line.line else f"سطر {name.line}"
            if job is not name.job:
                self.fail(line, node, f"یہاں {job.value} ہے، مگر {where} میں {name.job.value}۔ "
                                      "ایک لفظ کا ایک ہی کام ہوتا ہے، دوسری چیز کے لیے الگ لفظ لکھیں")
            elif sides != name.sides:
                self.fail(line, node, f"یہاں {sides} فریقوں کے ساتھ ہے، مگر {where} میں {name.sides} کے ساتھ۔ "
                                      "ایک نسبت کے فریق ہر جگہ اتنے ہی ہوتے ہیں")
            elif node is new and name.defined != line.line:
                self.fail(line, node,
                          f"کی قیمت {where} میں رکھی جا چکی ہے، کانسٹنٹ کی قیمت پھر نہیں بدلتی"
                          if job is Job.CONSTANT else
                          f"کی تعریف {where} میں آ چکی ہے، ایک لفظ کی ایک ہی تعریف ہوتی ہے")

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


def resolve(source):
    """پوری عبارت لیتا ہے، Resolved دیتا ہے۔ اگلا مرحلہ یہی بلائے گا۔"""
    return Resolver(*parse(source)).run()


# ---------------------------------------------------------------- دکھانا


def _show(node):
    """نام جیسا لکھا گیا، آخری اعراب کے بغیر۔"""
    return node.letter if isinstance(node, Constant) else outline(node)[0]


def describe(name):
    """فہرست کی ایک سطر۔"""
    if name.job is Job.INDIVIDUAL:
        return f"{name.text}: فرد"
    text = f"{name.text}: {name.job.value}"
    if name.job is Job.RELATION:
        text += f"، {name.sides} فریق"
    constant = name.job is Job.CONSTANT
    if name.definition:
        text += f"، {'قیمت' if constant else 'تعریف'} سطر {name.defined} میں"
        return text + (f" ({'، '.join(part.text for part in name.made_of)} سے)" if name.made_of else "")
    if name.defined:
        return text + f"، سطر {name.defined} میں غلطی ہے"
    return text + ("، قیمت نہیں رکھی" if constant else "، بنیادی لفظ")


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
