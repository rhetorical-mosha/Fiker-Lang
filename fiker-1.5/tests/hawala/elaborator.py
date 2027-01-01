"""فکر لینگ کا Elaborator

ہر سطر کا مطلب کھولتا ہے: پہلے «ہر، نہیں، اگر تو، اور، یا» میں، پھر NAND کی شکل میں۔
چاروں محصورات اور لائبریری کے لفظ بھی یہیں کھلتے ہیں۔ NAND والی شکل ہی 1 اور 0 والی شکل ہے:
    ہر ا ب ہے        ا × (1 − ب) = 0        ہر س: ایسا نہیں کہ ا ہو اور ب نہ ہو
    کوئی ا ب نہیں     ا × ب = 0              ہر س: ایسا نہیں کہ ا ہو اور ب ہو
    بعض ا ب ہیں       ا × ب ≠ 0              دوسری والی کی نفی
    بعض ا ب نہیں      ا × (1 − ب) ≠ 0        پہلی والی کی نفی
بات کا سچ ہونا یا دلیل کا درست ہونا یہ نہیں دیکھتا، وہ Kernel کا کام ہے۔

    python3 elaborator.py            خود سطریں لکھ کر آزمائیں
    python3 elaborator.py فائل.txt   پوری فائل پڑھیں

resolver.py، parser.py اور lexer.py اسی فولڈر میں ہوں، یا ساتھ والے اپنے اپنے فولڈروں میں۔
"""

import sys
from collections import Counter
from dataclasses import dataclass, field, fields, is_dataclass, replace
from enum import Enum
from itertools import chain, count
from pathlib import Path

for _name in ("resolver", "Resolver"):
    sys.path.append(str(Path(__file__).resolve().parent.parent / _name))

from resolver import Job, Name, resolve
from parser import (VARIABLES, And, Arithmetic, Assume, Claim, Compare, Constant, Equal, Every, If, Individual,
                    Introduction, Is, LibraryDefinition, LibraryUse, Listed, Negative, NoneOf, Not, Number, Or,
                    ParseError, Pi, Quantity, Question, Relation, RelationDefinition, Root, SomeOf, Therefore,
                    UnitDefinition, ValueDefinition, ValueQuestion, Variable, Word, WordDefinition)

# ---------------------------------------------------------------- چھوٹی سے چھوٹی بات


@dataclass(frozen=True)
class Holds:
    """نوع یا نسبت کا لگنا۔ «س بشر ہے» میں ایک چیز ہے، «س (أبو) ص» میں دو۔

    turned صرف یہ یاد رکھتا ہے کہ بات > سے لکھی گئی تھی، تاکہ ویسی ہی دکھے۔ برابری اور جانچ اسے نہیں دیکھتیں۔
    """
    name: Name
    sides: tuple
    turned: bool = field(default=False, compare=False, repr=False)


@dataclass(frozen=True)
class Same:
    """برابری۔ حساب اس کے اندر ویسا ہی رہتا ہے، اسے Evaluator کرے گا۔"""
    left: object
    right: object


ATOMS = (Holds, Same)

# چھوٹا ہونا بھی ایک نسبت ہے، مگر زبان کی اپنی، اس لیے ناموں کی فہرست میں نہیں آتی۔ «5 > 3» بھی اسی سے بنتا ہے: 3 < 5
LESS = Name("<", Job.RELATION, 2, 0)


def less(small, big, turned=False):
    return Holds(LESS, (small, big), turned)

# ---------------------------------------------------------------- ہر، نہیں، اگر تو، اور، یا


@dataclass(frozen=True)
class ForAll:
    """ہر س: ..."""
    variable: Variable
    body: object


@dataclass(frozen=True)
class No:
    body: object


@dataclass(frozen=True)
class IfThen:
    condition: object
    result: object


@dataclass(frozen=True)
class Both:
    """سب باتیں سچ ہیں۔"""
    parts: tuple


@dataclass(frozen=True)
class Either:
    """کم از کم ایک بات سچ ہے، سب بھی ہو سکتی ہیں۔"""
    parts: tuple


# ---------------------------------------------------------------- NAND


@dataclass(frozen=True)
class Nand:
    """گیٹ: ایسا نہیں کہ left اور right دونوں سچ ہوں۔

    right خالی ہو تو گیٹ کے دونوں سروں پر left ہی لگا ہے، اور اسی کو «نہیں» کہتے ہیں۔
    either صرف یہ یاد رکھتا ہے کہ گیٹ أوْ سے بنا، تاکہ ثبوت میں «یا» لکھا جائے۔ برابری اور جانچ اسے نہیں دیکھتیں۔
    """
    left: object
    right: object = None
    either: bool = field(default=False, compare=False, repr=False)


def to_gates(node):
    """«نہیں، اگر تو، اور، یا» کی جگہ NAND۔ «ہر» اور چھوٹی باتیں ویسی ہی رہتی ہیں۔"""
    match node:
        case ForAll(variable, body):
            return ForAll(variable, to_gates(body))
        case No(body):
            return opposite(to_gates(body))
        case IfThen(condition, result):
            return Nand(to_gates(condition), opposite(to_gates(result)))
        case Both(parts):
            *before, gate = map(to_gates, parts)
            for part in reversed(before):       # دونوں سچ: «ایسا نہیں کہ دونوں سچ ہوں» کی نفی
                gate = Nand(Nand(part, gate))
            return gate
        case Either(parts):
            *before, gate = map(to_gates, parts)
            for part in reversed(before):       # ایک تو سچ: ایسا نہیں کہ دونوں جھوٹ ہوں
                gate = Nand(opposite(part), opposite(gate), either=True)
            return gate
    return node


def opposite(node):
    """نفی۔ جس پر پہلے سے نفی ہو اس کی نفی ہٹ جاتی ہے، دو گیٹ نہیں لگتے۔"""
    if isinstance(node, Nand) and node.right is None:
        return node.left
    return Nand(node)


def negate(node):
    """پہلی شکل میں نفی۔ جس پر پہلے سے «نہیں» ہو اس کا «نہیں» ہٹ جاتا ہے۔"""
    return node.body if isinstance(node, No) else No(node)


# ---------------------------------------------------------------- جواب


class Role(Enum):
    DEFINITION = "تعریف"
    VALUE = "قیمت"
    CLAIM = "حکم"
    ASSUME = "فرض"
    THEREFORE = "نتیجہ"
    QUESTION = "سوال"
    ASK = "قیمت کا سوال"
    INTRODUCTION = "تعارف"
    UNIT = "اکائی"
    LIBRARY = "لائبریری کا لفظ"


@dataclass(frozen=True)
class Meaning:
    """ایک سطر کا مطلب۔ تعریف سے کئی باتیں بنتی ہیں، باقی حکم والی سطروں سے ایک۔
    قیمت کے سوال، تعارف، اکائی اور لائبریری کے لفظ کی سطر سے کوئی بات نہیں بنتی۔"""
    line: int
    role: Role
    facts: tuple                        # ہر، نہیں، اگر تو، اور، یا کی شکل میں
    gates: tuple                        # وہی باتیں، اسی ترتیب سے، NAND کی شکل میں
    fixed: tuple = ()                   # فرضٌ اور إذنْ میں آنے والے ویری ایبل، ان پر «ہر» نہیں لگتا
    asked: object = None                # قیمت کے سوال میں وہ حساب جس کی قیمت پوچھی گئی، تب facts خالی ہے
    modality: str = ""                  # حکم یا فرض کے شروع میں لکھی جہت، ورنہ خالی
    told: Name = None                   # تعارف، اکائی یا لائبریری والی سطر جس نام کو بتاتی ہے
    unit: tuple = ()                    # اکائی والی سطر: (عدد، بنیادی اکائی کا نام)


@dataclass(frozen=True)
class Elaborated:
    lines: list                         # ہر ٹھیک سطر کا Meaning
    names: list                         # Resolver والی فہرست
    errors: list


# ---------------------------------------------------------------- ایک سطر


def variables_in(node):
    """سب ویری ایبل، لکھنے کی ترتیب میں۔ جو دو بار آیا وہ دو بار ملتا ہے۔"""
    found, waiting = [], [node]
    while waiting:
        match waiting.pop():
            case Variable() as variable:
                found.append(variable)
            case Not(inner) | Negative(inner) | Root(inner) | Is(inner):
                waiting.append(inner)
            case (If(left, right) | Equal(left, right) | Compare(_, left, right)
                  | Arithmetic(_, left, right)):
                waiting += [left, right]
            case Relation(_, parts) | And(parts) | Or(parts) | Listed(parts) | LibraryUse(_, parts):
                waiting += parts
    return sorted(found, key=lambda variable: variable.place.piece)


def every(variables, body):
    for variable in reversed(list(variables)):
        body = ForAll(variable, body)
    return body


def filled(node, args):
    """لائبریری کے مطلب میں خالی جگہ کی جگہ دی ہوئی چیز۔ خالی جگہ وہ Word ہے جس کے اعراب کی فہرست خالی ہو۔"""
    if isinstance(node, Word) and not node.marks:
        return args[node.letters]
    if isinstance(node, tuple):
        return tuple(filled(part, args) for part in node)
    if is_dataclass(node):
        return replace(node, **{f.name: filled(getattr(node, f.name), args) for f in fields(node)})
    return node


def _is(value, digits):
    return isinstance(value, Number) and value.digits == digits


class Wrong(Exception):
    """سطر کا مطلب نہیں بن سکتا۔ node وہ جگہ ہے جہاں غلطی ہے۔"""

    def __init__(self, node, message):
        super().__init__(message)
        self.node, self.message = node, message


class LineElaborator:
    """ایک سطر کا مطلب کھولتا ہے۔

    ویری ایبل کا «ہر» سطر کے شروع میں لگتا ہے۔ ایک صورت الگ ہے: کوئی جملہ لا سے شروع ہو اور
    ویری ایبل اسی جملے کے اندر ہی آیا ہو، تو «ہر» لا کے اندر لگتا ہے، یوں لا اس کی بھی نفی کرتا ہے۔
    پوری سطر وَ سے جڑی ہو تو ہر حصے کا «ہر» اپنا ہے، جیسے وہ حصے الگ الگ سطروں میں لکھے ہوں۔
    """

    def __init__(self, line, name, reserved=()):
        self.line = line
        self.name = name                # ڈھانچے کے لفظ سے فہرست والا نام
        self.reserved = reserved        # لائبریری کے مطلبوں میں لکھے ویری ایبل، یہ حرف كللُ کو نہیں ملتے
        self.total = Counter()          # جن ویری ایبل پر «ہر» لگنا ہے، اور ہر ایک کتنی بار آیا
        self.spare = iter(())           # كللُ کے لیے خالی حرف

    def run(self):
        match self.line:
            case WordDefinition():
                return self.meaning(Role.DEFINITION, self.word_definition())
            case RelationDefinition():
                return self.meaning(Role.DEFINITION, self.relation_definition())
            case ValueDefinition(constant, value):
                return self.meaning(Role.VALUE, [Same(constant, self.named(value))])
            case Claim(statement):
                return self.meaning(Role.CLAIM, [self.closed(statement)])
            case Question(statement):
                return self.meaning(Role.QUESTION, [self.closed(statement)])
            case ValueQuestion(value, line):
                return Meaning(line, Role.ASK, (), (), asked=self.named(value))
            case Assume(statement):
                return self.same_thing(Role.ASSUME, statement)
            case Therefore(statement):
                return self.same_thing(Role.THEREFORE, statement)
            case Introduction(name, _, line):
                return Meaning(line, Role.INTRODUCTION, (), (), told=self.name(name))
            case UnitDefinition(unit, number, base, line):
                return Meaning(line, Role.UNIT, (), (), told=self.name(unit), unit=(number, self.name(base)))
            case LibraryDefinition(name, _, _, line):
                return Meaning(line, Role.LIBRARY, (), (), told=self.name(name))

    def meaning(self, role, facts, fixed=()):
        return Meaning(self.line.line, role, tuple(facts), tuple(map(to_gates, facts)), fixed,
                       modality=getattr(self.line, "modality", ""))

    def same_thing(self, role, statement):
        """فرضٌ اور إذنْ: ویری ایبل پورے ثبوت میں وہی ایک چیز ہے، اس لیے اس پر «ہر» نہیں لگتا۔"""
        variables = tuple(dict.fromkeys(variables_in(statement)))
        return self.meaning(role, [self.closed(statement, outside=variables)], variables)

    # تعریف، دونوں طرف سے

    def word_definition(self):
        """بشر ہے تو جنس اور ہر فصل ہے، اور جس میں یہ سب ہوں وہ بشر ہے۔"""
        line = self.line
        self.reserve(())
        thing = self.new_variable(line.word)
        word, *parts = [self.holds(w, thing) for w in (line.word, line.genus, *line.differences)]
        back = word
        for part in reversed(parts):
            back = IfThen(part, back)
        return [ForAll(thing, fact) for fact in (*(IfThen(word, part) for part in parts), back)]

    def relation_definition(self):
        """نسبت ہے تو مطلب ہے، اور مطلب ہے تو نسبت ہے۔"""
        line = self.line
        relation = Holds(self.name(line.name), line.sides)
        meaning = self.closed(line.meaning, outside=line.sides)
        return [every(line.sides, IfThen(relation, meaning)), every(line.sides, IfThen(meaning, relation))]

    # حکم

    def closed(self, statement, outside=()):
        """پورا حکم، جس کے ہر ویری ایبل پر «ہر» لگ چکا ہے۔ outside والے ویری ایبل کھلے رہتے ہیں۔"""
        self.reserve({*variables_in(statement), *outside, *self.reserved})
        if isinstance(statement, And):
            return Both(tuple(self.whole(part, outside) for part in statement.parts))
        return self.whole(statement, outside)

    def whole(self, statement, outside):
        self.total = Counter(v for v in variables_in(statement) if v not in outside)
        body, still_open = self.statement(statement)
        return every((v for v in still_open if v in self.total), body)

    def statement(self, node):
        """(مطلب، اس کے اندر کے ویری ایبل جن پر ابھی «ہر» نہیں لگا اور وہ کتنی بار آئے)"""
        match node:
            case Not(inner):
                body, seen = self.statement(inner)
                here = [v for v in seen if seen[v] == self.total[v]]
                return No(every(here, body)), Counter({v: seen[v] for v in seen if v not in here})
            case If(condition, result):
                condition, seen = self.statement(condition)
                result, more = self.statement(result)
                return IfThen(condition, result), seen + more
            case Or(parts, Every() as subject):
                body = self.one_every(subject, parts)
            case And(parts) | Or(parts):
                bodies, seen = zip(*map(self.statement, parts))
                return (Both if isinstance(node, And) else Either)(bodies), sum(seen, Counter())
            case Is(subject, kind, denied):
                body = self.simple(kind, (subject,), denied, Job.KIND)
            case Relation(name, sides, denied):
                body = self.simple(name, sides, denied, Job.RELATION)
            case Equal(left, right):
                body = self.equal(left, right)
            case Compare(sign, left, right):
                left, right = self.named(left), self.named(right)
                body = less(left, right) if sign == "<" else less(right, left, turned=True)
            case LibraryUse():
                body = self.expand_word(node)
        return body, Counter(variables_in(node))

    def simple(self, word, sides, denied, job):
        """نوع یا نسبت کا حکم۔ لا پہلے فریق کے بعد لکھا جاتا ہے، اس لیے اسی ترتیب سے لگتا ہے:
        پہلے فریق کے كللُ یا بعضُ کی نفی نہیں ہوتی، بعد والے فریقوں کے كللُ کی ہوتی ہے۔"""
        things = [self.new_variable(side.kind) if isinstance(side, (Every, SomeOf, NoneOf)) else self.named(side)
                  for side in sides]
        body = Holds(self.named_as(word, job), tuple(things))
        for at in reversed(range(len(sides))):
            if at == 0 and denied:
                body = No(body)
            side, thing = sides[at], things[at]
            match side:
                case Every(kind):
                    body = ForAll(thing, IfThen(self.holds(kind, thing), body))
                case SomeOf(kind):
                    body = self.some_of(thing, self.holds(kind, thing), body)
                case NoneOf(kind):
                    body = self.none_of(thing, self.holds(kind, thing), body)
        return body

    def none_of(self, thing, subject, body):
        """لا شيءَ: ا × ب = 0۔ جو بھی ا ہے وہ ب نہیں۔"""
        return ForAll(thing, IfThen(subject, negate(body)))

    def some_of(self, thing, subject, body):
        """بعضُ: ا × ب ≠ 0، یعنی «کوئی نہیں» کی نفی۔"""
        return No(self.none_of(thing, subject, body))

    def one_every(self, subject, parts):
        """كللُ عددٍ زوجٌ أوْ فردٌ: «ہر» ایک ہی بار لگتا ہے، پھر اسی ایک چیز پر «یا» والی بات آتی ہے۔"""
        thing = self.new_variable(subject.kind)
        found = [self.holds(part.kind, thing) for part in parts]
        found = [No(one) if part.denied else one for part, one in zip(parts, found)]
        return ForAll(thing, IfThen(self.holds(subject.kind, thing), Either(tuple(found))))

    def holds(self, word, thing):
        """«چیز فلاں نوع ہے»۔ شيء بھی یہیں سے بنتا ہے، اس کے نام پر builtin لگا ہے۔"""
        return Holds(self.named_as(word, Job.KIND), (thing,))

    def named_as(self, word, job):
        """فہرست والا نام، جس کا کام job ہو۔ لائبریری کی خالی جگہ میں غلط چیز آئے تو یہاں پکڑی جاتی ہے۔"""
        name = self.name(word) if isinstance(word, Word) else None
        if name is None or name.job is not job:
            raise Wrong(word, f"یہاں {job.value} کا لفظ چاہیے")
        return name

    # لائبریری کا لفظ

    def expand_word(self, use):
        """لفظ کی جگہ اس کا مطلب، خالی جگہوں میں دی ہوئی چیزیں رکھ کر۔
        مطلب کے اپنے ویری ایبل پر «ہر» مطلب کے اندر ہی لگتا ہے۔"""
        word = self.name(use.name)
        line = word.definition
        if line is None:
            raise Wrong(use.name, f"{word.text} کی تعریف میں غلطی ہے، اس لیے اس کا مطلب نہیں کھل سکتا")
        if not isinstance(line.meaning, (Is, Relation, Equal, Compare, If, Not, And, Or, LibraryUse)):
            raise Wrong(use.name, f"{word.text} حساب کا لفظ ہے، اکیلا حکم نہیں بنتا")
        meaning = filled(line.meaning, dict(zip(line.holes, use.args)))
        given = set(variables_in(use))
        outer, self.total = self.total, Counter(v for v in variables_in(meaning) if v not in given)
        body, still_open = self.statement(meaning)
        body = every((v for v in still_open if v in self.total), body)
        self.total = outer
        return body

    # برابری: نوعوں کی ہو تو 1 اور 0 والی بات، ورنہ حساب

    def equal(self, left, right):
        """بشرٌ × حجرٌ = 0 منطق کی بات ہے، س + 3 = 5 حساب کی۔"""
        if not self.of_kinds(left) and self.of_kinds(right):
            left, right = right, left
        if not (self.of_kinds(left) and (self.of_kinds(right) or _is(right, "0") or _is(right, "1"))):
            left, right = self.named(left), self.named(right)
            return Same(left, right)
        thing = self.new_variable(self.first_word(left))
        one = self.quality(left, thing)
        if _is(right, "0"):
            if isinstance(one, Both):           # ا × ب = 0 وہی ہے جو لا شيءَ
                return self.none_of(thing, *one.parts)
            return ForAll(thing, negate(one))
        if _is(right, "1"):
            return ForAll(thing, one)
        two = self.quality(right, thing)
        for product, single in ((one, two), (two, one)):
            if isinstance(product, Both) and single in product.parts:     # ا × ب = ا، یعنی ہر ا ب ہے
                first, second = product.parts
                return ForAll(thing, IfThen(single, second if first == single else first))
        return ForAll(thing, Both((IfThen(one, two), IfThen(two, one))))

    def of_kinds(self, node):
        """صرف نوع کے لفظ، ×، «1 − » اور 1 سے بنا ہوا حساب، جس میں کم از کم ایک لفظ ہو۔"""
        match node:
            case Word():
                return self.name(node).job is Job.KIND
            case Arithmetic("×", left, right):
                if _is(left, "1"):
                    return self.of_kinds(right)
                return self.of_kinds(left) and (_is(right, "1") or self.of_kinds(right))
            case Arithmetic("−", left, right):
                return _is(left, "1") and self.of_kinds(right)
        return False

    def first_word(self, node):
        while isinstance(node, Arithmetic):
            node = node.right if isinstance(node.left, Number) else node.left
        return node

    def quality(self, node, thing):
        """نوعوں کا حساب ایک چیز کے بارے میں بات بن کر: × «اور» ہے، 1 − «نہیں»۔"""
        match node:
            case Arithmetic("×", left, right) if _is(left, "1"):
                return self.quality(right, thing)
            case Arithmetic("×", left, right) if _is(right, "1"):
                return self.quality(left, thing)
            case Arithmetic("×", left, right):
                return Both((self.quality(left, thing), self.quality(right, thing)))
            case Arithmetic("−", _, right):
                return negate(self.quality(right, thing))
        return self.holds(node, thing)

    def named(self, value):
        """حساب میں آئے لفظ کی جگہ فہرست والا نام، تاکہ Evaluator کو اس کی تعریف اور پیمانہ مل سکے۔"""
        match value:
            case Word():
                return self.name(value)
            case Quantity(number, kind):
                return Quantity(number, self.named(kind))
            case Arithmetic(sign, left, right):
                return Arithmetic(sign, self.named(left), self.named(right))
            case Negative(inner):
                return Negative(self.named(inner))
            case Root(inner):
                return Root(self.named(inner))
            case Listed(parts):
                return replace(value, parts=tuple(map(self.named, parts)))
        return value

    # كللُ کے لیے نیا حرف

    def reserve(self, written):
        """جو حرف سطر میں لکھے ہیں وہ كللُ کو نہیں ملتے، تاکہ دو چیزیں ایک نہ ہو جائیں۔"""
        taken = {variable.letter for variable in written}
        letters = chain(VARIABLES, (f"{VARIABLES[0]}{n}" for n in count(2)))
        self.spare = (letter for letter in letters if letter not in taken)

    def new_variable(self, word):
        return Variable(next(self.spare), word.place)


# ---------------------------------------------------------------- پوری عبارت


def elaborate(source):
    """پوری عبارت لیتا ہے، Elaborated دیتا ہے۔ اگلا مرحلہ یہی بلائے گا۔"""
    resolved = resolve(source)
    lines, errors = [], list(resolved.errors)
    reserved = tuple(v for word in resolved.library_words().values() for v in variables_in(word.definition.meaning))
    for line in resolved.lines:
        try:
            meaning = LineElaborator(line, resolved.name, reserved).run()
            describe(meaning)           # جو مطلب دکھایا نہ جا سکے وہ بھی یہیں پکڑا جائے
            lines.append(meaning)
        except RecursionError:
            errors.append(ParseError("بہت زیادہ شرطیں ایک دوسرے کے اندر ہیں", "", line.line, 1, 1))
        except Wrong as wrong:
            place = wrong.node.place
            errors.append(ParseError(wrong.message, place.text, place.line, place.column, place.piece))
    return Elaborated(lines, resolved.names, sorted(errors, key=lambda e: (e.line, e.piece)))


# ---------------------------------------------------------------- دکھانا

NOT_BE = {"ہے": "نہیں ہے", "ہو": "نہ ہو"}
LEVEL = {"+": 1, "−": 1, "×": 2, "÷": 2, "^": 3}
RAISED = str.maketrans("0123456789", "⁰¹²³⁴⁵⁶⁷⁸⁹")


def say(node, be="ہے"):
    """مطلب اردو میں، دونوں شکلوں کے لیے۔ «ایسا نہیں کہ» کے بعد «ہے» کی جگہ «ہو» آتا ہے۔"""
    text = ""
    while True:
        match node:
            case Same() | Holds(Name(text="<")) if be == "ہے":
                return text + _atom(node)               # = اور < خود «ہے» کا کام کرتے ہیں
            case Holds() | Same():
                return f"{text}{_atom(node)} {be}"
            case No(body) | Nand(body, None) if isinstance(body, ATOMS):
                return f"{text}{_atom(body)} {NOT_BE[be]}"
            case ForAll():
                letters = []
                while isinstance(node, ForAll):
                    letters.append(node.variable.letter)
                    node = node.body
                text += f"ہر {'، '.join(letters)}: "
            case IfThen(condition, result):
                text += f"اگر {_part(condition, 'ہے')} تو "
                node, be = result, "ہے"
            case Both(parts) | Either(parts):
                word = " اور " if isinstance(node, Both) else " یا "
                return text + word.join([_part(part, be) for part in parts])
            case Nand(Nand(), None):
                return text + " اور ".join([_part(part, be) for part in _together(node)])
            case No(body) | Nand(body, None):
                text += "ایسا نہیں کہ "
                node, be = body, "ہو"
            case Nand(left, right):
                parts = _together(left) + _together(right)
                return f"{text}ایسا نہیں کہ " + " اور ".join([_part(part, "ہو") for part in parts])


def _part(node, be):
    """بڑے جملے کا ایک ٹکڑا۔ چھوٹی بات یا اس کی نفی سیدھی لکھی جاتی ہے، باقی [ ] میں۔"""
    match node:
        case Holds() | Same() | No(Holds() | Same()) | Nand(Holds() | Same(), None):
            return say(node, be)
    return f"[{say(node, be)}]"


def _together(node):
    """NAND کی نفی کا مطلب ہے کہ دونوں باتیں سچ ہیں، اس لیے دونوں الگ الگ ملتی ہیں۔"""
    parts, waiting = [], [node]
    while waiting:
        match waiting.pop():
            case Nand(Nand(left, right), None):
                waiting += [right, left]
            case part:
                parts.append(part)
    return parts


def _atom(node):
    if isinstance(node, Same):
        return f"{_term(node.left)} = {_term(node.right)}"
    if node.name is LESS:
        small, big = map(_term, node.sides)
        return f"{big} > {small}" if node.turned else f"{small} < {big}"
    first, *others = map(_term, node.sides)
    return f"{first} ({node.name.text}) {'، '.join(others)}" if others else f"{first} {node.name.text}"


def _term(value):
    """حساب، عدد یا نام، ویسا ہی جیسا زبان میں لکھا جاتا ہے۔"""
    match value:
        case Name():
            return value.text
        case Quantity(number, kind):
            return f"{number.digits} {kind.text}"
        case Number():
            return value.digits
        case Individual():
            return f"'{value.name}'"
        case Constant() | Variable():
            return value.letter
        case Pi():
            return "π"
        case Listed(parts):
            return f"({'، '.join(map(_term, parts))})"
        case Negative(inner):
            text = _inside(inner, 2)
            return f"−({text})" if text.startswith("−") else f"−{text}"
        case Root(inner):
            return f"√{_inside(inner, 3)}"
        case Arithmetic("^", base, Number(times)):
            text = _inside(base, 3)
            return (f"({text})" if isinstance(base, Root) else text) + times.translate(RAISED)
    level, pieces = LEVEL[value.sign], []
    while isinstance(value, Arithmetic) and LEVEL[value.sign] == level:
        pieces += [_inside(value.right, level), value.sign]
        value = value.left
    return " ".join([_inside(value, level), *reversed(pieces)])


def _inside(value, level):
    """جس حساب کا نشان level سے زیادہ مضبوط نہ ہو وہ بریکٹ میں آتا ہے۔ 10/3 جیسا عدد بھی، کیونکہ وہ تقسیم ہے۔
    قوت اور جذر کے ساتھ منفی بھی۔"""
    loose = (isinstance(value, Arithmetic) and LEVEL[value.sign] <= level
             or isinstance(value, Number) and "/" in value.digits
             or isinstance(value, (Negative, Number)) and level == LEVEL["^"] and _term(value).startswith("−"))
    return f"({_term(value)})" if loose else _term(value)


def describe(meaning):
    """ایک سطر کا پورا مطلب۔ دونوں شکلیں ایک جیسی پڑھی جائیں تو ایک ہی بار لکھی جاتی ہے۔"""
    rows = [f"سطر {meaning.line}، {meaning.role.value}"]
    if meaning.fixed:
        letters = "، ".join(variable.letter for variable in meaning.fixed)
        rows[0] += f" ({letters}: پورے ثبوت میں وہی ایک چیز)"
    for fact, gate in zip(meaning.facts, meaning.gates):
        rows.append(f"  مطلب: {say(fact)}")
        if say(gate) != say(fact):
            rows.append(f"  گیٹ: {say(gate)}")
    if meaning.asked:
        rows.append(f"  مطلب: {_term(meaning.asked)} کی قیمت کیا ہے")
    match meaning.role:
        case Role.INTRODUCTION:
            rows.append(f"  مطلب: {meaning.told.text} {meaning.told.job.value} ہے")
        case Role.UNIT:
            number, base = meaning.unit
            rows.append(f"  مطلب: 1 {meaning.told.text} = {number.digits} {base.text}")
        case Role.LIBRARY:
            rows.append(f"  مطلب: {meaning.told.text} نیا لفظ ہے")
    if meaning.modality:
        rows.append(f"  جہت: {meaning.modality}")
    return "\n".join(rows)


def show(source):
    result = elaborate(source)
    for meaning in result.lines:
        print(describe(meaning))
    for error in result.errors:
        print("غلطی:", error)


def main():
    if len(sys.argv) > 1:
        with open(sys.argv[1], encoding="utf-8-sig") as f:
            show(f.read())
        return
    print("سطریں لکھیں۔ خالی سطر پر سب کا مطلب آئے گا۔ بند کرنے کے لیے شروع میں ہی خالی سطر چھوڑیں۔")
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
