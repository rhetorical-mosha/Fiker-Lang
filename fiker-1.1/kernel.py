"""فکر لینگ کا Kernel

دیکھتا ہے کہ ہر نتیجہ (إذنْ) واقعی اوپر کی سطروں سے نکلتا ہے یا نہیں، اور سوال کا جواب دیتا ہے۔
مانے ہوئے نتیجے کے ساتھ دلیل آتی ہے، رد ہوئے نتیجے کے ساتھ وجہ۔ حساب Evaluator کا کام ہے۔

    python3 kernel.py            خود سطریں لکھ کر آزمائیں
    python3 kernel.py فائل.txt   پوری فائل پڑھیں

elaborator.py، resolver.py، parser.py اور lexer.py اسی فولڈر میں ہوں، یا ساتھ والے اپنے اپنے فولڈروں میں۔
"""

import sys
from collections import deque
from dataclasses import dataclass, field, replace as updated
from enum import Enum
from itertools import chain, count, islice
from pathlib import Path

for _name in ("elaborator", "Elaborator"):
    sys.path.append(str(Path(__file__).resolve().parent.parent / _name))

from elaborator import (LESS, Either, ForAll, Holds, IfThen, Nand, Role, Same, elaborate, less, opposite, say,
                        _atom as atom_text, _term as term_text, _together as together)
from resolver import Job
from parser import (VARIABLES, Arithmetic, Constant, Individual, Listed, Negative, Number, ParseError, Pi, Root, Variable,
                    _with_mark as with_mark)
from lexer import TANWIN_PESH, TANWIN_ZABAR

# ---------------------------------------------------------------- باتوں کی شکل
#
# Elaborator کی NAND والی شکل ہی چلتی ہے، صرف «ہر س» کے حرف کی جگہ گنتی آ جاتی ہے۔ یوں «ہر س: س جسم ہے»
# اور «ہر ص: ص جسم ہے» ایک ہی بات بن جاتے ہیں۔


@dataclass(frozen=True)
class Bound:
    """«ہر» کے اندر والی چیز۔ 0 سب سے قریب والے «ہر» کی ہے، 1 اس سے باہر والے کی۔"""
    index: int


COUNTED = (Arithmetic, Negative, Root, Pi, Listed)      # جن کا جواب calc نکالتا ہے
TERMS = (Individual, Constant, Variable, Number, *COUNTED)
FACTS = (ForAll, Nand, Holds, Same)
ZERO = Number("0", None)


def spare_letters(*nodes):
    """وہ ویری ایبل جو nodes میں کہیں کھلے نہیں، جتنے چاہییں۔"""
    used = {variable.letter for node in nodes for variable in variables(node)}
    letters = chain(VARIABLES, (f"{VARIABLES[0]}{n}" for n in count(2)))
    return (Variable(letter, None) for letter in letters if letter not in used)


def gate(left, right, either=False):
    """NAND۔ دونوں سروں پر ایک ہی بات ہو تو یہ «نہیں» ہے۔ either صرف دکھانے کے لیے ہے: گیٹ أوْ سے بنا تھا۔"""
    return opposite(left) if right is None or left == right else Nand(left, right, either)


def change(node, swap, depth=0):
    """نئی نقل۔ swap جس حصے کا بدل دے وہ بدل جاتا ہے، None دے تو اس کے اندر دیکھا جاتا ہے۔"""
    new = swap(node, depth)
    if new is not None:
        return new
    match node:
        case ForAll(variable, body):
            return ForAll(variable, change(body, swap, depth + 1))
        case Nand(left, right):
            return gate(change(left, swap, depth), right and change(right, swap, depth), node.either)
        case Holds(name, sides):
            return Holds(name, tuple([change(side, swap, depth) for side in sides]), node.turned)
        case Same(left, right):
            return Same(change(left, swap, depth), change(right, swap, depth))
        case Arithmetic(sign, left, right):
            return Arithmetic(sign, change(left, swap, depth), change(right, swap, depth))
        case Negative(value) | Root(value):
            return type(node)(change(value, swap, depth))
        case Listed(parts):
            return Listed(tuple([change(part, swap, depth) for part in parts]), None)
    return node


def inside(node):
    """اندر کے سب حصے، ہر ایک کے ساتھ یہ کہ وہ کتنے «ہر» کے اندر ہے۔"""
    waiting = [(node, 0)]
    while waiting:
        node, depth = waiting.pop()
        yield node, depth
        match node:
            case ForAll(_, body):
                waiting.append((body, depth + 1))
            case Nand(left, None) | Negative(left) | Root(left):
                waiting.append((left, depth))
            case Nand(left, right) | Same(left, right) | Arithmetic(_, left, right):
                waiting += [(right, depth), (left, depth)]
            case Holds(_, sides):
                waiting += [(side, depth) for side in (sides if node.turned else reversed(sides))]     # جیسے لکھا گیا
            case Listed(sides):
                waiting += [(side, depth) for side in reversed(sides)]


def things_in(fact):
    """نسبت، نوع اور برابری کے فریق، پورے پورے: √3 ÷ 2 ایک چیز ہے، اس کے اندر کے 3 اور 2 الگ چیزیں نہیں"""
    return [side for part, _ in inside(fact) if isinstance(part, (Same, Holds))
            for side in (part.sides if isinstance(part, Holds) else (part.left, part.right)) if isinstance(side, TERMS)]


def nameless(node, letters=()):
    """«ہر» کے حرفوں کی جگہ گنتی۔ letters باہر والے «ہر» کے حرف ہیں، قریب والا پہلے۔
    ایک عدد دو طرح لکھا ہو، جیسے 2 اور 2.0، تو وہ بھی ایک ہو جاتا ہے۔"""
    def swap(part, _):
        match part:
            case ForAll(variable, body):
                return ForAll(None, nameless(body, (variable.letter, *letters)))
            case Variable(letter) if letter in letters:
                return Bound(letters.index(letter))
            case Number(digits):
                start, _, end = digits.partition(".")
                return Number(".".join(filter(None, (start.lstrip("0") or "0", end.rstrip("0")))), None)
    return change(node, swap)


def put(body, term):
    """«ہر» والی بات ایک چیز پر۔"""
    return change(body, lambda part, depth: term if part == Bound(depth) else None)


def every(variable, fact):
    """ایک چیز والی بات سے «ہر» والی بات۔"""
    return ForAll(None, change(fact, lambda part, depth: Bound(depth) if part == variable else None))


def replace(node, old, new):
    return change(node, lambda part, _: new if part == old else None)


def variables(node):
    """کھلے ویری ایبل، یعنی جن پر «ہر» نہیں لگا، لکھنے کی ترتیب میں۔"""
    return list(dict.fromkeys(part for part, _ in inside(node) if isinstance(part, Variable)))


def whole(node):
    """کوئی گنتی ایسی نہیں جس کا «ہر» ہی نہ ہو۔"""
    return all(not isinstance(part, Bound) or part.index < depth for part, depth in inside(node))


# ================================================================ جانچنے والا حصہ
#
# پورے Kernel میں فیصلہ صرف یہیں ہوتا ہے۔ ثبوت قدموں کی فہرست ہے، اور قدم تبھی لکھا جاتا ہے جب وہ
# پلان کے چھ قاعدوں یا NAND گیٹ پر پورا اترے۔ نیچے ڈھونڈنے والا حصہ غلطی کرے تو قدم یہاں رد ہو جاتا ہے۔
#
# calc حساب کرنے والا ہے، اسے Evaluator دیتا ہے۔ حساب لے کر اس کا جواب اس کی ایک ہی مقرر شکل میں دیتا ہے، جیسے 8 یا
# 2 × √2، اور «3 < 5» لے کر سچ یا جھوٹ۔ جواب نہ نکلے تو None۔ وہ نہ ہو تو حساب کا کوئی قدم نہیں مانا جاتا۔ ہو تو ہر
# حساب یہاں دوبارہ کر کے دیکھا جاتا ہے۔
#
# laws جڑی ہوئی لائبریریوں کے قانون ہیں، جیسے الجبرا کا «س + ص = ص + س»۔ قانون کا حوالہ سطر کے حوالے جیسا ہے۔ اس سے
# آگے ہر قدم انہی چھ قاعدوں سے چلتا ہے، چاہے وہ لائبریری نے لکھا ہو۔


class Rule(Enum):
    LINE = "سطر"
    SUPPOSE = "مان لیا"
    ONE = "قاعدہ 1"                      # ہر سے ایک
    RESULT = "قاعدہ 2"                   # شرط پوری، نتیجہ لازم
    ABSURD = "قاعدہ 3"                   # خلف
    IF = "قاعدہ 4"                       # مان کر نکلا
    EVERY = "قاعدہ 5"                    # ایک سے ہر
    EQUAL = "قاعدہ 6"                    # برابر کی جگہ برابر
    SELF = "قاعدہ 6، ہر چیز اپنے برابر ہے"
    GATE = "گیٹ"                         # گیٹ جھوٹا ہو تو اس کی دونوں باتیں سچ ہیں
    SUM = "حساب"                         # صرف Evaluator کے ساتھ، جو calc دیتا ہے
    LAW = "قانون"                        # جڑی ہوئی لائبریری کا قانون


@dataclass(frozen=True)
class Given:
    """لائبریری کا ایک قانون۔"""
    library: str
    title: str                          # جیسا لائبریری میں لکھا ہے
    fact: object


@dataclass(frozen=True)
class Step:
    """ثبوت کا ایک قدم۔ uses پچھلے قدموں کے نمبر ہیں۔
    extra: سطر کا نمبر (LINE)، وہ چیز جس پر حکم لگا (ONE)، وہ ویری ایبل جس پر «ہر» لگا (EVERY)، یا قانون (LAW)۔
    note اور quiet صرف دکھانے کے لیے ہیں، جانچ انہیں نہیں دیکھتی: لائبریری کے لفظ، اور یہ کہ قدم الگ نہ دکھایا جائے۔"""
    fact: object
    rule: Rule
    uses: tuple = ()
    extra: object = None
    note: str = field(default="", compare=False)
    quiet: bool = field(default=False, compare=False)


class Refused(Exception):
    """قدم کسی قاعدے پر پورا نہیں اترا۔"""


def is_number(term, calc=None):
    """عدد، یا ایسا جذر جو آگے نہیں کھلتا، جیسے √2 یا 1 + √5۔"""
    return isinstance(term, Number) or calc is not None and isinstance(term, COUNTED) and calc(term) == term


def bare(term):
    """صفروں کی فہرست کی جگہ 0۔ الجبرا کا «0 × س = 0» پتوں پر بھی لگتا ہے، اس لیے (0، 0) اور 0 کو الگ نہیں کہا جاتا۔"""
    if isinstance(term, Listed):
        parts = tuple(map(bare, term.parts))
        return ZERO if all(part == ZERO for part in parts) else Listed(parts, None)
    return term


def by_sum(calc, fact):
    """حساب اپنے جواب کے برابر ہے (2 + 3 = 5)، یا دو جوابوں کی بات ہے: برابر نہیں، چھوٹا ہے، یا چھوٹا نہیں۔"""
    match fact:
        case Same(one, two):
            return one != two and any(calc(asked) == answer == calc(answer) for asked, answer in ((one, two), (two, one)))
        case Nand(Same(one, two), None):
            return is_number(one, calc) and is_number(two, calc) and None not in (one := calc(one), two := calc(two)) and bare(one) != bare(two)
        case Holds(name, sides) | Nand(Holds(name, sides), None) if name is LESS:
            return all(is_number(side, calc) for side in sides) and calc(less(*sides)) is isinstance(fact, Holds)
    return False


def exchanged(one, two, left, right):
    """دونوں باتیں ایک ہیں، سوائے اس کے کہ کہیں کہیں left کی جگہ right ہے یا right کی جگہ left۔"""
    if one == two or (one, two) in ((left, right), (right, left)):
        return True
    match one, two:
        case ForAll(_, body), ForAll(_, other):
            pairs = (body, other),
        case ((Nand(first, second), Nand(other, another)) | (Same(first, second), Same(other, another))):
            pairs = (first, other), (second, another)
        case Holds(name, sides), Holds(other, others) if name is other:
            pairs = zip(sides, others)
        case Listed(sides), Listed(others) if len(sides) == len(others):
            pairs = zip(sides, others)
        case Arithmetic(sign, first, second), Arithmetic(other_sign, other, another) if sign == other_sign:
            pairs = (first, other), (second, another)
        case (Negative(inner), Negative(other)) | (Root(inner), Root(other)):
            pairs = (inner, other),
        case _:
            return False
    return all(exchanged(*pair, left, right) for pair in pairs)


class Checker:
    """ثبوت کی کاپی۔ lines میں وہ سطریں ہیں جن کا حوالہ دیا جا سکتا ہے: نمبر سے باتیں۔ laws لائبریریوں کے قانون۔"""

    def __init__(self, lines, calc=None, laws=()):
        self.lines, self.calc, self.laws = lines, calc, laws
        self.steps = []
        self.rests = []                 # ہر قدم کن سطروں اور مانی ہوئی باتوں پر کھڑا ہے، قدموں کے نمبر

    def add(self, step):
        """درست قدم لکھ کر اس کا نمبر دیتا ہے، غلط پر Refused۔"""
        here = len(self.steps)
        if not isinstance(step.fact, FACTS) or not whole(step.fact) or not all(use in range(here) for use in step.uses):
            raise Refused(step)
        facts = [self.steps[use].fact for use in step.uses]
        rests = [self.rests[use] for use in step.uses]
        right, rest = self.judge(step, facts, rests, here)
        if not right:
            raise Refused(step)
        self.steps.append(step)
        self.rests.append(frozenset(rest))
        return here

    def judge(self, step, facts, rests, here):
        """(قدم درست ہے؟، کن قدموں پر کھڑا ہے)"""
        fact, rest = step.fact, frozenset().union(*rests)
        match step.rule, facts:
            case Rule.LINE, []:
                return fact in self.lines.get(step.extra, ()), {here}
            case Rule.SUPPOSE, []:
                return True, {here}
            case Rule.ONE, [ForAll(_, body)]:
                return isinstance(step.extra, TERMS) and whole(step.extra) and fact == put(body, step.extra), rest
            case Rule.RESULT, [Nand(left, right), known]:
                right = right or left
                return (known == left and fact == opposite(right)) or (known == right and fact == opposite(left)), rest
            case Rule.ABSURD, [supposed, one, two]:
                return (self.opens(step.uses[0]) and one == opposite(two) and fact == opposite(supposed),
                        (rests[1] | rests[2]) - {step.uses[0]})
            case Rule.IF, [supposed, result]:
                return self.opens(step.uses[0]) and fact == gate(supposed, opposite(result)), rests[1] - {step.uses[0]}
            case Rule.EVERY, [one]:
                free = [fact, *(self.steps[at].fact for at in rest)]
                return (isinstance(fact, ForAll) and isinstance(step.extra, Variable) and put(fact.body, step.extra) == one
                        and all(step.extra not in variables(node) for node in free)), rest
            case Rule.EQUAL, [Same(left, right), before]:
                return (exchanged(before, fact, left, right)
                        or replace(fact, left, right) == replace(before, left, right)), rest
            case Rule.SELF, []:
                return isinstance(fact, Same) and fact.left == fact.right, rest
            case Rule.GATE, [Nand(Nand(left, right), None)]:
                return fact in (left, right), rest
            case Rule.SUM, []:
                return self.calc is not None and by_sum(self.calc, fact), rest
            case Rule.LAW, []:
                return step.extra in self.laws and fact == step.extra.fact, rest
        return False, rest

    def opens(self, at):
        """یہ قدم خود کسی پر نہیں کھڑا، اس لیے اسے «اگر» بنا کر ثبوت سے نکالا جا سکتا ہے۔"""
        return self.steps[at].rule in (Rule.LINE, Rule.SUPPOSE)


@dataclass(frozen=True)
class Proof:
    """جانچا ہوا ثبوت۔ آخری قدم ہی نتیجہ ہے۔"""
    steps: tuple
    lines: tuple                        # جن سطروں پر کھڑا ہے


def check(lines, goal, steps, calc=None, laws=()):
    """پورا ثبوت پرکھتا ہے۔ کوئی مانی ہوئی بات کھلی رہ جائے یا آخر میں goal نہ ہو تو Refused۔"""
    book, last = Checker(lines, calc, laws), None
    for step in steps:
        last = book.add(step)
    if last is None or steps[last].fact != goal:
        raise Refused(goal)
    rest = [steps[at] for at in book.rests[last]]
    if any(step.rule is Rule.SUPPOSE for step in rest):
        raise Refused(goal)
    return Proof(tuple(steps), tuple(sorted({step.extra for step in rest})))


# ================================================================ دنیا: کون سی بات کہاں سچ ہے


@dataclass
class World:
    """چیزیں، ناموں کی چیزیں، اور یہ کہ کون سا حکم کس پر سچ ہے۔"""
    things: object
    names: dict = field(default_factory=dict)
    facts: dict = field(default_factory=dict)       # (نام، چیزیں) سے سچ یا جھوٹ
    unsaid: object = None                           # جو facts میں نہیں: None کا مطلب ابھی طے نہیں
    missing: object = None                          # پہلا حکم جس کے طے ہوئے بغیر جواب نہیں نکلا
    left: int = 0                                   # کتنے حکم اور دیکھے جا سکتے ہیں
    calc: object = None                             # حساب کرنے والا


class Tired(Exception):
    """تلاش کی حد پوری ہو گئی۔"""


def truth(node, world, given=()):
    """سچ، جھوٹ، یا None جب دنیا میں ابھی طے نہ ہو۔ given «ہر» کے اندر والی چیزیں ہیں۔"""
    match node:
        case Holds(name, sides):
            world.left -= 1
            if world.left < 0:
                raise Tired
            key = name, tuple([value(side, world, given) for side in sides])
            if name is LESS and world.calc and (answer := world.calc(Holds(*key))) is not None:
                return answer
            answer = world.facts.get(key, world.unsaid)
            if answer is None and world.missing is None:
                world.missing = key
            return answer
        case Nand(left, right):
            one = truth(left, world, given)
            if one is False:
                return True
            two = one if right is None else truth(right, world, given)
            if two is False:
                return True
            return None if one is None or two is None else False
        case ForAll(_, body):
            answer = True
            for thing in world.things:
                one = truth(body, world, (thing, *given))
                if one is False:
                    return False
                if one is None:
                    answer = None
            return answer
        case Same(left, right):
            return value(left, world, given) == value(right, world, given)


def value(term, world, given):
    if world.calc is None and term in world.names:
        return world.names[term]                        # حساب کے بغیر √3 ÷ 2 بھی بس ایک نام ہے
    match term:
        case Bound(index):
            return given[index]
        case Arithmetic(sign, left, right):
            term = Arithmetic(sign, value(left, world, given), value(right, world, given))
        case Negative(inner) | Root(inner):
            term = type(term)(value(inner, world, given))
        case Listed(parts):
            term = Listed(tuple([value(part, world, given) for part in parts]), None)
    if isinstance(term, COUNTED):
        return term if world.calc is None else world.calc(term) or world.names.get(term, term)
    return world.names.get(term, term)


# ================================================================ ڈھونڈنے والا حصہ


class Clash(Exception):
    """دو قدم ایک دوسرے کے خلاف نکلے: (قدم، قدم)"""


class Open(Exception):
    """سب کچھ آزما لیا اور ٹکراؤ نہیں نکلا، اس لیے ثبوت ہے ہی نہیں: (دنیا جس میں goal جھوٹا ہے)"""


@dataclass(frozen=True)
class Law:
    """«ہر» والی ایک بات، کھلی ہوئی۔ parts سب ایک ساتھ سچ نہیں ہو سکتے۔"""
    fact: object
    step: int
    size: int                           # کتنے «ہر» ہیں
    parts: tuple

    @staticmethod
    def of(fact, step):
        size, body = 0, fact
        while isinstance(body, ForAll):
            size, body = size + 1, body.body
        match body:
            case Nand(left, None):
                parts = together(left)
            case Nand(left, right):
                parts = together(left) + together(right)
            case _:
                parts = [opposite(body)]
        return Law(fact, step, size, tuple(parts))


def fit(shape, fact, found):
    """fact اگر shape کی ایک صورت ہے تو found میں گنتیوں کی چیزیں بھر کر دیتا ہے، ورنہ None۔"""
    match shape, fact:
        case Bound(index), _:
            if index in found:
                return found if found[index] == fact else None
            return {**found, index: fact}
        case Nand(left, None), Nand(other, None):
            return fit(left, other, found)
        case Holds(name, sides), Holds(other, others) if name is other:
            pairs = zip(sides, others)
        case Listed(sides), Listed(others) if len(sides) == len(others):
            pairs = zip(sides, others)
        case Arithmetic(sign, left, right), Arithmetic(other, one, two) if sign == other:
            pairs = (left, one), (right, two)
        case (Negative(inner), Negative(other)) | (Root(inner), Root(other)):
            return fit(inner, other, found)
        case _:
            return found if shape == fact else None
    for one, two in pairs:
        found = fit(one, two, found)
        if found is None:
            return None
    return found


def literal(fact):
    """چھوٹی بات ہو تو (سچ یا جھوٹ، نام)، ورنہ None۔"""
    match fact:
        case Holds(name, _):
            return True, name
        case Nand(Holds(name, _), None):
            return False, name


def heavier(term, calc=None):
    """برابر چیزوں میں سے ہلکی والی رکھی جاتی ہے: عدد اور عددوں کی فہرست سب سے پہلے، پھر چھوٹی، اور نام ویری ایبل سے پہلے۔ چیز کا کوئی حصہ ہلکا
    ہو تو پوری چیز بھی ہلکی ہوتی ہے، ورنہ دو برابریاں ایک دوسرے کو الٹتی رہتیں اور تلاش کبھی ختم نہ ہوتی۔"""
    row, skip = [], 0
    for part, _ in inside(term):
        if skip:                                        # عدد ایک ہی چیز ہے، اس کے اندر کے حصے نہیں گنے جاتے
            skip -= 1
        elif not isinstance(part, Listed) and is_number(part, calc):
            row.append((0, term_text(part)))
            skip = sum(1 for _ in inside(part)) - 1
        else:
            leaf = isinstance(part, (Constant, Variable, Individual, Number))
            row.append((1 + isinstance(part, Variable), term_text(part) if leaf else type(part).__name__ + getattr(part, "sign", "")))
    unknown = sum(1 for part, name in row if part and name != Listed.__name__)
    return unknown, len(row), row


def compares(fact):
    """«3 < 5» یا اس کی نفی، یا «5 = 6 نہیں»۔ ایسی بات حساب سے بھی طے ہو سکتی ہے۔"""
    match fact:
        case Holds(name) | Nand(Holds(name), None):
            return name is LESS
        case Nand(Same(), None):
            return True
    return False


def two_numbers(fact, calc):
    """دو الگ عددوں کی برابری، جو کبھی سچ نہیں۔ ہر عدد ایک ہی طرح لکھا ہوتا ہے، اس لیے لکھائی الگ ہو تو عدد بھی الگ ہے۔"""
    return (isinstance(fact, Same) and is_number(fact.left, calc) and is_number(fact.right, calc)
            and bare(fact.left) != bare(fact.right))


LONG = 8                                # اس سے لمبا عدد جو حساب سے بنا ہو


@dataclass(frozen=True)
class Equal:
    """برابری: heavy کی جگہ light لکھا جاتا ہے۔ why اس کا قدم ہے، turn اس کی باری۔"""
    heavy: object
    light: object
    why: int
    turn: int


class Branch:
    """اب تک نکلی ہوئی سب باتیں، تلاش کی ایک شاخ میں۔"""

    def __init__(self, search):
        self.search = search
        self.known = {}                 # بات سے اس کا قدم
        self.new = deque()              # جن پر ابھی کام نہیں ہوا
        self.gates = {}                 # گیٹ اور «ایسا نہیں کہ ہر»، جن کا فیصلہ باقی ہو سکتا ہے
        self.shown = set()              # جن «ایسا نہیں کہ ہر» کی مثال لی جا چکی
        self.wait = {}                  # بات سے وہ گیٹ جو اس کے انتظار میں ہیں
        self.laws = ()
        self.short = {}                 # (سچ یا جھوٹ، نام) سے چھوٹی باتیں
        self.equal = {}                 # بھاری چیز سے اس کی Equal
        self.things = {}                # جن چیزوں کا ذکر آیا
        self.tried = set()
        self.helped = set()             # جو باتیں لائبریری دے چکی

    def copy(self):
        other = Branch(self.search)
        for name in ("known", "gates", "wait", "short", "shown", "equal", "things", "tried", "helped"):
            setattr(other, name, getattr(self, name).copy())
        other.new, other.laws = deque(self.new), self.laws
        return other

    # نئی بات

    def learn(self, fact, at):
        self.search.spend()
        for fact, why in self.lighter(fact):
            at = self.search.write(Rule.EQUAL, fact, (why, at))
        if fact in self.known or isinstance(fact, Same) and fact.left == fact.right:
            return
        self.known[fact] = at
        against = self.apart(opposite(fact))
        if against is not None:
            raise Clash(at, against)
        self.new.append(fact)

    def apart(self, fact):
        """fact معلوم ہو تو اس کا قدم۔ «دو الگ عدد برابر نہیں» اور «3 < 5» حساب سے بھی معلوم ہیں۔"""
        if fact not in self.known and self.search.calc and compares(fact) and by_sum(self.search.calc, fact):
            return self.search.write(Rule.SUM, fact)
        return self.known.get(fact)

    def lighter(self, fact):
        """بھاری چیز کی جگہ اس کے برابر والی ہلکی چیز، اور حساب کی جگہ اس کا جواب، قدم قدم: (نئی بات، برابری کا قدم)"""
        path, again = [], bool(self.equal) or self.search.calc is not None
        if self.equal:                  # برابریاں بڑھیں تو یہی کام سب سے لمبا ہوتا ہے، اس لیے یہ بھی حد میں گنا جاتا ہے
            self.search.spend()
        while again:
            again, last = False, 0      # برابریاں اسی ترتیب سے لگتی ہیں جس سے ملی تھیں
            while equal := min((self.equal[part] for part, _ in inside(fact) if part in self.equal
                                and self.equal[part].turn > last), key=lambda one: one.turn, default=None):
                fact, again, last = replace(fact, equal.heavy, equal.light), True, equal.turn
                path.append((fact, equal.why))
            for heavy, (light, why) in self.search.sums(fact):
                fact, again = replace(fact, heavy, light), True
                path.append((fact, why))
        return path

    def lightest(self, fact):
        for fact, _ in self.lighter(fact):
            pass
        return fact

    def find(self, goal):
        """goal نکل آیا ہو تو اس کا قدم۔ ہلکی شکل ملے تو اسی راستے سے واپس goal تک۔"""
        if goal in self.known:
            return self.known[goal]
        path = [(goal, None), *self.lighter(goal)]
        fact = path[-1][0]
        at = self.apart(fact)
        if at is None and isinstance(fact, Same) and fact.left == fact.right:
            at = self.search.write(Rule.SELF, fact)
            if len(path) > 1:           # آخری برابری خود یہی بات ہو تو وہی کافی ہے
                (before, _), (_, why) = path[-2:]
                step = self.search.steps[why]
                if step.fact != before and step.rule is Rule.SUM and before == Same(step.fact.right, step.fact.left):
                    why = self.search.write(Rule.SUM, before)
                if self.search.steps[why].fact == before:
                    at = why
                    path.pop()
        if at is not None:
            for (before, _), (_, why) in reversed(list(zip(path, path[1:]))):
                at = self.search.write(Rule.EQUAL, before, (why, at))
        return at

    def study(self):
        """ہر نئی بات سے جو سیدھا نکلتا ہے۔ پرانی باتیں پہلے، اس لیے ثبوت چھوٹا رہتا ہے۔"""
        write = self.search.write
        while self.new:
            fact = self.new.popleft()
            at = self.known[fact]
            for waiting in self.wait.get(fact, ()):
                self.use(waiting, fact)
            match fact:
                case ForAll():
                    self.laws += (Law.of(fact, at),)
                case Nand(Nand(left, right), None):
                    self.learn(left, write(Rule.GATE, left, (at,)))
                    self.learn(right, write(Rule.GATE, right, (at,)))
                case Nand(Same(left, right), None) if left == right:
                    raise Clash(at, write(Rule.SELF, fact.left))
                case Nand(ForAll(), None):
                    self.gates[fact] = at
                case Nand(left, right) if right is not None:
                    self.gates[fact] = at
                    for side in (left, right):
                        self.wait[side] = (*self.wait.get(side, ()), fact)
                        if isinstance(side, Same) and side.left == side.right and side not in self.known:
                            self.known[side] = write(Rule.SELF, side)
                        elif side not in self.known and (why := self.apart(side)) is not None:
                            self.known[side] = why
                        if side in self.known:
                            self.use(fact, side)
                case Same():
                    self.join(fact, at)
                    continue
                case _:
                    if kind := literal(fact):
                        self.short[kind] = (*self.short.get(kind, ()), fact)
            self.meet(fact)

    def use(self, waiting, side):
        """قاعدہ 2: گیٹ کی ایک بات سچ نکلی تو دوسری جھوٹ ہے۔"""
        other = waiting.right if side == waiting.left else waiting.left
        result = opposite(other)
        if result not in self.known:
            self.learn(result, self.search.write(Rule.RESULT, result, (self.known[waiting], self.known[side])))

    def join(self, fact, at):
        """برابری ملی: سب باتیں ہلکی چیز کے ساتھ نئے سرے سے لکھی جاتی ہیں۔"""
        light, heavy = sorted((fact.left, fact.right), key=lambda term: heavier(term, self.search.calc))
        known, equal, things, shown, helped = self.known, self.equal, self.things, self.shown, self.helped
        self.__init__(self.search)
        self.helped = helped
        self.equal = {old: one for old, one in equal.items() if replace(old, heavy, light) == old}
        self.equal[heavy] = Equal(heavy, light, at, next(self.search.turns))
        kept = {one.why for one in self.equal.values()}
        self.shown = {self.lightest(gate) for gate in shown}
        if heavy in things or self.is_thing(light):
            self.things[light] = True
        self.things |= {self.lightest(thing): True for thing in things}
        for old, step in known.items():
            if step in kept:
                self.known[old] = step
            else:
                self.learn(old, step)

    def meet(self, node):
        """بات میں جن چیزوں کا ذکر ہے وہ یاد رکھتا ہے، برابر چیزوں میں سے صرف ہلکی والی۔
        جو حساب یا لمبا عدد «ہر» والی بات لگانے سے بنا وہ نئی چیز نہیں گنا جاتا، ورنہ حساب کے اندر حساب کبھی ختم نہ ہو۔"""
        for part, _ in inside(node):
            if self.is_thing(part):
                self.things[self.lightest(part)] = True

    def is_thing(self, part):
        return isinstance(part, TERMS) and whole(part) and (part in self.search.written or not (
            isinstance(part, COUNTED) or isinstance(part, Number) and len(part.digits) > LONG))

    # «ہر» والی باتیں کس چیز پر لگائی جائیں

    def settle(self, goal=None):
        """جہاں قانون کی ایک کے سوا سب باتیں معلوم ہوں وہاں لگاتا ہے، جب تک کچھ نیا نکلتا رہے یا goal مل جائے۔"""
        self.study()
        while goal not in self.known:
            found = []
            for law in self.laws:
                for things, spare in self.fits(law.parts, {}, None):
                    key = law.fact, tuple(sorted(things.items()))
                    if len(things) == law.size and key not in self.tried:
                        self.tried.add(key)
                        if spare is None or opposite(self.placed(spare, things)) not in self.known:
                            found.append((law, things))
            if not found:
                return
            for law, things in found:
                self.apply(law, things)
            self.study()

    def fits(self, parts, things, spare):
        """parts کو معلوم باتوں سے ملاتا ہے۔ ایک بات (spare) نہ بھی ملے تو چلتا ہے، نتیجہ اسی کا نکلے گا۔"""
        self.search.spend()
        if not parts:
            yield things, spare
            return
        first, *rest = parts
        for fact in self.short.get(literal(first), ()):
            more = fit(first, fact, things)
            if more is not None:
                yield from self.fits(rest, more, spare)
        if spare is None:
            yield from self.fits(rest, things, first)

    @staticmethod
    def placed(part, things):
        return change(part, lambda node, depth: things.get(node.index - depth) if isinstance(node, Bound) else None)

    def apply(self, law, things):
        """قاعدہ 1، باہر والے «ہر» سے شروع کر کے۔"""
        fact, at = law.fact, law.step
        for index in reversed(range(law.size)):
            fact = put(fact.body, things[index])
            at = self.search.write(Rule.ONE, fact, (at,), things[index])
        self.learn(fact, at)

    # اگلا قدم کہاں ہے

    def world(self):
        """وہ دنیا جس میں صرف وہی سچ ہے جو اب تک نکلا۔"""
        return World(tuple(self.things), {heavy: self.lightest(heavy) for heavy in self.equal},
                     {(name, fact.sides): True for (yes, name), facts in self.short.items() if yes for fact in facts},
                     unsaid=False, left=self.search.left, calc=self.search.calc)

    def apply_wrong_laws(self):
        """ہر وہ قانون جو اس دنیا میں ٹوٹتا ہے، وہیں لگایا جاتا ہے جہاں ٹوٹا۔ کچھ نیا ملا ہو تو True۔"""
        world, broken = self.world(), []
        for law in self.laws:
            for things in self.broken(law.fact, world, ()):
                fact = law.fact
                for thing in reversed(things):
                    fact = put(fact.body, thing)
                if self.lightest(fact) not in self.known:
                    broken.append((law, dict(enumerate(things))))
                    break
        self.search.left = world.left
        for law, things in broken:
            self.apply(law, things)
        return bool(broken)

    def broken(self, node, world, given):
        """جن چیزوں پر یہ «ہر» والی بات جھوٹی ہے۔"""
        if isinstance(node, ForAll):
            for thing in world.things:
                yield from self.broken(node.body, world, (thing, *given))
        elif truth(node, world, given) is False:
            yield given

    def wrong_gate(self):
        """پہلا گیٹ جو اس دنیا میں ٹوٹتا ہے۔ «ایسا نہیں کہ ہر» کی باری سب کے بعد آتی ہے۔"""
        world = self.world()
        wrong = (fact for fact in sorted(self.gates, key=lambda fact: fact.right is None)
                 if not self.done(fact) and truth(fact, world) is False)
        first = next(wrong, None)
        self.search.left = world.left
        return first

    def done(self, fact):
        """گیٹ کی ایک بات جھوٹی نکل چکی، یا «ایسا نہیں کہ ہر» کی مثال لی جا چکی۔"""
        if fact.right is None:
            return fact in self.shown
        return opposite(fact.left) in self.known or opposite(fact.right) in self.known


class Search:
    """ثبوت ڈھونڈتا ہے اور جانچنے والے حصے کے قدموں میں لکھتا ہے۔"""

    def __init__(self, lines, goal, limit, calc=None, libraries=()):
        self.left, self.calc, self.libraries = limit, calc, libraries
        self.plain = {}                 # لائبریری کے وہ قدم جو کسی بات پر کھڑے نہیں، دوبارہ نہ لکھنے پڑیں
        self.answers = {}               # حساب سے (اس کا جواب، قدم)، یا None جب جواب نہ نکلے
        self.turns = count(1)
        self.steps = []
        self.needs = []                 # ہر قدم کن مانی ہوئی باتوں پر کھڑا ہے
        self.goal, self.lines = goal, lines
        self.spare = spare_letters(goal, *chain(*lines.values()))
        self.written = {part for fact in (goal, *chain(*lines.values())) for part, _ in inside(fact)
                        if isinstance(part, TERMS) and whole(part)}         # سطروں میں لکھی ہوئی چیزیں

    def spend(self):
        self.left -= 1
        if self.left < 0:
            raise Tired

    def write(self, rule, fact, uses=(), extra=None, without=None, note="", quiet=False):
        self.spend()
        self.steps.append(Step(fact, rule, tuple(uses), extra, note, quiet))
        self.needs.append(frozenset().union(*(self.needs[use] for use in uses)) - {without})
        return len(self.steps) - 1

    def sums(self, fact):
        """fact کے وہ حساب جن کا جواب نکلتا ہے، ہر ایک کا سب سے بڑا ٹکڑا: (حساب، (جواب، قدم))"""
        found = {}

        def swap(part, _):
            if isinstance(part, COUNTED):
                if part not in self.answers:
                    number = self.calc(part)
                    self.answers[part] = number and (number, number != part and self.write(Rule.SUM, Same(part, number)))
                if self.answers[part]:
                    if self.answers[part][0] != part:       # √2 خود اپنا جواب ہے
                        found[part] = self.answers[part]
                    return part
        if self.calc:
            change(fact, swap)
        return found.items()

    def suppose(self, fact, because=()):
        at = self.write(Rule.SUPPOSE, fact)
        self.needs[at] = frozenset({at}).union(*(self.needs[why] for why in because))
        return at

    def run(self):
        """ثبوت کے قدم، آخری قدم goal ہے۔ نہ ملے تو Open یا Tired۔"""
        for line, facts in self.lines.items():
            for fact in facts:
                if fact == self.goal:
                    return [Step(fact, Rule.LINE, (), line)]
        goal, opened = self.goal, []
        if self.libraries and isinstance(goal, Nand) and goal.right is not None:
            try:                        # «س = 3 یا س = −3» لائبریری سے سیدھا بھی نکل سکتا ہے
                at = self.straight(Branch(self), goal, ())
            except Clash:
                at = None
            if at is not None:
                return trim(self.steps, at)
        while True:                     # «ہر» ہو تو ایک نئی چیز لے لو، «اگر» ہو تو شرط مان لو
            match goal:
                case ForAll(_, body):
                    thing = next(self.spare)
                    opened.append((goal, thing))
                    goal = put(body, thing)
                case Nand(left, right) if right is not None:
                    opened.append((goal, self.suppose(left)))
                    goal = opposite(right)
                case _:
                    break
        at = self.prove(goal, [step for _, step in opened if isinstance(step, int)])
        for fact, how in reversed(opened):
            at = (self.write(Rule.IF, fact, (how, at), without=how) if isinstance(how, int)
                  else self.write(Rule.EVERY, fact, (at,), how))
        return trim(self.steps, at)

    def prove(self, goal, supposed):
        """پہلے سیدھا راستہ۔ نہ ملے تو خلف: goal کی نفی مان کر ٹکراؤ ڈھونڈنا۔"""
        branch = Branch(self)
        try:
            at = self.straight(branch, goal, supposed)
            if at is not None:
                return at
            denied = None
        except Clash as clash:
            one, two = clash.args
            for at in clash.args:
                if self.steps[at].fact == goal:
                    return at
            denied = self.suppose(opposite(goal))
        if denied is None:
            denied = self.suppose(opposite(goal))
            one, two = self.refute(branch, denied)
            for against, direct in ((one, two), (two, one)):
                if against == denied and denied not in self.needs[direct]:
                    return direct
        return self.write(Rule.ABSURD, goal, (denied, one, two), without=denied)

    def straight(self, branch, goal, supposed):
        """سطروں سے آگے چلتے ہوئے goal کا قدم، نہ ملے تو None۔"""
        branch.meet(goal)
        if not branch.things:           # کم از کم ایک چیز تو ہے
            branch.meet(next(self.spare))
        for line, facts in self.lines.items():
            for fact in facts:
                branch.learn(fact, self.write(Rule.LINE, fact, (), line))
        for at in supposed:
            branch.learn(self.steps[at].fact, at)
        while True:
            branch.settle(goal)
            at = branch.find(goal)
            if at is not None:
                return at
            if not (branch.apply_wrong_laws() or self.help(branch, goal)):
                return None

    def help(self, branch, goal=None):
        """لائبریریوں سے پوچھتا ہے کہ اب تک کی باتوں سے اور کیا نکلتا ہے۔ کچھ نیا ملا ہو تو True۔
        goal وہ بات ہے جو ثابت کرنی ہے، خالی ہو تو ٹکراؤ ڈھونڈا جا رہا ہے۔"""
        new = False
        for library in self.libraries:
            for at in library.help(Book(self, library, branch), dict(branch.known), goal and branch.lightest(goal)):
                fact = self.steps[at].fact
                if fact not in branch.helped:
                    branch.helped.add(fact)
                    branch.learn(fact, at)
                    new = True
        return new

    def refute(self, branch, at):
        """قدم at مان کر ٹکراؤ ڈھونڈتا ہے: (قدم، قدم)"""
        made = []                       # «ایسا نہیں کہ ہر» سے لی ہوئی نئی چیزیں
        try:
            branch.learn(self.steps[at].fact, at)
            while True:
                branch.settle()
                if branch.apply_wrong_laws() or self.help(branch):
                    continue
                wrong = branch.wrong_gate()
                if wrong is None:
                    raise Open(branch.world())
                if wrong.right is None:
                    self.example(branch, wrong, made)
                    continue
                supposed = self.suppose(wrong.left)
                one, two = self.refute(branch.copy(), supposed)
                if supposed not in self.needs[one] | self.needs[two]:
                    raise Clash(one, two)
                denied = opposite(wrong.left)
                branch.learn(denied, self.write(Rule.ABSURD, denied, (supposed, one, two), without=supposed))
        except Clash as clash:
            one, two = clash.args
        for supposed, thing, denied, why in reversed(made):
            if supposed in self.needs[one] | self.needs[two]:
                fact = opposite(self.steps[supposed].fact)
                at = self.write(Rule.ABSURD, fact, (supposed, one, two), without=supposed)
                one, two = self.write(Rule.EVERY, denied, (at,), thing), why
        return one, two

    def example(self, branch, wrong, made):
        """«ایسا نہیں کہ ہر چیز ایسی ہو» سے ایک نئی چیز جو ایسی نہیں۔ made میں لکھی جاتی ہے۔"""
        thing, why = next(self.spare), branch.known[wrong]
        branch.shown.add(wrong)
        fact = opposite(put(wrong.left.body, thing))
        supposed = self.suppose(fact, because=(why,))
        made.append((supposed, thing, wrong.left, why))
        branch.learn(fact, supposed)


@dataclass(frozen=True)
class Library:
    """جڑی ہوئی لائبریری۔ help(book, known, goal) اپنے قدم book میں لکھ کر ان کے نمبر دیتی ہے۔
    reason(facts, every) لائبریری سے بھی بات طے نہ ہو تو اس کی وجہ کے لفظ دیتی ہے، یا خالی۔ every: بات «ہر» والی ہے۔
    words اس کے اپنے لفظ ہیں، نام سے فریقوں کی تعداد۔ لفظ لانے والی لائبریری ہر پروگرام کے لیے begin سے شروع ہوتی ہے۔"""
    name: str
    laws: dict                          # نام سے Given
    help: object
    reason: object = lambda facts, every: ""
    words: dict = field(default_factory=dict)
    begin: object = None


class Book:
    """ثبوت کی کاپی، لائبریری کے ہاتھ میں۔

    لائبریری اپنا ہر قدم اسی میں لکھتی ہے، چھ قاعدوں، حساب یا اپنے قانون سے۔ یہاں کچھ نہیں مانا جاتا: پورا ثبوت آخر میں
    جانچنے والے سے گزرتا ہے، اور وہاں غلط قدم رد ہو جاتا ہے۔ note والا قدم اپنے لفظوں کے ساتھ دکھایا جاتا ہے۔ جس پر
    note نہ ہو وہ الگ نہیں دکھایا جاتا، اس کی دلیل اگلے note والے قدم میں سمٹ جاتی ہے۔"""

    def __init__(self, search, library, branch=None):
        self.search, self.library, self.calc, self.branch = search, library, search.calc, branch
        self.plain = search.plain.setdefault(library.name, {})      # ہر لائبریری کے اپنے، دو میں ایک نام کا قانون ہو سکتا ہے

    def __getitem__(self, at):
        """اس نمبر کے قدم کی بات"""
        return self.search.steps[at].fact

    def lightest(self, fact):
        """بات یا چیز کی سب سے سادہ شکل، جو کچھ اب تک معلوم ہے اس کے حساب سے"""
        return self.branch.lightest(fact)

    def write(self, rule, fact, uses=(), extra=None, note="", without=None):
        if note and note != Rule.SUM.value:
            note = f"{self.library.name}: {note}"
        if note and isinstance(fact, Holds) and fact.name is LESS and is_number(fact.sides[0], self.calc):
            fact = updated(fact, turned=True)           # 0 < س کی جگہ س > 0 پڑھا جاتا ہے
        if not uses and not note and rule is not Rule.SUPPOSE:      # قانون، حساب اور «ہر چیز اپنے برابر ہے» ایک بار کافی ہیں
            if (rule, fact) not in self.plain:
                self.plain[rule, fact] = self.search.write(rule, fact, (), extra, quiet=True)
            return self.plain[rule, fact]
        return self.search.write(rule, fact, uses, extra, without, note, not note)

    def law(self, name, *things):
        """قانون ان چیزوں پر، اسی ترتیب میں جس میں اس کے حرف آتے ہیں"""
        given = self.library.laws[name]
        key = name, things
        if key not in self.plain:
            fact, at = given.fact, self.write(Rule.LAW, given.fact, (), given)
            for thing in things:
                fact = put(fact.body, thing)
                at = self.write(Rule.ONE, fact, (at,), thing)
            self.plain[key] = at
        return self.plain[key]

    def sum(self, fact, note=""):
        return self.write(Rule.SUM, fact, note=note)

    def same(self, term):
        return self.write(Rule.SELF, Same(term, term))

    def equal(self, why, before, fact, note=""):
        """قاعدہ 6: why برابری ہے، before پچھلی بات، fact وہی بات جس میں کہیں کہیں برابر چیز رکھ دی گئی"""
        return self.write(Rule.EQUAL, fact, (why, before), note=note)

    def result(self, at, *known, note=""):
        """قاعدہ 2: «اگر» والا قدم at، اور اس کی شرطیں باری باری"""
        for left, one in enumerate(known, 1 - len(known)):
            fact = self[at]
            other = fact.right if self[one] == fact.left else fact.left
            at = self.write(Rule.RESULT, opposite(other), (at, one), note="" if left else note)
        return at

    def both(self, one, two):
        """دو باتوں سے «ایک اور دوسری»، خلف سے"""
        fact = Nand(self[one], self[two])
        denied = self.suppose(fact)
        return self.absurd(denied, self.result(denied, one), two)

    def suppose(self, fact):
        at = self.search.suppose(fact)
        self.search.steps[at] = updated(self.search.steps[at], quiet=True)
        return at

    def when(self, supposed, at, note="", either=False):
        """قاعدہ 4: supposed مان کر at نکلا۔ either: «یا» کی شکل میں دکھانا ہے، یعنی «supposed نہیں، یا at»"""
        fact = gate(self[supposed], opposite(self[at]), either)
        return self.write(Rule.IF, fact, (supposed, at), note=note, without=supposed)

    def absurd(self, supposed, one, two, note=""):
        """قاعدہ 3: supposed مان کر ایک بات بھی نکلی اور اس کا الٹ بھی"""
        return self.write(Rule.ABSURD, opposite(self[supposed]), (supposed, one, two), note=note, without=supposed)


def trim(steps, last):
    """صرف وہ قدم جو آخری قدم کے کام آئے، نئے نمبروں کے ساتھ۔"""
    needed, waiting = set(), [last]
    while waiting:
        at = waiting.pop()
        if at not in needed:
            needed.add(at)
            waiting += steps[at].uses
    number = {at: new for new, at in enumerate(sorted(needed))}
    return [updated(steps[at], uses=tuple(number[use] for use in steps[at].uses)) for at in sorted(needed)]


def expand(steps, proofs):
    """وہی ثبوت، مگر جس سطر کا اپنا ثبوت proofs میں ہے، اس کے حوالے کی جگہ وہی ثبوت۔"""
    whole_proof, places = [], {}

    def copy(steps):
        moved = []
        for step in steps:
            if step.rule is Rule.LINE and step.extra in proofs:
                moved.append(copy(proofs[step.extra]))
                continue
            step = updated(step, uses=tuple(moved[use] for use in step.uses))
            if step not in places:
                places[step] = len(whole_proof)
                whole_proof.append(step)
            moved.append(places[step])
        return moved[-1]

    last = copy(steps)
    return trim(whole_proof, last)


# ================================================================ مثال بنانے والا حصہ


def small_world(facts, limit, calc=None):
    """ایک سے چار چیزوں کی دنیا جس میں facts سب سچ ہوں، ناموں کی گنتی جتنی بڑی بھی۔ نہ ملے تو None۔
    کون سا عدد چھوٹا ہے یہ calc بتاتا ہے، باقی سب حکم آزمائے جاتے ہیں۔"""
    names = list(dict.fromkeys(thing for fact in facts for thing in things_in(fact)))
    marks = [name for name in names if is_number(name, calc)]
    if any(isinstance(name, COUNTED) and name not in marks for name in names):
        return None                                     # جس عدد کی قیمت نہیں نکلتی وہ کسی اور کے برابر ہو سکتا ہے
    smaller = {(one, two): calc(less(one, two)) for one in marks for two in marks} if calc else {}
    world = World(range(0), left=limit)
    for size in sorted({1, 2, 3, 4, len(names) or 1, len(names) + 1}):
        world.things = range(size)
        for places in seats(names, marks, size):
            world.names = dict(zip(names, places))
            world.facts = {(LESS, (world.names[one], world.names[two])): yes for (one, two), yes in smaller.items()}
            if fill(facts, world):
                return named(world)
    return None


def seats(names, marks, size, taken=()):
    """ناموں کو چیزیں دینے کے سب طریقے، الگ الگ چیزوں والے پہلے۔ دو عدد کبھی ایک چیز نہیں ہوتے۔"""
    if len(taken) == len(names):
        yield taken
        return
    used = max(taken, default=-1) + 1
    numbers = {place for name, place in zip(names, taken) if name in marks}
    for place in reversed(range(min(used + 1, size))):
        if not (names[len(taken)] in marks and place in numbers):
            yield from seats(names, marks, size, (*taken, place))


def fill(facts, world):
    """جو حکم طے نہیں ان پر پہلے جھوٹ پھر سچ رکھ کر دیکھتا ہے، جب تک سب facts سچ نہ ہو جائیں۔"""
    world.missing, waiting = None, None
    for fact in facts:
        answer = truth(fact, world)
        if answer is False:
            return False
        if answer is None and waiting is None:
            waiting = world.missing
        world.missing = None if waiting is None else waiting
    if waiting is None:
        return True
    for answer in (False, True):
        world.facts[waiting] = answer
        if fill(facts, world):
            return True
    del world.facts[waiting]
    return False


def named(world):
    """گنتی کی جگہ نام۔ جس چیز کا نام نہیں اسے خالی حرف ملتا ہے۔"""
    spare, owner = spare_letters(*world.names), {}
    for name, place in world.names.items():
        owner.setdefault(place, name)
    things = {place: owner.get(place) or next(spare) for place in world.things}
    return World(tuple(things.values()), {name: things[place] for name, place in world.names.items()},
                 {(name, tuple([things[side] for side in sides])): True
                  for (name, sides), yes in world.facts.items() if yes}, unsaid=False)


# ================================================================ ثبوت یا مثال

LIMITS = 20_000, 100_000               # پہلے تھوڑی تلاش، پھر زیادہ۔ وقت نہیں گنا جاتا، اس لیے جواب ہر بار ایک رہتا ہے


@dataclass(frozen=True)
class Finding:
    """یا proof ہے، یا world جس میں سب سطریں سچ ہیں اور بات جھوٹی، یا دونوں خالی۔"""
    proof: Proof = None
    world: World = None
    sums: bool = False                  # فیصلہ حساب پر ٹھہرا ہے


def decide(lines, goal, limits=LIMITS, clashing=False, calc=None, libraries=()):
    """goal ان سطروں سے نکلتا ہے یا نہیں۔ clashing: سطریں آپس میں ٹکراتی ہیں، تو سب دیکھنی پڑتی ہیں۔
    calc: حساب کرنے والا، نہ ہو تو جو بات حساب پر ٹھہرے وہ طے نہیں ہوتی۔ libraries: جڑی ہوئی لائبریریاں۔"""
    lines = lines if clashing else related(lines, goal)
    facts = [count_in(fact, calc) for fact in (opposite(goal), *chain(*lines.values()))]
    for limit in limits:
        sums = any(counts(part) for fact in facts for part, _ in inside(fact))
        try:
            return Finding(check(lines, goal, Search(lines, goal, limit, calc, libraries).run(), calc, laws_of(libraries)))
        except Open as found:
            world, = found.args
            sums = sums and not all(counted(part, world) for fact in facts for part, _ in inside(fact))
        except (Tired, Refused, RecursionError):
            try:
                world = None if sums else small_world(facts, limit)
            except (Tired, RecursionError):
                world = None
        if sums or world and two_numbers_met(world, calc):
            return Finding(sums=True)
        if world and all_true(facts, world):
            return Finding(world=world)
    return Finding()


def laws_of(libraries):
    return {law for library in libraries for law in library.laws.values()}


def counts(part):
    """حساب، یا چھوٹے بڑے کی بات۔ دونوں عددوں سے طے ہوتے ہیں، کسی حکم سے نہیں۔"""
    return isinstance(part, COUNTED) or isinstance(part, Holds) and part.name is LESS


def count_in(fact, calc):
    """وہی بات، جس حساب کا جواب نکلتا ہے اس کی جگہ جواب۔"""
    return change(fact, lambda part, _: calc(part) if isinstance(part, COUNTED) else None) if calc else fact


def counted(part, world):
    """part حساب ہو تو اس دنیا میں اس کے حرفوں کے عدد رکھ کر جواب نکل آتا ہے۔
    «ا + 3 = 8» لکھا ہونا کافی نہیں، ا کا عدد معلوم ہو تبھی یہ حساب ہے۔"""
    if not counts(part):
        return True
    if isinstance(part, (Pi, Listed)):
        return True                     # فہرست خود حساب نہیں، اس کے اندر والے حساب الگ دیکھے جاتے ہیں
    if world.calc is None or not whole(part):
        return False
    if isinstance(part, Holds):
        return world.calc(less(*(value(side, world, ()) for side in part.sides))) is not None
    if isinstance(part, Arithmetic):
        return world.calc(Arithmetic(part.sign, value(part.left, world, ()), value(part.right, world, ()))) is not None
    return world.calc(type(part)(value(part.value, world, ()))) is not None


def all_true(facts, world):
    """مثال ماننے سے پہلے اسے ایک ایک بات پر پرکھا جاتا ہے۔ طے نہ ہو سکے تو مثال نہیں مانی جاتی۔"""
    try:
        return all(truth(fact, updated(world, left=LIMITS[-1])) for fact in facts)
    except (Tired, RecursionError):
        return False


def two_numbers_met(world, calc=None):
    """دنیا میں دو الگ عدد ایک ہی چیز نکلے، تو بات حساب کی ہے۔"""
    numbers = [name for name in {**world.names, **{thing: thing for thing in world.things}} if is_number(name, calc)]
    return len({world.names.get(number, number) for number in numbers}) < len(numbers)


def related(lines, goal):
    """صرف وہ سطریں جن کا goal سے کسی نام کے راستے تعلق ہے۔ باقی سطریں آپس میں نہ ٹکرائیں تو ان سے جواب نہیں بدلتا۔
    «ہر» کے اندر برابری ہو تو سب رہتی ہیں، کیونکہ ایسی بات چیزوں کی گنتی پر بھی اثر ڈالتی ہے۔"""
    marks = {line: marks_in(facts) for line, facts in lines.items()}
    reached = marks_in([goal])
    if Same in reached.union(*marks.values()):
        return lines
    chosen, grown = set(), True
    while grown:
        grown = [line for line in marks if line not in chosen and (marks[line] & reached or not marks[line])]
        chosen.update(grown)
        reached = reached.union(*(marks[line] for line in grown))
    return {line: facts for line, facts in lines.items() if line in chosen}


def marks_in(facts):
    """باتوں کے نام۔ «ہر» کے اندر والی برابری کا نشان Same ہے۔"""
    found = set()
    for part, _ in chain(*map(inside, facts)):
        match part:
            case Holds(name, _):
                found.add(name)
            case Same(left, right) if not (whole(left) and whole(right)):
                found.add(Same)
            case Individual() | Constant() | Variable() | Number():
                found.add(part)
    return found


# ================================================================ چوتھی شکل کی تین ضربیں جو بدل کر چلتی ہیں
#
# شرح تہذیب چوتھی شکل کی 8 ضربیں گنتی ہے۔ 5 ہر حال میں چلتی ہیں۔ چھٹی، ساتویں اور آٹھویں تب چلتی ہیں جب سالبہ
# «خاصہ» ہو: جب تک موضوع والا وصف ہے تب تک محمول نہیں، مگر ہمیشہ کے لیے نہیں۔ اس میں وقت آتا ہے، اس لیے ہر لفظ
# نسبت بنا کر لکھا جاتا ہے، پہلا فریق چیز اور دوسرا وقت۔ پھر ایک بات بدل کر (عکس مستوی) جواب دوسری شکل سے آتا ہے۔
#
# یہاں کوئی نیا قاعدہ نہیں۔ بدلی ہوئی بات بھی چھ قاعدوں سے ثابت ہوتی ہے، اور پورا ثبوت جانچنے والے سے گزرتا ہے۔


class Form(Enum):
    ALL = "موجبہ کلیہ"
    NONE = "سالبہ کلیہ"
    SOME = "موجبہ جزئیہ"
    NOT_ALL = "سالبہ جزئیہ"


LEFT_OUT = {(Form.NOT_ALL, Form.ALL): "چھٹی", (Form.ALL, Form.NOT_ALL): "ساتویں", (Form.NONE, Form.SOME): "آٹھویں"}


@dataclass(frozen=True)
class Mood:
    """سطروں میں ملی ہوئی چھوٹی ضرب۔ حدِ اوسط (middle) صغریٰ میں موضوع ہے اور کبریٰ میں محمول۔"""
    name: str
    small: object                       # نتیجے کا موضوع
    middle: object
    large: object                       # نتیجے کا محمول
    first: dict                         # صغریٰ کی سطریں
    second: dict                        # کبریٰ کی سطریں


@dataclass(frozen=True)
class Turned:
    """کیا بدلا گیا۔"""
    mood: Mood
    figure: str                         # بدلنے کے بعد کون سی شکل بنی
    before: tuple                       # بدلی ہوئی بات کے (موضوع، محمول)، بدلنے سے پہلے
    fact: object                        # بدلی ہوئی بات
    lines: tuple                        # جن سطروں سے وہ بات بنی
    proof: Proof


def plain(form, one, two):
    """«ہر one two ہے» اور باقی تین۔ لفظ نوع ہوں یا وقت والی نسبتیں، دونوں کے لیے۔"""
    sides = (Bound(1), Bound(0)) if one.sides else (Bound(0),)
    two = Holds(two, sides)
    fact = Nand(Holds(one, sides), opposite(two) if form in (Form.ALL, Form.NOT_ALL) else two)
    for _ in sides:
        fact = ForAll(None, fact)
    return fact if form in (Form.ALL, Form.NONE) else opposite(fact)


def proper(one, two):
    """«بعض one two نہیں، جب تک وہ one ہیں، مگر ہمیشہ نہیں»: ایک چیز کبھی one ہے، کبھی two، دونوں ایک ساتھ کبھی نہیں۔"""
    never = ForAll(None, Nand(Holds(one, (Bound(3), Bound(0))), Holds(two, (Bound(3), Bound(0)))))
    fact = Nand(Holds(one, (Bound(2), Bound(1))), opposite(Nand(Holds(two, (Bound(2), Bound(0))), never)))
    return opposite(ForAll(None, ForAll(None, ForAll(None, fact))))


def order(fact):
    """بات کے نام، لکھنے کی ترتیب میں۔ «ہر» اور «بعض» والی بات میں پہلا نام موضوع ہے، دوسرا محمول۔"""
    return tuple(dict.fromkeys(part.name for part, _ in inside(fact) if isinstance(part, Holds)))


def left_out(lines, goal):
    """goal «بعض small large نہیں» ہو اور سطریں تین چھوٹی ہوئی ضربوں میں سے کوئی ہوں تو Mood، ورنہ None۔"""
    names = order(goal)
    if len(names) != 2 or names[0].sides not in (0, 2) or goal != plain(Form.NOT_ALL, *names):
        return None
    small, large = names
    for middle in dict.fromkeys(pair[0] for facts in lines.values() for pair in map(order, facts) if pair[1:] == (small,)):
        if middle is large or middle.sides != small.sides:
            continue
        first, second = about(lines, middle, small), about(lines, large, middle)
        if first and second:
            name = LEFT_OUT.get((strongest(first, middle, small), strongest(second, large, middle)))
            if name:
                return Mood(name, small, middle, large, first, second)
    return None


def about(lines, one, two):
    """صرف وہ باتیں جن میں one موضوع اور two محمول ہے، اور جن میں ان میں سے ایک ہی کا ذکر ہے، جیسے کسی کا موجود ہونا۔"""
    found = {line: tuple([fact for fact in facts if order(fact) in ((one, two), (one,), (two,))])
             for line, facts in lines.items()}
    pairs = any(order(fact) == (one, two) for facts in found.values() for fact in facts)
    return {line: facts for line, facts in found.items() if facts} if pairs else {}


def strongest(lines, one, two):
    return next((form for form in Form if decide(lines, plain(form, one, two), LIMITS[:1]).proof), None)


def turn(lines, goal, direct):
    """direct سیدھا ثبوت ہے۔ وہ کسی چھوٹی ہوئی ضرب کی سطروں سے بنا ہو تو وہی جواب ایک بات بدل کر، ورنہ None۔"""
    mood = left_out(lines, goal)
    if not mood or not (mood.first.keys() & direct.lines and mood.second.keys() & direct.lines
                        and {**mood.first, **mood.second}.keys() >= set(direct.lines)):
        return None
    small, middle, large = mood.small, mood.middle, mood.large
    both = {line: (*mood.first.get(line, ()), *mood.second.get(line, ())) for line in sorted({**mood.first, **mood.second})}
    source, before, rest, figure = {
        "چھٹی": (mood.first, (middle, small), mood.second, "دوسری"),        # صغریٰ بدلا
        "ساتویں": (mood.second, (large, middle), mood.first, "تیسری"),      # کبریٰ بدلا
        "آٹھویں": (both, (large, small), {}, "پہلی"),                       # ترتیب بدلی، پھر نتیجہ بدلا
    }[mood.name]
    turned, steps, used = proper(*reversed(before)), [], ()
    for given, fact in ((source, proper(*before)), ({}, turned), (rest, goal)):
        proof = decide({0: (steps[-1].fact,), **given} if steps else given, fact).proof
        if not proof:
            return None
        used = used or proof.lines
        steps = expand(proof.steps, {0: steps})     # پچھلی بات کے حوالے کی جگہ اس کا اپنا ثبوت
    return Turned(mood, figure, before, turned, used, check(lines, goal, steps))


# وقت کے ساتھ لکھنے کا طریقہ۔ 0 اور 1 موضوع اور محمول ہیں، 2 وہی محمول ليسَ کے بعد
WHOLE = "إنْ س ({0}) ص فَ س ({1}) ص"
NEVER = "إنْ س ({0}) ص فَ س ليسَ ({2}) ص"
NOT_ALWAYS = "إنْ س ({0}) ص فَ ليسَ س ليسَ ({2}) ع"
WHILE = "ليسَ إنْ س ({0}) ص فَ ليسَ إنْ س ({0}) ع فَ س ({1}) ع"
PROPER = "ليسَ إنْ س ({0}) ص فَ إنْ س ({1}) ع فَ ليسَ إنْ س ({0}) ش فَ س ليسَ ({2}) ش"
RESULT = "ليسَ إنْ س ({0}) ص فَ س ({1}) ص ؟"


def written(shape, one, two):
    return shape.format(with_mark(one.text, TANWIN_PESH), *(with_mark(two.text, mark) for mark in (TANWIN_PESH, TANWIN_ZABAR)))


def proper_text(one, two):
    return f"بعض {one.text} {two.text} نہیں، جب تک وہ {one.text} ہیں، مگر یہ ہمیشہ نہیں رہتا"


def how_turned(turned):
    """جواب کے ساتھ: کیا بدلا گیا، پہلے کیا تھا، اب کیا ہے، اور کون سی شکل بنی۔"""
    start, before, after = f"یہ چوتھی شکل کی {turned.mood.name} ضرب ہے، سیدھی نہیں چلتی۔ اس لیے", turned.before, turned.before[::-1]
    if turned.figure == "پہلی":
        return (f"{start} سطروں کی ترتیب بدل کر اسے پہلی شکل بنایا گیا، پھر اس کا نتیجہ بدلا گیا (عکس مستوی)",
                f"پہلی شکل کا نتیجہ: {proper_text(*before)}", f"بدل کر: {proper_text(*after)}", "جواب اسی بدلی ہوئی بات سے نکلا")
    return (f"{start} سطر {numbers(turned.lines)} بدلی گئی (عکس مستوی)", f"پہلے: {proper_text(*before)}",
            f"بدل کر: {proper_text(*after)}", f"اب یہ {turned.figure} شکل ہے، جواب اسی سے نکلا")


def what_is_missing(mood):
    """نتیجہ نہ نکلے تو: یہ کون سی ضرب ہے، اسے کون سی شرط چاہیے، اور وہ کیسے لکھی جاتی ہے۔"""
    small, middle, large = mood.small, mood.middle, mood.large
    condition, *rows = {
        "چھٹی": (f"صغریٰ «خاصہ» ہو، یعنی {proper_text(middle, small)}", (PROPER, middle, small), (WHOLE, large, middle)),
        "ساتویں": (f"کبریٰ «خاصہ» ہو، یعنی {proper_text(large, middle)}", (WHOLE, middle, small), (PROPER, large, middle)),
        "آٹھویں": (f"صغریٰ «خاصہ» ہو، یعنی کوئی {middle.text} {small.text} نہیں، جب تک وہ {middle.text} ہے، مگر یہ ہمیشہ نہیں رہتا، "
                    f"اور کبریٰ بھی «جب تک» والا ہو، یعنی بعض {large.text} {middle.text} ہیں، جب تک وہ {large.text} ہیں",
                    (NEVER, middle, small), (NOT_ALWAYS, middle, small), (WHILE, large, middle)),
    }[mood.name]
    return (f"یہ چوتھی شکل کی {mood.name} ضرب ہے۔ یہ تب چلتی ہے جب {condition}",
            "یہ شرط درست ہو تو سب سطریں وقت کے ساتھ یوں لکھیں۔ پہلا فریق چیز ہے، دوسرا وقت، اور نتیجہ سوال بنتا ہے:",
            *(written(*row) for row in (*rows, (RESULT, small, large))))


# ================================================================ شکل اور ضرب کا نام
#
# یہ صرف نام ہے۔ ثبوت بننے اور جانچے جانے کے بعد اسی کو پڑھ کر نکلتا ہے، اس لیے کسی فیصلے پر اثر نہیں ڈالتا۔
# شکل اس سے بنتی ہے کہ حدِ اوسط دونوں مقدموں میں کہاں ہے، اور ضرب اس سے کہ دونوں مقدمے کس قسم کے ہیں۔

MOODS = {                               # ہر شکل کی ضربیں، شرح تہذیب کی ترتیب سے: (صغریٰ، کبریٰ)
    "پہلی": ((Form.ALL, Form.ALL), (Form.ALL, Form.NONE), (Form.SOME, Form.ALL), (Form.SOME, Form.NONE)),
    "دوسری": ((Form.ALL, Form.NONE), (Form.NONE, Form.ALL), (Form.SOME, Form.NONE), (Form.NOT_ALL, Form.ALL)),
    "تیسری": ((Form.ALL, Form.ALL), (Form.ALL, Form.NONE), (Form.SOME, Form.ALL), (Form.SOME, Form.NONE),
              (Form.ALL, Form.SOME), (Form.ALL, Form.NOT_ALL)),
    "چوتھی": ((Form.ALL, Form.ALL), (Form.ALL, Form.SOME), (Form.NONE, Form.ALL), (Form.ALL, Form.NONE),
              (Form.SOME, Form.NONE)),  # باقی تین LEFT_OUT میں ہیں، وہ Turned کے ساتھ آتی ہیں
}
ORDER = "پہلی", "دوسری", "تیسری", "چوتھی", "پانچویں", "چھٹی"
# حدِ اوسط (صغریٰ میں موضوع ہے؟، کبریٰ میں موضوع ہے؟)
FIGURES = {(False, True): "پہلی", (False, False): "دوسری", (True, True): "تیسری", (True, False): "چوتھی"}


@dataclass(frozen=True)
class Figure:
    """دلیل کی شکل اور ضرب کا نام، اور کون سی سطریں صغریٰ اور کبریٰ ہیں۔"""
    figure: str
    mood: str
    first: tuple                        # صغریٰ کی سطریں
    second: tuple                       # کبریٰ کی سطریں

    def __str__(self):
        return f"{self.figure} شکل، {self.mood} ضرب (صغریٰ سطر {numbers(self.first)}، کبریٰ سطر {numbers(self.second)})"


def simple(fact):
    """سادہ حکم ہو تو (قسم، موضوع، محمول)، ورنہ None۔ ایک خاص چیز کا حکم، جیسے «سقراط بشر ہے»، کلیہ گنا جاتا ہے۔"""
    match fact:
        case Holds(kind, (thing,)):
            return Form.ALL, thing, kind
        case Nand(Holds(kind, (thing,)), None):
            return Form.NONE, thing, kind
    names = order(fact)
    if len(names) != 2 or any(name.sides for name in names):
        return None
    return next(((form, *names) for form in Form if fact == plain(form, *names)), None)


def premises(proof):
    """جن باتوں پر ثبوت کھڑا ہے: (بات، سطر)۔ وَ والی سطر ہو تو اس کے وہی حصے جو کام آئے۔"""
    def used(at, line):
        users = [(user, step) for user, step in enumerate(proof.steps) if at in step.uses]
        if users and all(step.rule is Rule.GATE for _, step in users):
            return [part for user, _ in users for part in used(user, line)]
        return [(proof.steps[at].fact, line)]
    return list(dict.fromkeys(part for at, step in enumerate(proof.steps) if step.rule is Rule.LINE
                              for part in used(at, step.extra)))


def witness(fact, kinds, things):
    """بات صرف یہ بتاتی ہے کہ ان نوعوں میں سے کوئی موجود ہے۔ چار شکلوں کے دو مقدموں کے ساتھ صرف یہی آ سکتی ہے۔"""
    match fact:
        case Holds(kind, (thing,)):
            return kind in kinds and thing not in things
    return any(fact == exists(kind) for kind in kinds)


def figure_of(proof):
    """ثبوت چار شکلوں کی کسی ضرب کا ہو تو Figure، ورنہ None۔"""
    goal, given = simple(proof.steps[-1].fact), premises(proof)
    if not goal:
        return None
    _, small, large = goal
    said = [(simple(fact), fact, line) for fact, line in given]
    for middle in dict.fromkeys(term for one, *_ in said if one for term in one[1:] if term not in (small, large)):
        first, second = ([(*one, line) for one, _, line in said if one and set(one[1:]) == {side, middle}]
                         for side in (small, large))
        terms = small, middle, large
        kinds, things = [t for t in terms if not isinstance(t, TERMS)], [t for t in terms if isinstance(t, TERMS)]
        rest = [fact for one, fact, _ in said if not one or set(one[1:]) not in ({small, middle}, {large, middle})]
        if len(first) == len(second) == 1 and all(witness(fact, kinds, things) for fact in rest):
            (one, subject, _, at), (two, other, _, to) = *first, *second
            figure = FIGURES[subject == middle, other == middle]
            if (one, two) in MOODS[figure]:
                return Figure(figure, ORDER[MOODS[figure].index((one, two))], (at,), (to,))
    return None


# ================================================================ جج: پوری عبارت، سطر بہ سطر


class Answer(Enum):
    PROVED = "ثابت"
    REFUSED = "رد"
    YES = "ہاں"
    NO = "نہیں"
    UNKNOWN = "معلوم نہیں"
    LATER = "ابھی طے نہیں"
    FOUND = "قیمت"                       # قیمت کے سوال کا جواب، صرف Evaluator دیتا ہے


@dataclass(frozen=True)
class Verdict:
    """ایک سطر کا فیصلہ۔ حکم، تعریف اور فرضٌ پر answer خالی رہتا ہے۔"""
    line: int
    role: Role
    facts: tuple
    answer: Answer = None
    proof: Proof = None                 # ثابت، ہاں اور نہیں کے ساتھ، اور رد کے ساتھ جب الٹ ثابت ہو
    world: World = None                 # رد کے ساتھ: اوپر کی سطریں سچ، نتیجہ جھوٹا
    notes: tuple = ()
    general: object = None              # ثبوت کے آخری إذنْ پر: وہ بات جو ثبوت بند ہونے کے بعد بھی ثابت ہے
    turned: Turned = None               # چوتھی شکل کی چھوٹی ہوئی ضرب ہو تو کیا بدلا گیا

    @property
    def figure(self):
        """دلیل کی شکل اور ضرب کا نام، صرف دکھانے کے لیے۔ چار شکلوں میں سے نہ ہو تو None۔"""
        if self.turned:
            mood = self.turned.mood
            return Figure("چوتھی", mood.name, tuple(mood.first), tuple(mood.second))
        return self.proof and figure_of(self.proof)


@dataclass(frozen=True)
class Judged:
    verdicts: list                      # ہر ٹھیک سطر کا Verdict
    names: list                         # Resolver والی فہرست
    errors: list


class KernelError(ParseError):
    """پوری سطر کی غلطی: ٹکراؤ یا رد نتیجہ۔"""

    def __str__(self):
        return f"سطر {self.line}: {self.message}"


def exists(kind):
    return opposite(ForAll(None, opposite(Holds(kind, (Bound(0),)))))


def numbers(lines):
    """[1، 2، 5] سے «1، 2 اور 5»"""
    *most, last = map(str, lines)
    return f"{'، '.join(most)} اور {last}" if most else last


class Judge:
    """سطریں ترتیب سے پڑھتا ہے۔

    closed وہ باتیں ہیں جو ہمیشہ کے لیے ہیں: تعریفیں، حکم اور بند ہو چکے ثبوتوں کے نتیجے۔
    open کھلے ثبوت کی باتیں ہیں: فرض اور ان سے نکلے نتیجے۔ ثبوت بند ہو تو open خالی ہو جاتا ہے۔

    Evaluator اسی جج کو آگے بڑھاتا ہے: وہ calc دیتا ہے، اور tidy، look، ask، against اور later کو اپنے حساب سے بدلتا ہے۔
    """

    calc = None                         # حساب کرنے والا
    libraries = ()                      # جڑی ہوئی لائبریریاں
    tidy = staticmethod(nameless)       # سطر کی بات Kernel کی شکل میں

    def __init__(self, elaborated):
        self.verdicts, self.errors = [], []
        self.lines, self.facts = [], {}     # facts: سطر سے اس کی باتیں
        for meaning in elaborated.lines:
            try:
                self.facts[meaning.line] = tuple(map(self.tidy, meaning.gates))
                self.lines.append(meaning)
            except RecursionError:
                self.too_deep(meaning.line)
        self.broken = {error.line for error in elaborated.errors + self.errors}
        self.dropped = set(self.broken)     # غلطی والی سطریں، ٹکراؤ والے حکم بھی
        self.closed = {m.line: self.facts[m.line] for m in self.lines if m.role in (Role.DEFINITION, Role.VALUE)}
        self.based = {}                 # نتیجے کی سطر سے وہ اصل سطریں جن پر وہ کھڑا ہے
        self.pending = {}               # حساب والے نتیجے، بند ہو چکے ثبوتوں کے
        self.start_proof()

    def start_proof(self):
        self.open, self.assumed = {}, {}
        self.unfolded = {}              # نتیجے کی سطر سے اس کا پورا ثبوت، جس میں پچھلے نتیجوں کا حوالہ نہیں
        self.waiting = {}               # نتیجے کی سطر سے وہ بات جو ثبوت بند ہونے پر closed میں جائے گی
        self.unsure = {}                # حساب والے نتیجے، اسی ثبوت کے
        self.clashing = False           # فرض اوپر کی سطروں کے خلاف ہیں
        self.concluded = False          # اس ثبوت میں إذنْ آ چکا، اب فرضٌ آئے تو نیا ثبوت ہے

    def run(self):
        before = 0
        for meaning in self.lines:
            line = meaning.line
            if self.broken.intersection(range(before + 1, line)):
                self.after_broken_line()
            before = line
            try:
                found = self.judge(meaning)
            except RecursionError:
                found = None
                self.dropped.add(line)
                self.too_deep(line)
            if found:
                self.verdicts.append(found)
        self.end_proof()
        return self.verdicts

    def judge(self, meaning):
        match meaning.role:
            case Role.CLAIM:
                return self.claim(meaning)
            case Role.ASSUME:
                return self.assume(meaning)
            case Role.THEREFORE:
                return self.therefore(meaning)
            case Role.QUESTION:
                return self.question(meaning)
            case Role.ASK:
                return self.ask(meaning)
        return self.verdict(meaning)

    def decide(self, lines, goal, limits=LIMITS, clashing=False):
        """پہلے زبان خود، پھر لائبریریوں کے ساتھ۔ حرفوں والا حساب نہ ہو تو لائبریری کا کوئی کام نہیں۔"""
        found = decide(lines, goal, limits, clashing, self.calc)
        if found.sums and self.libraries:           # اسی ترتیب میں، کیونکہ لائبریریاں پہلی ضرورت پر ہی پڑھی جاتی ہیں
            return decide(lines, goal, limits, clashing, self.calc, self.libraries)
        return found

    def look(self, lines, goal, clashing=False):
        """نتیجے یا سوال کے لیے: ثبوت، ورنہ مثال۔"""
        return self.decide(lines, goal, clashing=clashing)

    def verdict(self, meaning, **found):
        return Verdict(meaning.line, meaning.role, self.facts[meaning.line], **found)

    def error(self, line, message):
        self.errors.append(KernelError(message, "", line, 1, 1))

    def too_deep(self, line):
        self.error(line, "یہ سطر بہت الجھی ہوئی ہے، Kernel اسے نہیں جانچ سکا۔ اسے چھوٹی سطروں میں توڑ کر لکھیں")

    # حکم اور فرض

    def claim(self, meaning):
        """حکم اوپر کی سطروں کے خلاف ہو تو ایرر، اور یہ سطر چھوڑ دی جاتی ہے۔"""
        fact, = self.facts[meaning.line]
        against = self.decide(self.closed, opposite(fact)).proof
        if against:
            self.error(meaning.line, self.against(meaning, against))
            self.dropped.add(meaning.line)
            return None
        self.closed[meaning.line] = (fact,)
        return self.verdict(meaning, notes=() if self.clashing else self.clash_note())      # پہلے سے ٹکراؤ ہو تو بتایا جا چکا

    def against(self, meaning, proof):
        """حکم کے الٹ کا ثبوت مل گیا، اس کی غلطی کے لفظ۔"""
        lines = self.bases(proof.lines)
        return (f"یہ حکم سطر {numbers(lines)} کے خلاف ہے، سب ایک ساتھ سچ نہیں ہو سکتے۔ ان میں سے ایک بدلیں" if lines else
                "یہ حکم خود اپنے خلاف ہے، کبھی سچ نہیں ہو سکتا۔ اسے بدلیں")

    def assume(self, meaning):
        if self.concluded:
            self.end_proof()
        self.assumed[meaning.line] = self.open[meaning.line] = self.facts[meaning.line]
        return self.verdict(meaning, notes=self.clash_note())

    def clash_note(self):
        """فرض اوپر کی سطروں سے ٹکرائے تو یہ غلطی نہیں، خلف کا ثبوت اسی طرح لکھا جاتا ہے۔"""
        facts = [fact for facts in self.assumed.values() for fact in facts]
        if not facts:
            return ()
        together = facts.pop()
        for fact in reversed(facts):
            together = opposite(gate(fact, together))
        against = self.decide(self.closed, opposite(together)).proof
        self.clashing = bool(against)
        if not against:
            return ()
        lines = self.bases(against.lines)
        against = f"سطر {numbers(lines)} کے" if lines else "خود اپنے"
        return f"فرض {against} خلاف ہے۔ یہ غلطی نہیں، خلف کے ثبوت میں ایسا ہی ہوتا ہے",

    # ثبوت

    def therefore(self, meaning):
        self.concluded = True
        line, (fact,) = meaning.line, self.facts[meaning.line]
        above = {**self.closed, **self.open}
        found = self.look(above, fact, self.clashing)
        if found.proof:
            self.based[line] = self.bases(found.proof.lines)
            self.unfolded[line] = expand(found.proof.steps, self.unfolded)
            self.waiting[line] = self.generalise(fact, self.unfolded[line]).steps[-1].fact
            self.open[line] = (fact,)
            return self.verdict(meaning, answer=Answer.PROVED, proof=found.proof)
        answer, notes, against = self.why_not(line, fact, above, found)
        if answer is Answer.LATER:
            self.unsure[line] = (fact,)
        elif answer is Answer.REFUSED:
            self.error(line, f"یہ نتیجہ اوپر کی سطروں سے نہیں نکلتا۔ {notes[0]}")
        return self.verdict(meaning, answer=answer, proof=against, notes=notes, world=None if against else found.world)

    def why_not(self, line, fact, above, found):
        """نتیجہ ثابت نہ ہوا تو (جواب، وجہ، الٹ کا ثبوت)"""
        against = self.decide(above, opposite(fact)).proof
        if against:
            return Answer.REFUSED, (f"اس کا الٹ نکلتا ہے: {text(opposite(fact))}",), against
        if found.sums:
            return Answer.LATER, self.later(line, fact, above), None
        unsure = {**self.pending, **self.unsure}
        needed = unsure and self.needed(above, unsure, fact)
        if needed:
            return Answer.LATER, (f"یہ سطر {numbers(needed)} پر کھڑا ہے، اور وہ ابھی طے نہیں",), None
        notes = self.hints(line, fact, above)
        if self.dropped_above(line):
            return Answer.UNKNOWN, notes + self.dropped_above(line), None
        if not found.world:
            return Answer.UNKNOWN, (*notes, "ثبوت نہیں ملا، اور یہ بھی طے نہیں ہوا کہ ہے ہی نہیں۔ بیچ کا کوئی إذنْ لکھیں"), None
        example = picture(found.world, fact, chain(*related(above, fact).values()))
        return Answer.REFUSED, notes or (f"ہو سکتا ہے کہ اوپر کی سب سطریں سچ ہوں اور یہ نہ ہو۔ مثال: {example}",
                                         *self.mood_note(fact, above)), None

    def later(self, line, fact, above):
        """بات حساب پر ٹھہری ہے اور طے نہیں ہوئی، اس کی وجہ۔"""
        return "اس میں حساب ہے، اسے Evaluator طے کرے گا",

    @staticmethod
    def mood_note(fact, above):
        """چوتھی شکل کی چھوٹی ہوئی ضرب ہو تو اس کی شرط، ورنہ خالی۔"""
        free, goal = variables(fact), opposite(fact)
        for variable in reversed(free):         # إذنْ کے حرف ایک مقرر چیز ہیں، یہاں ان کی جگہ «بعض»
            goal = every(variable, goal)
        goal = opposite(goal)
        mood = left_out(above, goal)
        if not mood or set(free).intersection(chain(*map(variables, chain(*above.values())))):
            return ()
        if free and decide(above, goal, LIMITS[:1]).proof:
            return (f"یہ چوتھی شکل کی {mood.name} ضرب ہے اور اس کی شرط بھی لکھی ہے، مگر إذنْ میں {' اور '.join(map(term_text, free))} "
                    "ایک مقرر چیز اور مقرر وقت ہیں، «بعض» نہیں۔ اسے سوال بنا کر پوچھیں:", written(RESULT, mood.small, mood.large))
        return what_is_missing(mood)

    def dropped_above(self, line):
        lines = [number for number in sorted(self.dropped) if number < line]
        return (f"سطر {numbers(lines)} غلطی کی وجہ سے شامل نہیں ہوئی، پہلے وہ ٹھیک کریں",) if lines else ()

    def hints(self, line, fact, above):
        """کیا بدلنے سے یہ بات نکل آئے گی۔"""
        below = {m.line: self.facts[m.line] for m in self.lines if m.role is Role.CLAIM and m.line > line}
        needed = self.needed(above, below, fact)
        if needed:
            return f"یہ سطر {numbers(needed)} سے نکلتا ہے، مگر وہ نیچے ہے۔ اسے اس سطر سے اوپر لکھیں",
        kinds = list(dict.fromkeys(part.name for facts in (*related(above, fact).values(), (fact,))
                                   for part, _ in chain(*map(inside, facts))
                                   if isinstance(part, Holds) and part.name.job is Job.KIND))
        needed = self.needed(above, {-at: (exists(kind),) for at, kind in enumerate(kinds, 1)}, fact)
        if needed:
            rows = [f"ليسَ س ليسَ {with_mark(kinds[-at - 1].text, TANWIN_ZABAR)}" for at in needed]
            return f"اس کے لیے یہ بھی چاہیے کہ ایسی کوئی چیز موجود ہو، اوپر لکھیں: {' اور '.join(rows)}",
        return ()

    def needed(self, above, extra, fact):
        """extra کی وہ سطریں جن کے ساتھ fact نکل آتا ہے، ورنہ خالی۔"""
        proof = self.decide({**above, **extra}, fact, LIMITS[:1]).proof if extra else None
        lines = [line for line in proof.lines if line in extra] if proof else []
        together = {**above, **{line: extra[line] for line in lines}}
        # extra خود اوپر کی سطروں سے ٹکرائے تو اس سے ہر بات نکل آتی ہے، وہ مشورہ نہیں
        return [] if lines and self.decide(together, opposite(fact), LIMITS[:1]).proof else lines

    def bases(self, lines):
        """نتیجوں کی جگہ وہ اصل سطریں جن پر وہ کھڑے ہیں۔"""
        return sorted(set().union(*(self.based.get(line, [line]) for line in lines)))

    def generalise(self, fact, steps):
        """قاعدہ 4 اور 5: جو فرض کام آئے وہ «اگر» بنتے ہیں، اور ویری ایبل پر «ہر» لگتا ہے۔"""
        steps = list(steps)
        used = [at for at, step in enumerate(steps) if step.rule is Rule.LINE and step.extra in self.assumed]
        for at in reversed(used):
            fact = gate(steps[at].fact, opposite(fact))
            steps.append(Step(fact, Rule.IF, (at, len(steps) - 1)))
        for variable in reversed(variables(fact)):
            fact = every(variable, fact)
            steps.append(Step(fact, Rule.EVERY, (len(steps) - 1,), variable))
        laws = laws_of(self.libraries) if any(step.rule is Rule.LAW for step in steps) else ()
        return check({**self.closed, **self.assumed}, fact, steps, self.calc, laws)

    def end_proof(self):
        """فرض ختم۔ جو ثابت ہوا وہ «ہر … اگر … تو …» بن کر آگے چلتا ہے۔"""
        for line, fact in self.waiting.items():
            self.closed[line] = (fact,)
            self.based[line] = [base for base in self.based[line] if base not in self.assumed]
        if self.waiting:
            at = next(at for at, verdict in enumerate(self.verdicts) if verdict.line == line)
            if fact != self.open[line][0]:
                self.verdicts[at] = updated(self.verdicts[at], general=fact)
        for line, (fact,) in self.unsure.items():
            for supposed, in reversed(self.assumed.values()):
                fact = gate(supposed, opposite(fact))
            for variable in reversed(variables(fact)):
                fact = every(variable, fact)
            self.pending[line] = (fact,)
        self.start_proof()

    def after_broken_line(self):
        """چھوڑی ہوئی سطر نیا فرضٌ یا إذنْ ہو سکتی تھی، اس لیے پرانا فرض اس کے بعد نئے نتیجے میں نہیں ملایا جاتا۔"""
        if self.concluded:
            self.end_proof()
        self.concluded = bool(self.assumed)

    # سوال

    def question(self, meaning):
        """جواب صرف closed سے، عارضی فرض سے نہیں۔ نہ بات ثابت ہو نہ اس کا الٹ تو «معلوم نہیں»۔"""
        line, (fact,) = meaning.line, self.facts[meaning.line]
        found = []
        for answer, goal in ((Answer.YES, fact), (Answer.NO, opposite(fact))):
            found.append(self.look(self.closed, goal))
            proof = found[-1].proof
            if proof:
                turned = turn(self.closed, goal, proof)
                return self.verdict(meaning, answer=answer, proof=turned.proof if turned else proof, turned=turned,
                                    notes=how_turned(turned) if turned else ())
        if any(one.sums for one in found):
            return self.verdict(meaning, answer=Answer.LATER, notes=self.later(line, fact, self.closed))
        notes = self.hints(line, fact, self.closed) or self.hints(line, opposite(fact), self.closed)
        if self.dropped_above(line):
            notes += self.dropped_above(line)
        elif not all(one.world for one in found):
            notes += "نہ بات ثابت ہوئی نہ اس کا الٹ، اور یہ بھی طے نہیں ہوا کہ ثبوت ہے ہی نہیں",
        return self.verdict(meaning, answer=Answer.UNKNOWN,
                            notes=notes or ("اوپر کی سطروں کے ساتھ یہ بات بھی ہو سکتی ہے اور اس کا الٹ بھی",
                                            *(self.mood_note(fact, self.closed) or self.mood_note(opposite(fact), self.closed))))


    def ask(self, meaning):
        """قیمت کا سوال، جیسے 2 + 3 ؟"""
        return self.verdict(meaning, answer=Answer.LATER, notes=("قیمت Evaluator نکالے گا",))


def judge(source):
    """پوری عبارت لیتا ہے، Judged دیتا ہے۔ اگلا مرحلہ یہی بلائے گا۔"""
    elaborated = elaborate(source)
    court = Judge(elaborated)
    court.run()
    return Judged(court.verdicts, elaborated.names,
                  sorted(elaborated.errors + court.errors, key=lambda error: (error.line, error.piece)))


# ================================================================ دکھانا


def text(fact):
    """بات اردو میں، گنتیوں کی جگہ حرف اور NAND کی جگہ «اگر … تو …» کے ساتھ۔ جو گیٹ أوْ سے بنا اس میں «… یا …»۔"""
    letters = list(islice(spare_letters(fact), 1 + max(depth for _, depth in inside(fact))))

    def written(node, depth):
        match node:
            case ForAll(_, body):
                return ForAll(letters[depth], written(body, depth + 1))
            case Nand(Nand(left, right), None):
                return Nand(Nand(written(left, depth), written(right, depth)))
            case Nand(left, None):
                return Nand(written(left, depth))
            case Nand(either=True):
                parts = []
                while isinstance(node, Nand) and node.either:
                    parts.append(written(opposite(node.left), depth))
                    node = opposite(node.right)
                return Either((*parts, written(node, depth)))
            case Nand(left, right):
                return IfThen(written(left, depth), written(opposite(right), depth))
        return change(node, lambda part, _: letters[depth - 1 - part.index] if isinstance(part, Bound) else None)

    return say(written(fact, 0))


def few(items):
    """لمبی فہرست کے پہلے چھ، اور باقی کی گنتی۔"""
    return "، ".join(items[:6]) + (f"، اور {len(items) - 6} اور" if len(items) > 6 else "")


def picture(world, goal, facts=()):
    """دنیا کا حال: کون سی چیز کیا ہے اور کیا نہیں۔"""
    names = list(dict.fromkeys(part.name for part, _ in chain(*map(inside, (goal, *facts)))
                               if isinstance(part, Holds) and part.name is not LESS))
    if len(names) > 5:                  # بہت سے نام ہوں تو صرف نتیجے والے
        names = [name for name in names if name in marks_in([goal])]
    asked = {world.names.get(thing, thing) for thing in things_in(goal)}
    busy = asked.union(*(sides for (name, sides) in world.facts if name in names))
    rows = [few([f"{term_text(name)} = {term_text(thing)}" for name, thing in world.names.items() if name != thing])]
    for thing in [thing for thing in world.things if thing in busy] or world.things[:1]:
        kinds = [f"{name.text} {'ہے' if (name, (thing,)) in world.facts else 'نہیں'}" for name in names if not name.sides]
        if kinds:
            rows.append(f"{term_text(thing)} {'، '.join(kinds)}")
    for name in names:
        if name.sides:
            true = [atom_text(Holds(name, sides)) for (other, sides) in world.facts if other is name]
            rows.append(f"({name.text}) صرف یہاں ہے: {few(true)}" if true else f"({name.text}) کہیں نہیں")
    if any(isinstance(part, Same) for part, _ in inside(goal)) and len(asked) > 1:
        rows.append(f"{' اور '.join(map(term_text, sorted(asked, key=term_text)))} الگ چیزیں ہیں")
    return "؛ ".join(filter(None, rows))


def proof_rows(proof, turned=None):
    """ثبوت کے قدم: (بات، دلیل)۔ «ہر» والی سطر اور اس کا ایک چیز پر لگنا ایک ہی قدم میں آتا ہے۔
    turned بدلی ہوئی بات ہے، اس کے قدم پر نشان لگتا ہے۔ لائبریری کے چھپے قدم اس قدم کی دلیل میں سمٹ جاتے ہیں جس کے کام آئے۔"""
    steps = proof.steps
    needed = {use for step in steps if step.rule is not Rule.ONE for use in step.uses} | {len(steps) - 1}
    hidden = [at for at, step in enumerate(steps) if at not in needed and step.rule in (Rule.LINE, Rule.ONE) or step.quiet]
    number = {}

    def shown(step):
        """وہ دکھائے ہوئے قدم جن پر step کھڑا ہے، چھپے قدموں کے پیچھے والے بھی"""
        return set().union(*({number[use]} if use in number else shown(steps[use]) for use in step.uses))

    def why(step):
        uses = [number.get(use) for use in step.uses]
        if step.note:
            return f"{step.note}، قدم {numbers(sorted(shown(step)))}" if shown(step) else step.note
        match step.rule:
            case Rule.LINE:
                return f"سطر {step.extra}"
            case Rule.ONE if step.uses[0] in hidden:
                before = why(steps[step.uses[0]])
                return before if before.endswith(Rule.ONE.value) else f"{before}، {Rule.ONE.value}"
            case Rule.ABSURD:
                return f"{step.rule.value}، قدم {uses[0]} سے {uses[1]} اور {uses[2]} ٹکرائے"
            case Rule.IF:
                return f"{step.rule.value}، قدم {uses[0]} مان کر {uses[1]} نکلا"
        return f"{step.rule.value}، قدم {numbers(sorted(uses))}" if uses else step.rule.value

    rows = []
    for at, step in enumerate(steps):
        if at not in hidden:
            number[at] = len(rows) + 1
            rows.append((text(step.fact), f"{why(step)}{'۔ یہ بدلی ہوئی بات ہے' if step.fact == turned else ''}"))
    return rows


def rows_of(proof, turned=None):
    """ثبوت کی سطریں، نمبر کے ساتھ"""
    return [f"{at}. {fact} ({why})" for at, (fact, why) in enumerate(proof_rows(proof, turned), 1)]


def describe(verdict):
    rows = [f"سطر {verdict.line}، {verdict.role.value}" + (f": {verdict.answer.value}" if verdict.answer else "")]
    if verdict.answer:
        rows += [f"  {text(fact)}" for fact in verdict.facts]
    rows += [f"  {note}" for note in verdict.notes]
    if verdict.figure:
        rows.append(f"  {verdict.figure}")
    if verdict.proof:
        rows += [f"  {row}" for row in rows_of(verdict.proof, verdict.turned and verdict.turned.fact)]
    if verdict.general:
        rows.append(f"  ثبوت ختم۔ اب ثابت ہے: {text(verdict.general)}")
    return "\n".join(rows)


def show(source, judge=judge):
    result = judge(source)
    for verdict in result.verdicts:
        if verdict.answer or verdict.notes:
            print(describe(verdict))
    judged = {verdict.line for verdict in result.verdicts}
    for error in result.errors:
        if error.line not in judged:    # رد ہوا نتیجہ اوپر اپنی وجہ کے ساتھ آ چکا
            print("غلطی:", error)


def main(judge=judge):
    if len(sys.argv) > 1:
        with open(sys.argv[1], encoding="utf-8-sig") as f:
            show(f.read(), judge)
        return
    print("سطریں لکھیں۔ خالی سطر پر سب کا فیصلہ آئے گا۔ بند کرنے کے لیے شروع میں ہی خالی سطر چھوڑیں۔")
    while True:
        lines = []
        try:
            while line := input("> ").strip():
                lines.append(line)
        except (EOFError, KeyboardInterrupt):
            print()
        if not lines:
            break
        show("\n".join(lines), judge)


if __name__ == "__main__":
    main()
