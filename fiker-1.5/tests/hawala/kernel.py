"""فکر لینگ کا Kernel

دیکھتا ہے کہ ہر نتیجہ (إذنْ) واقعی اوپر کی سطروں سے نکلتا ہے یا نہیں، اور سوال کا جواب دیتا ہے۔
مانے ہوئے نتیجے کے ساتھ دلیل آتی ہے، رد ہوئے نتیجے کے ساتھ وجہ۔ عددوں کا حساب، ناپ، نوع اور گنتی کا حساب بھی یہیں ہے۔
لائبریریاں جوڑنا اور جواب کے لفظ Evaluator کا کام ہے۔

1.1 کا مرکز چاروں شکلیں لیتا ہے۔ «ہر» والا سادہ حکم سیدھا بھی لگتا ہے (چیز موضوع ہے تو محمول بھی) اور محمول کی
طرف سے بھی (محمول نہیں تو موضوع بھی نہیں)، جس سے دوسری شکل بنتی ہے۔ تیسری شکل «بعض» کی مثالی چیز سے بنتی ہے۔
عکس، یعنی ایک ہی مقدمے کو الٹا پڑھنا، اور اس پر کھڑی چوتھی شکل بھی انہی سے نکلتی ہیں۔ «اگر ا تو ب» سے
ا ہو تو ب نکلتا ہے (وضعِ مقدم)، اور ب نہ ہو تو یہ کہ ا نہیں (رفعِ تالی)۔ ب سے ا، یا ا نہ ہونے سے ب نہ ہونا نہیں نکلتا۔
سیدھا ثبوت نہ ملے تو خلف (قاعدہ 3): بات کا الٹ مان کر ٹکراؤ نکلے تو بات ثابت ہے۔

سطریں ایک ساتھ سچ ہو سکتی ہیں یا نہیں، یہ 1 اور 0 کے حساب (ZeroOne) سے طے ہوتا ہے: شیء 1 ہے، لا شیء 0، ہر ا ب: ا × (1 − ب) = 0،
کوئی ا ب نہیں: ا × ب = 0، بعض: 0 نہیں۔ ثبوت کی سطریں اوپر والی شکلوں اور قاعدوں ہی سے لکھی جاتی ہیں۔

    python3 kernel.py            خود سطریں لکھ کر آزمائیں
    python3 kernel.py فائل.txt   پوری فائل پڑھیں

elaborator.py، resolver.py، parser.py اور lexer.py اسی فولڈر میں ہوں، یا ساتھ والے اپنے اپنے فولڈروں میں۔
"""

import sys
import unicodedata
from collections import deque
from dataclasses import dataclass, field, replace as updated
from enum import Enum
from fractions import Fraction
from functools import lru_cache
from math import floor, gcd, isqrt, lcm
from itertools import chain, combinations, count as numbering, islice, product
from pathlib import Path

for _name in ("elaborator", "Elaborator"):
    sys.path.append(str(Path(__file__).resolve().parent.parent / _name))

from elaborator import (LESS, Either, ForAll, Holds, IfThen, Nand, Role, Same, elaborate, less, opposite, say,
                        _atom as atom_text, _term as term_text, _together as together)
from parser import (MODALITIES, VARIABLES, Arithmetic, Constant, Individual, Listed, Negative, Number, ParseError, Pi,
                    Quantity, Root, Variable, WordDefinition)
from resolver import Job, Name

# ---------------------------------------------------------------- باتوں کی شکل
#
# Elaborator کی NAND والی شکل ہی چلتی ہے، صرف «ہر س» کے حرف کی جگہ گنتی آ جاتی ہے۔ یوں «ہر س: س جسم ہے»
# اور «ہر ص: ص جسم ہے» ایک ہی بات بن جاتے ہیں۔


@dataclass(frozen=True)
class Bound:
    """«ہر» کے اندر والی چیز۔ 0 سب سے قریب والے «ہر» کی ہے، 1 اس سے باہر والے کی۔"""
    index: int


@dataclass(frozen=True)
class Witness:
    """«بعض» والی بات کی مثالی چیز: وہ چیز جس کی وجہ سے source سچ ہے۔

    source ہی اس کی پہچان ہے، اس لیے ایک بات سے ہمیشہ ایک ہی چیز ملتی ہے اور دو باتوں کی چیزیں کبھی نہیں ملتیں۔"""
    source: object


COUNTED = (Arithmetic, Negative, Root, Pi, Listed)      # جن کا جواب calc نکالتا ہے
TERMS = (Individual, Constant, Variable, Number, Witness, Quantity, *COUNTED)
FACTS = (ForAll, Nand, Holds, Same)
ZERO = Number("0", None)


def spare_letters(*nodes):
    """وہ ویری ایبل جو nodes میں کہیں کھلے نہیں، جتنے چاہییں۔"""
    used = {variable.letter for node in nodes for variable in variables(node)}
    letters = chain(VARIABLES, (f"{VARIABLES[0]}{n}" for n in numbering(2)))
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
        case Witness(source):
            return Witness(change(source, swap, depth))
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
            case Witness(source):
                waiting.append((source, depth))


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
# پلان کے قاعدوں، NAND گیٹ، یا 1 اور 0 کے حساب پر پورا اترے۔ نیچے ڈھونڈنے والا حصہ غلطی کرے تو قدم یہاں رد ہو جاتا ہے۔
#
# calc حساب کرنے والا ہے (نیچے «حساب» والا حصہ)۔ حساب لے کر اس کا جواب اس کی ایک ہی مقرر شکل میں دیتا ہے، جیسے 8 یا
# 2 × √2، اور «3 < 5» لے کر سچ یا جھوٹ۔ جواب نہ نکلے تو None۔ وہ نہ ہو تو حساب کا کوئی قدم نہیں مانا جاتا۔ ہو تو ہر
# حساب یہاں دوبارہ کر کے دیکھا جاتا ہے۔
#
# laws جڑی ہوئی لائبریریوں کے قانون ہیں، جیسے الجبرا کا «س + ص = ص + س»۔ قانون کا حوالہ سطر کے حوالے جیسا ہے۔ اس سے
# آگے ہر قدم انہی قاعدوں سے چلتا ہے، چاہے وہ لائبریری نے لکھا ہو۔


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
    WITNESS = "بعض کی مثال"              # «بعض» والی بات سے اس کی مثالی چیز
    SOME = "ایک چیز ملی، اس لیے بعض"
    THING = "ہر چیز شيء ہے"
    OR = "یا، ایک حصہ سچ ہے"             # 1 − (1 − ا) × (1 − ب) = 1 جب ا = 1
    CASES = "یا کی دونوں صورتیں"
    SUM = "حساب"                         # calc کے ساتھ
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


def measure(term, calc):
    """(عدد، ناپ کی قسم) اگر term ناپ یا خالی عدد ہو۔ اکائیاں حساب کرنے والا جانتا ہے، وہ نہ جانے تو None۔"""
    of = getattr(calc, "measure", None)
    return of(term) if of else None


def measures(one, two, calc):
    """دونوں طرف ایک ہی قسم کا ناپ ہو تو (پہلا عدد، دوسرا عدد)۔ الگ قسموں کا مقابلہ نہیں ہوتا۔"""
    first, second = measure(one, calc), measure(two, calc)
    if first and second and first[1] == second[1] and (first[1] or second[1]):
        return first[0], second[0]
    return None


def by_sum(calc, fact):
    """حساب اپنے جواب کے برابر ہے (2 + 3 = 5)، یا دو جوابوں کی بات ہے: برابر نہیں، چھوٹا ہے، یا چھوٹا نہیں۔"""
    match fact:                             # پہلے ناپ
        case Same(one, two) if both := measures(one, two, calc):
            return one != two and both[0] == both[1]
        case Nand(Same(one, two), None) if both := measures(one, two, calc):
            return bare(both[0]) != bare(both[1])
        case Holds(name, sides) | Nand(Holds(name, sides), None) if name is LESS and (both := measures(*sides, calc)):
            return calc(less(*both)) is isinstance(fact, Holds)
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
        case Witness(source), Witness(other):
            pairs = (source, other),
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
                rest = rests[1] | rests[2]      # ٹکراؤ مانی ہوئی بات پر کھڑا ہو، ورنہ خلف نہیں
                return (self.opens(step.uses[0]) and step.uses[0] in rest and one == opposite(two) and fact == opposite(supposed),
                        rest - {step.uses[0]})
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
            case Rule.GATE, [one, two]:
                return fact == opposite(gate(one, two)), rest
            case Rule.WITNESS, [Nand(ForAll(_, body), None) as source]:
                return fact == opposite(put(body, Witness(source))), rest
            case Rule.SOME, [one]:
                match fact:
                    case Nand(ForAll(_, body), None):
                        return (isinstance(step.extra, TERMS) and whole(step.extra)
                                and one == opposite(put(body, step.extra))), rest
            case Rule.THING, []:
                return isinstance(fact, Holds) and fact.name.builtin, rest
            case Rule.OR, [one]:
                return isinstance(fact, Nand) and fact.right is not None and one in (opposite(fact.left), opposite(fact.right)), rest
            case Rule.CASES, [Nand(left, right), first, second] if right is not None:
                denied = opposite(fact)
                return (first == gate(opposite(left), denied) and second == gate(opposite(right), denied)), rest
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
        case Holds(name) if name.builtin:                   # شيء ہر چیز ہے
            return True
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


@dataclass(frozen=True)
class Law:
    """«ہر» والی ایک بات، کھلی ہوئی۔ parts اس کی شرط کے حصے ہیں: سب پورے ہوں تو قانون لگتا ہے۔
    شرط نہ ہو تو ہر چیز پر لگتا ہے۔ جس کا نتیجہ چھوٹی بات ہو وہ دو بار رکھا جاتا ہے: ایک بار سیدھا، اور ایک بار mirrored،
    جس کی شرط نتیجے کا نہ ہونا ہے۔ دوسری شکل کا کبریٰ اور «ہر» کے اندر والا رفعِ تالی اسی سے لگتے ہیں۔"""
    fact: object
    step: int
    size: int                           # کتنے «ہر» ہیں
    parts: tuple
    mirrored: bool = False              # محمول کی طرف سے

    @staticmethod
    def of(fact, step):
        size, body = 0, fact
        while isinstance(body, ForAll):
            size, body = size + 1, body.body
        match body:
            case Nand(left, right) if right is not None and not body.either:
                return Law(fact, step, size, tuple(together(left)))
        return Law(fact, step, size, ())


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
        elif not isinstance(part, Listed) and (is_number(part, calc) or measure(part, calc)):
            size = sum(1 for _ in inside(part))         # √2 ہلکا، −√2 بھاری: جو دوسرے کے اندر ہو وہ ہمیشہ ہلکا ہے
            row.append((0, size, term_text(part)))
            skip = size - 1
        else:
            leaf = isinstance(part, (Constant, Variable, Individual, Number))
            row.append((1 + isinstance(part, Variable), 1, term_text(part) if leaf else type(part).__name__ + getattr(part, "sign", "")))
    unknown = sum(1 for part, _, name in row if part and name != Listed.__name__)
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
    if not isinstance(fact, Same):
        return False
    if both := measures(fact.left, fact.right, calc):
        return bare(both[0]) != bare(both[1])
    return is_number(fact.left, calc) and is_number(fact.right, calc) and bare(fact.left) != bare(fact.right)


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
        self.gates = {}                 # گیٹ اور «بعض» والی باتیں (ایسا نہیں کہ ہر)
        self.used = set()               # «یا» جن کی صورتیں الگ الگ دیکھی جا رہی ہیں
        self.wait = {}                  # بات سے وہ گیٹ جو اس کے انتظار میں ہیں
        self.laws = ()
        self.short = {}                 # (سچ یا جھوٹ، نام) سے چھوٹی باتیں
        self.equal = {}                 # بھاری چیز سے اس کی Equal
        self.things = {}                # جن چیزوں کا ذکر آیا
        self.tried = set()
        self.helped = set()             # جو باتیں لائبریری دے چکی

    def copy(self):
        other = Branch(self.search)
        for name in ("known", "gates", "wait", "short", "used", "equal", "things", "tried", "helped"):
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
        if against is not None and self.search.strict:
            raise Clash(at, against)
        self.new.append(fact)           # ثبوت میں تلاش چلتی رہتی ہے، ورنہ ایک فالتو سطر صحیح دلیل کو روک دیتی

    def read(self, lines):
        """سب سطریں۔ برابریاں پہلے، تاکہ ہر برابری پر باقی سب باتیں دوبارہ نہ لکھنی پڑیں۔"""
        said = [(line, fact) for line, facts in lines.items() for fact in facts]
        for line, fact in said:
            if isinstance(fact, Same):
                self.learn(fact, self.search.write(Rule.LINE, fact, (), line))
                self.study()
        for line, fact in said:
            if not isinstance(fact, Same):
                self.learn(fact, self.search.write(Rule.LINE, fact, (), line))

    def apart(self, fact):
        """fact معلوم ہو تو اس کا قدم۔ «دو الگ عدد برابر نہیں» اور «3 < 5» حساب سے، اور «س شيء ہے» ہمیشہ معلوم ہے۔"""
        if fact not in self.known and isinstance(fact, Holds) and fact.name.builtin:
            return self.search.write(Rule.THING, fact)
        if (fact not in self.known and self.search.calc and (compares(fact) or isinstance(fact, Same) and
                measures(fact.left, fact.right, self.search.calc)) and by_sum(self.search.calc, fact)):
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

    def ready(self, node):
        """node ابھی، بغیر کچھ مانے، معلوم باتوں سے نکلتا ہو تو اس کا قدم۔ «اور» حصوں سے بنتا ہے، «بعض» ایک چیز سے۔"""
        at = self.find(node)
        if at is not None:
            return at
        write = self.search.write
        match node:
            case Nand(Nand(left, right), None):
                one = self.ready(left)
                two = None if one is None else self.ready(right)
                if two is not None:
                    return write(Rule.GATE, node, (one, two))
            case Nand(ForAll(_, body), None):
                for thing in self.candidates(body):
                    at = self.ready(opposite(put(body, thing)))
                    if at is not None:
                        return write(Rule.SOME, node, (at,), thing)
            case Nand(left, right) if right is not None:           # «یا»: ایک حصہ سچ ہو تو پوری بات سچ ہے
                for side in (left, right):
                    at = self.ready(opposite(side))
                    if at is not None:
                        return write(Rule.OR, node, (at,))
        return None

    def candidates(self, body):
        """«بعض» کن چیزوں سے ثابت ہو سکتا ہے۔ ہر معلوم چیز دیکھی جاتی ہے، «بعض» کی مثالی چیز بھی۔"""
        for thing in list(self.things):
            self.search.spend()
            yield thing

    def study(self):
        """ہر نئی بات سے جو سیدھا نکلتا ہے۔ پرانی باتیں پہلے، اس لیے ثبوت چھوٹا رہتا ہے۔"""
        write = self.search.write
        while self.new:
            fact = self.new.popleft()
            at = self.known[fact]
            for waiting in self.wait.get(fact, ()):
                self.use(waiting)
            match fact:
                case ForAll():
                    law = Law.of(fact, at)
                    side = denial_side(fact)
                    self.laws += (law, updated(law, parts=(side,), mirrored=True)) if side else (law,)
                case Nand(Nand(left, right), None):
                    self.learn(left, write(Rule.GATE, left, (at,)))
                    self.learn(right, write(Rule.GATE, right, (at,)))
                case Nand(Same(left, right), None) if left == right:
                    raise Clash(at, write(Rule.SELF, fact.left))
                case Nand(ForAll(_, body), None):
                    self.gates[fact] = at
                    if not nested(fact):
                        example = opposite(put(body, Witness(fact)))
                        self.learn(example, write(Rule.WITNESS, example, (at,)))
                case Nand(left, right) if right is not None:
                    self.gates[fact] = at
                    for side in (left, right):
                        for part in dict.fromkeys(awaited(side)):
                            self.wait[part] = (*self.wait.get(part, ()), fact)
                    self.use(fact)
                case Same():
                    self.join(fact, at)
                    continue
                case _:
                    if kind := literal(fact):
                        self.short[kind] = (*self.short.get(kind, ()), fact)
            self.meet(fact)

    def use(self, waiting):
        """قاعدہ 2: «اگر» کی شرط سچ نکلی تو نتیجہ لازم، اور نتیجہ جھوٹا نکلا تو شرط بھی جھوٹی (رفعِ تالی)۔
        «یا» میں ایک حصہ جھوٹا ہو تو دوسرا لازم۔"""
        for side, other in ((waiting.left, waiting.right), (waiting.right, waiting.left)):
            result = opposite(other)
            if result not in self.known and (at := self.ready(side)) is not None:
                self.learn(result, self.search.write(Rule.RESULT, result, (self.known[waiting], at)))

    def join(self, fact, at):
        """برابری ملی: سب باتیں ہلکی چیز کے ساتھ نئے سرے سے لکھی جاتی ہیں۔"""
        light, heavy = sorted((fact.left, fact.right), key=lambda term: heavier(term, self.search.calc))
        known, equal, things, used, helped = self.known, self.equal, self.things, self.used, self.helped
        self.__init__(self.search)
        self.helped, self.used = helped, used
        self.equal = {old: one for old, one in equal.items() if replace(old, heavy, light) == old}
        self.equal[heavy] = Equal(heavy, light, at, next(self.search.turns))
        kept = {one.why for one in self.equal.values()}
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
        """جہاں قانون کی شرط پوری ہو وہاں لگاتا ہے، جب تک کچھ نیا نکلتا رہے یا goal مل جائے۔"""
        self.study()
        while goal not in self.known:
            found = []
            for law in self.laws:
                if law.mirrored and literal(law.parts[0]) not in self.short and not compares(law.parts[0]):
                    continue            # محمول والی کوئی بات معلوم ہی نہیں، حد خرچ نہ ہو
                for bound in list(self.fits(law.parts, {})):
                    if not all(map(self.is_thing, bound.values())):
                        continue        # حساب سے بنی چیز پر قانون پھر نہیں لگتا، meet() کی طرح
                    open_ = [index for index in range(law.size) if index not in bound]
                    for chosen in product(list(self.things), repeat=len(open_)):
                        self.search.spend()
                        things = {**bound, **dict(zip(open_, chosen))}
                        key = law.fact, law.mirrored, tuple(sorted(things.items()))
                        if key not in self.tried and all(self.met(law, self.placed(part, things)) is not None
                                                         for part in law.parts):
                            self.tried.add(key)
                            found.append((law, things))
            if not found:
                for waiting in [fact for fact in self.gates if fact.right is not None     # «اگر بعض …» والی شرط
                                and any(isinstance(part, ForAll) for part, _ in inside(fact))]:
                    self.use(waiting)
                if not self.new:
                    return
            for law, things in found:
                self.apply(law, things)
            self.study()

    def fits(self, parts, things):
        """شرط کے حصوں کو معلوم چھوٹی باتوں سے ملاتا ہے۔ جو حصہ چھوٹی بات نہیں، یا حساب سے بھی طے ہو سکتا ہے،
        اسے چھوڑ کر آگے چلتا ہے۔ وہ چیزیں بھرنے کے بعد پرکھا جاتا ہے۔"""
        self.search.spend()
        if not parts:
            yield things
            return
        first, *rest = parts
        kind = literal(first)
        if kind and not kind[1].builtin:
            for fact in self.short.get(kind, ()):
                more = fit(first, fact, things)
                if more is not None:
                    yield from self.fits(rest, more)
            if not (compares(first) or any(isinstance(part, COUNTED) for part, _ in inside(first))):
                return
        yield from self.fits(rest, things)

    @staticmethod
    def placed(part, things):
        return change(part, lambda node, depth: things.get(node.index - depth) if isinstance(node, Bound) else None)

    def apply(self, law, things):
        """قاعدہ 1، باہر والے «ہر» سے شروع کر کے، پھر قاعدہ 2 اگر شرط ہو۔"""
        fact, at = law.fact, law.step
        for index in reversed(range(law.size)):
            fact = put(fact.body, things[index])
            at = self.search.write(Rule.ONE, fact, (at,), things[index])
        if law.parts and isinstance(fact, Nand) and fact.right is not None:
            side, other = (fact.right, fact.left) if law.mirrored else (fact.left, fact.right)
            met = self.met(law, side)
            if met is not None:
                result = opposite(other)
                self.learn(result, self.search.write(Rule.RESULT, result, (at, met)))
                return
        self.learn(fact, at)

    def met(self, law, part):
        """قانون کی شرط پوری ہو تو اس کا قدم۔"""
        return self.ready(part)


def awaited(side):
    """وہ باتیں جن میں سے کسی کے معلوم ہونے پر side دوبارہ دیکھنی ہے: وہ خود، اس کے «اور» والے حصے، اور «یا» کا ہر حصہ۔"""
    yield side
    for one in together(side):
        yield one
        if isinstance(one, Nand) and one.right is not None:
            yield from awaited(opposite(one.left))
            yield from awaited(opposite(one.right))


def denial_side(fact):
    """«ہر … اگر ا تو ب» میں ب چھوٹی بات ہو تو وہ بات جس کے سچ ہونے سے ا جھوٹا نکلتا ہے، ورنہ None۔"""
    while isinstance(fact, ForAll):
        fact = fact.body
    match fact:
        case Nand(left, right) if right is not None and not fact.either and left != right:
            kind = literal(right)
            return right if kind and not kind[1].builtin else None
    return None


def nested(fact):
    """مثالی چیز کے اندر پھر مثالی چیز۔ «ہر انسان کا باپ کوئی انسان ہے» جیسی بات سے مثالیں کبھی ختم نہ ہوتیں،
    اس لیے دو تہوں کے بعد نئی مثال نہیں لی جاتی۔"""
    return any(isinstance(part, Witness) and any(isinstance(piece, Witness) for piece, _ in inside(part.source))
               for part, _ in inside(fact))


class Search:
    """ثبوت ڈھونڈتا ہے اور جانچنے والے حصے کے قدموں میں لکھتا ہے۔"""

    def __init__(self, lines, goal, limit, calc=None, libraries=()):
        self.left, self.calc, self.libraries = limit, calc, libraries
        self.strict = False             # ٹکراؤ پر رکنا ہے، خلف اور contradiction کے لیے
        self.denying = False            # خلف کے لیے الٹ مانا ہوا ہے، اس کے اندر پھر خلف نہیں
        self.plain = {}                 # لائبریری کے وہ قدم جو کسی بات پر کھڑے نہیں، دوبارہ نہ لکھنے پڑیں
        self.answers = {}               # حساب سے (اس کا جواب، قدم)، یا None جب جواب نہ نکلے
        self.turns = numbering(1)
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
        """ثبوت کے قدم، آخری قدم goal ہے۔ نہ ملے تو None، حد پوری ہو جائے تو Tired۔"""
        for line, facts in self.lines.items():
            for fact in facts:
                if fact == self.goal:
                    return [Step(fact, Rule.LINE, (), line)]
        branch = Branch(self)
        branch.meet(self.goal)
        if not branch.things:           # کم از کم ایک چیز تو ہے
            branch.meet(next(self.spare))
        try:
            branch.read(self.lines)
        except Clash:
            pass                        # سطروں کا اپنا ٹکراؤ کسی بات کا ثبوت نہیں، خلف میں الٹ مانا جاتا ہے
        at = self.prove(branch, self.goal)
        return None if at is None else trim(self.steps, at)

    def saturate(self, branch, goal):
        """معلوم باتوں سے آگے جو کچھ نکلتا ہے۔ لائبریری سے صرف چھوٹی بات یا «یا» والی بات پوچھی جاتی ہے۔"""
        match goal:
            case Holds() | Same() | Nand(Holds() | Same(), None):
                ask = True
            case _:
                ask = isinstance(goal, Nand) and goal.either
        try:
            while True:
                branch.settle(goal)
                if not ask or branch.find(goal) is not None or not self.help(branch, goal):
                    return
        except Clash:
            pass

    def prove(self, branch, goal):
        """goal کا قدم، نہ ملے تو None۔ «ہر» ہو تو ایک نئی چیز لی جاتی ہے، «اگر» ہو تو شرط مانی جاتی ہے،
        «اور» کے دونوں حصے الگ ثابت ہوتے ہیں، «یا» کی دونوں صورتیں الگ دیکھی جاتی ہیں۔ کچھ نہ ملے تو خلف۔"""
        self.spend()
        self.saturate(branch, goal)
        at = branch.ready(goal)
        if at is not None:
            return at
        match goal:
            case ForAll(_, body):
                thing = next(self.spare)
                inner = branch.copy()
                inner.meet(thing)
                at = self.prove(inner, put(body, thing))
                return None if at is None else self.write(Rule.EVERY, goal, (at,), thing)
            case Nand(Nand(left, right), None):
                one = self.prove(branch, left)
                two = None if one is None else self.prove(branch, right)
                if two is not None:
                    return self.write(Rule.GATE, goal, (one, two))
            case Nand(left, right) if right is not None:
                if goal.either:
                    for side in (left, right):
                        at = branch.ready(opposite(side))
                        if at is not None:
                            return self.write(Rule.OR, goal, (at,))
                supposed, inner = self.assuming(branch, left)
                at = self.prove(inner, opposite(right))
                if at is not None:
                    return self.write(Rule.IF, goal, (supposed, at), without=supposed)
        at = self.cases(branch, goal)
        return self.absurd(branch, goal) if at is None and not self.denying else at

    def absurd(self, branch, goal):
        """قاعدہ 3، خلف: goal کا الٹ مان کر کوئی بات اور اس کا الٹ دونوں نکلیں تو goal ثابت ہے۔"""
        denied, inner = self.suppose(opposite(goal)), branch.copy()
        self.strict = self.denying = True
        try:
            inner.learn(opposite(goal), denied)
            inner.settle()
            while self.help(inner):
                inner.settle()
        except Clash as clash:
            one, two = clash.args
            if denied not in self.needs[one] | self.needs[two]:
                return None
            return self.write(Rule.ABSURD, goal, (denied, one, two), without=denied)
        finally:
            self.strict = self.denying = False
        return None

    def assuming(self, branch, fact):
        """fact مان کر ایک الگ شاخ: (ماننے کا قدم، شاخ)"""
        supposed, inner = self.suppose(fact), branch.copy()
        try:
            inner.learn(fact, supposed)
        except Clash:
            pass
        return supposed, inner

    def cases(self, branch, goal):
        """«ا یا ب» معلوم ہو، اور ا سے بھی goal نکلے اور ب سے بھی، تو goal ثابت ہے۔"""
        for one, at in list(branch.gates.items()):
            if (one.right is None or not one.either or one in branch.used
                    or opposite(one.left) in branch.known or opposite(one.right) in branch.known):
                continue
            ways = []
            for side in (one.left, one.right):
                part = opposite(side)
                supposed, inner = self.assuming(branch, part)
                inner.used.add(one)
                found = self.prove(inner, goal)
                if found is None:
                    break
                ways.append(self.write(Rule.IF, gate(part, opposite(goal)), (supposed, found), without=supposed))
            else:
                return self.write(Rule.CASES, goal, (at, *ways))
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

def contradiction(lines, calc=None, libraries=(), things=()):
    """سطروں سے آگے چلتے ہوئے کوئی بات اور اس کا الٹ دونوں نکلیں تو وہ سطریں جن سے نکلے، ورنہ None۔
    یہ خلف نہیں: یہاں کچھ مانا نہیں جاتا، صرف ٹکراؤ پکڑا جاتا ہے۔
    things: وہ چیزیں جو لکھی نہ ہوں تب بھی «ہر» والی باتیں ان پر لگائی جائیں (قاعدہ 1)۔"""
    search = Search(lines, Same(ZERO, ZERO), LIMITS[0], calc, libraries)
    search.strict = True
    branch = Branch(search)
    try:
        branch.read(lines)
        for thing in things:
            branch.meet(thing)
        if not branch.things:
            branch.meet(next(search.spare))
        branch.settle()
        while search.help(branch):
            branch.settle()
    except Clash as clash:
        return sorted({step.extra for at in clash.args for step in trim(search.steps, at) if step.rule is Rule.LINE})
    except (Tired, RecursionError):
        pass
    return None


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

    لائبریری اپنا ہر قدم اسی میں لکھتی ہے، قاعدوں، حساب یا اپنے قانون سے۔ یہاں کچھ نہیں مانا جاتا: پورا ثبوت آخر میں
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

    def both(self, one, two):
        """دو باتوں سے «ایک اور دوسری»"""
        return self.write(Rule.GATE, opposite(gate(self[one], self[two])), (one, two))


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


def small_world(facts, limit, calc=None, more=()):
    """ایک سے چار چیزوں کی دنیا جس میں facts سب سچ ہوں، ناموں کی گنتی جتنی بڑی بھی۔ نہ ملے تو None۔
    کون سا عدد چھوٹا ہے یہ calc بتاتا ہے، باقی سب حکم آزمائے جاتے ہیں۔ more: اور کتنی چیزوں کی دنیائیں آزمانی ہیں۔"""
    names = list(dict.fromkeys(thing for fact in facts for thing in things_in(fact)))
    marks = [name for name in names if is_number(name, calc)]
    if any(isinstance(name, COUNTED) and name not in marks for name in names):
        return None                                     # جس عدد کی قیمت نہیں نکلتی وہ کسی اور کے برابر ہو سکتا ہے
    smaller = {(one, two): calc(less(one, two)) for one in marks for two in marks} if calc else {}
    world = World(range(0), left=limit)
    for size in sorted({*more} or {1, 2, 3, 4, len(names) or 1, len(names) + 1}):
        world.things = range(size)
        seated, order = None, {}        # عدد اسی جگہ رہیں تو چھوٹے بڑے کا جدول دوبارہ نہیں بنتا، صرف نقل ہوتا ہے
        for places in seats(names, marks, size):
            world.names = dict(zip(names, places))
            if (now := [world.names[mark] for mark in marks]) != seated:
                seated = now
                order = {(LESS, (world.names[one], world.names[two])): yes for (one, two), yes in smaller.items()}
            world.facts = order.copy()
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
    if sum(name in marks for name in names[len(taken):]) > size - len(numbers):
        return                                          # باقی عددوں کے لیے الگ چیزیں بچی ہی نہیں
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
                 {(name, tuple([things.get(side, side) for side in sides])): True
                  for (name, sides), yes in world.facts.items() if yes}, unsaid=False)


# ================================================================ ثبوت یا مثال

LIMITS = 20_000, 100_000               # پہلے تھوڑی تلاش، پھر زیادہ۔ وقت نہیں گنا جاتا، اس لیے جواب ہر بار ایک رہتا ہے


@dataclass(frozen=True)
class Finding:
    """یا proof ہے، یا world جس میں سب سطریں سچ ہیں اور بات جھوٹی، یا دونوں خالی۔"""
    proof: Proof = None
    world: World = None
    sums: bool = False                  # فیصلہ حساب پر ٹھہرا ہے


def decide(lines, goal, limits=LIMITS, clashing=False, calc=None, libraries=(), provable=True):
    """goal ان سطروں سے نکلتا ہے یا نہیں۔ clashing: سطریں آپس میں ٹکراتی ہیں، تو سب دیکھنی پڑتی ہیں۔
    calc: حساب کرنے والا، نہ ہو تو جو بات حساب پر ٹھہرے وہ طے نہیں ہوتی۔ libraries: جڑی ہوئی لائبریریاں۔"""
    lines = lines if clashing else related(lines, goal)
    facts = [count_in(fact, calc) for fact in (opposite(goal), *chain(*lines.values()))]
    for limit in limits:
        sums = any(counts(part) for fact in facts for part, _ in inside(fact))
        try:
            steps = provable and Search(lines, goal, limit, calc, libraries).run()
            if steps:
                return Finding(check(lines, goal, steps, calc, laws_of(libraries)))
        except (Tired, Refused, RecursionError):
            pass
        if sums:                        # صرف عددوں والا حساب ہو تو مثال بن سکتی ہے
            nothing = World((), calc=calc)
            sums = not all(counted(part, nothing) for fact in facts for part, _ in inside(fact))
        try:
            world = None if sums else small_world(facts, limit, calc)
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
            case Holds(name, _) if not name.builtin:            # شيء سے دو سطروں کا تعلق نہیں بنتا
                found.add(name)
            case Same(left, right) if not (whole(left) and whole(right)):
                found.add(Same)
            case Individual() | Constant() | Variable() | Number():
                found.add(part)
    return found


# ================================================================ محصورات کی پہچان


class Form(Enum):
    ALL = "موجبہ کلیہ"
    NONE = "سالبہ کلیہ"
    SOME = "موجبہ جزئیہ"
    NOT_ALL = "سالبہ جزئیہ"


def plain(form, one, two):
    """«ہر one two ہے» اور باقی تین۔ لفظ نوع ہوں یا نسبتیں، دونوں کے لیے۔"""
    sides = (Bound(1), Bound(0)) if one.sides else (Bound(0),)
    two = Holds(two, sides)
    fact = Nand(Holds(one, sides), opposite(two) if form in (Form.ALL, Form.NOT_ALL) else two)
    for _ in sides:
        fact = ForAll(None, fact)
    return fact if form in (Form.ALL, Form.NONE) else opposite(fact)


def order(fact):
    """بات کے نام، لکھنے کی ترتیب میں۔ «ہر» اور «بعض» والی بات میں پہلا نام موضوع ہے، دوسرا محمول۔"""
    return tuple(dict.fromkeys(part.name for part, _ in inside(fact) if isinstance(part, Holds)))


# ================================================================ شکل اور ضرب کا نام
#
# یہ صرف نام ہے۔ ثبوت بننے اور جانچے جانے کے بعد اسی کو پڑھ کر نکلتا ہے، اس لیے کسی فیصلے پر اثر نہیں ڈالتا۔
# شکل اس سے بنتی ہے کہ حدِ اوسط دونوں مقدموں میں کہاں ہے، اور ضرب اس سے کہ دونوں مقدمے کس قسم کے ہیں۔

MOODS = {                               # چاروں شکلوں کی ضربیں، شرح تہذیب کی ترتیب سے: (صغریٰ، کبریٰ)
    "پہلی": ((Form.ALL, Form.ALL), (Form.ALL, Form.NONE), (Form.SOME, Form.ALL), (Form.SOME, Form.NONE)),
    "دوسری": ((Form.ALL, Form.NONE), (Form.NONE, Form.ALL), (Form.SOME, Form.NONE), (Form.NOT_ALL, Form.ALL)),
    "تیسری": ((Form.ALL, Form.ALL), (Form.ALL, Form.NONE), (Form.SOME, Form.ALL), (Form.SOME, Form.NONE),
              (Form.ALL, Form.SOME), (Form.ALL, Form.NOT_ALL)),
    "چوتھی": ((Form.ALL, Form.ALL), (Form.ALL, Form.SOME), (Form.NONE, Form.ALL), (Form.ALL, Form.NONE),
              (Form.SOME, Form.NONE)),
}
ORDER = "پہلی", "دوسری", "تیسری", "چوتھی", "پانچویں", "چھٹی"
# حدِ اوسط (صغریٰ میں موضوع ہے؟، کبریٰ میں موضوع ہے؟)۔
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
    match simple(fact):
        case Form.SOME, kind, top if not isinstance(top, TERMS) and top.builtin:           # بعضُ حييٍ شيءٌ
            return kind in kinds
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
            (one, begins, _, at), (two, other, _, to) = *first, *second
            figure = FIGURES.get((begins == middle, other == middle))
            if figure and (one, two) in MOODS[figure]:
                return Figure(figure, ORDER[MOODS[figure].index((one, two))], (at,), (to,))
    return None


# ================================================================ جج: پوری عبارت، سطر بہ سطر


NECESSARY, ALWAYS, POSSIBLE = MODALITIES                                  # parser والی لکھائی
SHOWN = {NECESSARY: "ضروری", ALWAYS: "ہمیشہ", POSSIBLE: "ممکن"}           # دکھانے کے لیے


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
    modality: str = ""                  # جہت: حکم اور فرض پر لکھی ہوئی، نتیجے اور جواب پر ثبوت سے نکلی

    @property
    def figure(self):
        """دلیل کی شکل اور ضرب کا نام، صرف دکھانے کے لیے۔ چار شکلوں میں سے نہ ہو تو None۔"""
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


MOST_THINGS = 12                        # «شاید سچ نہیں» کی تنبیہ کے لیے اس سے بڑی دنیا نہیں دیکھی جاتی


def things_needed(facts):
    """باتیں کبھی سچ ہو سکتی ہیں تو کتنی چیزوں کی دنیا ضرور کافی ہے: ہر نام کی ایک، اور ہر «بعض» کی ایک۔
    «ہر کے لیے کوئی» والی بات ہو تو ایسی کوئی حد نہیں، None۔"""
    somes = somes_in(facts)
    return None if somes is None else max(1, somes + len({thing for fact in facts for thing in things_in(fact)}))


def somes_in(facts):
    """کتنے «بعض» ہیں۔ کوئی «بعض» کسی «ہر» کے اندر ہو تو None۔"""
    somes = 0
    waiting = [(fact, True, False) for fact in facts]      # (بات، سیدھی ہے یا نفی کے اندر، «ہر» کے اندر ہے)
    while waiting:
        node, straight, under_every = waiting.pop()
        match node:
            case ForAll(_, body) if straight:
                waiting.append((body, True, True))
            case ForAll(_, body):                           # «ہر» کی نفی، یعنی «بعض»
                if under_every:
                    return None
                somes += 1
                waiting.append((body, False, False))
            case Nand(left, right):
                waiting += [(side, not straight, under_every) for side in (left, right) if side is not None]
    return somes


def never_true(facts):
    """(پوری تلاش کے بعد بھی کوئی دنیا نہیں؟، ملی ہوئی دنیا)۔ تلاش ادھوری رہے تو (False، None)۔
    facts چھوٹی دنیاؤں میں سچ نہ نکلی ہوں تبھی بلایا جاتا ہے۔

    پہلے چھوٹے ٹکڑے دیکھے جاتے ہیں: «بعض» سے خالی باتیں، پھر ان کے ساتھ ایک ایک «بعض» والی بات۔ کوئی ٹکڑا ہی سچ
    نہ ہو سکے تو سب بھی نہیں، اور ٹکڑے کی تلاش سستی اور پوری ہوتی ہے۔"""
    need = things_needed(facts)
    if need is None:                        # «ہر کے لیے کوئی»: کوئی حد نہیں، چھوٹی دنیاؤں پر ہی بات ہوتی ہے
        return True, None
    if need <= 4:                           # small_world یہ سب دنیائیں دیکھ چکا ہے
        return True, None
    base = [fact for fact in facts if not somes_in([fact])]
    for part in (base, *([*base, fact] for fact in facts if somes_in([fact]))):
        size = things_needed(part)
        try:
            if size <= MOST_THINGS and not small_world(part, LIMITS[-1], more=(size,)):    # ایک سائز کی تلاش پوری ہے
                return True, None
        except (Tired, RecursionError):
            pass
    if need <= MOST_THINGS:                 # چھوٹی دنیا ہو تو بڑی بھی ہوتی ہے، اس لیے ایک ہی سائز کافی ہے
        try:
            world = small_world(facts, LIMITS[-1], more=(need,))
            return world is None, world
        except (Tired, RecursionError):
            pass
    return False, None


def said_of_measure(facts):
    """کسی نوع یا نسبت کا حکم جس چیز پر لگا وہ «2 سنمٌ» جیسا ناپ ہو تو وہ ناپ، ورنہ None۔"""
    return next((piece for fact in facts for part, _ in inside(fact) if isinstance(part, Holds) and part.name is not LESS
                 for side in part.sides for piece, _ in inside(side) if isinstance(piece, Quantity)), None)


def logic_only(fact):
    """بات میں حساب، عدد، ناپ یا برابری نہیں، اس لیے بنائی ہوئی مثال میں اسے پورا پرکھا جا سکتا ہے۔"""
    return not any(counts(part) or isinstance(part, (Same, Number, Quantity)) for part, _ in inside(fact))


# ================================================================ حساب: عدد، ناپ، نوع اور موازنے

# ---------------------------------------------------------------- عدد

LONGEST = 1000                          # اس سے زیادہ ہندسوں کا حساب نہیں ہوتا


SHORT = 10                              # اعشاریہ کے بعد اتنے ہندسوں تک پورا عدد ہی کافی ہے، تقریبی نہیں لکھا جاتا


ZERO = Number("0", None)


NO_NUMBER = "کوئی عدد نہیں"


NEVER = {"÷": "صفر سے تقسیم نہیں ہوتی", "√": "منفی عدد کا جذر نہیں ہوتا"}


# عدد {(0، 1): 3/2, (0، 5): 1/2} کی شکل میں گنے جاتے ہیں، یعنی 3/2 + √5/2۔ چابی میں پہلا عدد π کی قوت ہے، دوسرا جذر کے
# نیچے والا، یعنی (1، 1) خود π ہے۔ جذر کے نیچے ہمیشہ ایسا عدد رہتا ہے جس میں کوئی مربع نہیں، اور π کسی جذر سے نہیں بنتا،
# اس لیے ہر عدد کی ایک ہی شکل بنتی ہے، اور دو عدد تبھی برابر ہیں جب ان کی شکل ایک ہو۔
# فہرست (3، 4) اسی شکل کے جوابوں کا tuple ہے۔

PLAIN = Fraction(0), 1                  # جس حصے میں نہ π ہے نہ جذر


ONE = {PLAIN: Fraction(1)}


MINUS = {PLAIN: Fraction(-1)}


ROOTS = 32                              # ایک عدد میں اس سے زیادہ الگ جذر نہیں گنے جاتے


POWERS = 40                             # π کی اس سے بڑی قوت نہیں گنی جاتی


class NoAnswer(Exception):
    """حساب کا جواب نہیں: نامعلوم حرف، صفر سے تقسیم، منفی عدد کا جذر، یا بہت بڑا عدد۔"""


def count(term):
    """حساب کا پورا جواب اوپر والی شکل میں، ورنہ NoAnswer۔"""
    match term:
        case Number(digits) if len(digits) <= 4 * LONGEST:
            return clean({PLAIN: Fraction(digits.replace("−", "-"))})
        case Pi():
            return {(Fraction(1), 1): Fraction(1)}
        case Listed(parts):
            return tuple(map(count, parts))
        case Negative(inner):
            return scaled(count(inner), MINUS)
        case Root(inner):
            return root(one_number(count(inner)))
        case Arithmetic("^", base, Number(digits)):
            return power(one_number(count(base)), exponent(digits))
        case Arithmetic(sign, left, right):
            left, right = count(left), count(right)
            if sign in "+−":
                return added(left, right if sign == "+" else scaled(right, MINUS))
            if sign == "÷":
                return scaled(left, under_one(one_number(right)))
            return scaled(right, left) if isinstance(right, tuple) else scaled(left, right)
    raise NoAnswer


def one_number(answer):
    """جواب ایک عدد ہے تو وہی، فہرست ہو تو NoAnswer۔"""
    if isinstance(answer, tuple):
        raise NoAnswer
    return answer


def added(one, two):
    """جمع۔ دو پتے تبھی جمع ہوتے ہیں جب دونوں میں ایک جتنے عدد ہوں: (3، 4) + (1، 2) = (4، 6)"""
    if isinstance(one, tuple) and isinstance(two, tuple) and len(one) == len(two):
        return tuple(plus(one_number(left), one_number(right)) for left, right in zip(one, two))
    return plus(one_number(one), one_number(two))


def scaled(one, many):
    """ایک عدد سے ضرب: 2 × (3، 4) = (6، 8)۔ دو پتوں کی ضرب × سے نہیں ہوتی۔"""
    one_number(many)
    return tuple(times(one_number(part), many) for part in one) if isinstance(one, tuple) else times(one, many)


def clean(answer):
    """صفر والے حصے نکال کر۔ بہت بڑا ہو تو NoAnswer۔"""
    answer = {kind: part for kind, part in answer.items() if part}
    if len(answer) > ROOTS or any(max(abs(part.numerator), part.denominator, under) >= 10 ** LONGEST or abs(pies) > POWERS
                                  for (pies, under), part in answer.items()):
        raise NoAnswer
    return answer


def plus(one, two):
    return clean({kind: one.get(kind, 0) + two.get(kind, 0) for kind in {**one, **two}})


def times(one, two):
    found = {}
    for (pies, under), part in one.items():
        for (more, other), piece in two.items():
            both = gcd(under, other)            # √6 × √10 = 2 × √15
            new = pies + more, under * other // both ** 2
            found[new] = found.get(new, 0) + part * piece * both
    return clean(found)


def power(base, times_):
    if len(base) == 1 and all(max(abs(part.numerator), part.denominator, under).bit_length() * times_ > 8 * LONGEST
                              and (abs(part) != 1 or under != 1) for (_, under), part in base.items()):
        raise NoAnswer
    found = ONE
    while times_:
        if times_ % 2:
            found = times(found, base)
        times_ //= 2
        base = times(base, base) if times_ else base
    return found


def exponent(digits):
    """قوت پورا عدد ہی گنی جاتی ہے۔ «2 = 0.5» مان لیا گیا ہو تو قوت کی جگہ 0.5 بھی آ سکتا ہے، اس کا حساب نہیں ہوتا۔"""
    if not digits.isdigit():
        raise NoAnswer
    return int(digits)


def root(answer):
    """جذر۔ منفی عدد کا جذر نہیں ہوتا، اور جذر کے اندر جذر ابھی نہیں کھلتا۔ √(9 × π²) = 3 × π، اور √(9 × π) = 3 × √π"""
    if not answer:
        return answer
    ((pies, under), part), *more = answer.items()
    if more or under != 1 or part < 0 or pies.denominator != 1:
        raise NoAnswer
    out, under = square_out(part.numerator * part.denominator)              # √(2/3) = √6 ÷ 3
    return clean({(pies / 2, under): Fraction(out, part.denominator)})


@lru_cache(1000)
def square_out(number):
    """12 سے (2، 3)، کیونکہ 12 = 2² × 3۔ باقی عدد میں کوئی مربع نہیں رہتا۔ اتنا بڑا ہو کہ پتا نہ چلے تو NoAnswer۔"""
    out, under, factor = 1, 1, 2
    while factor <= 10_000 and factor * factor <= number:
        while number % factor ** 2 == 0:
            number, out = number // factor ** 2, out * factor
        if number % factor == 0:
            number, under = number // factor, under * factor
        factor += 1
    whole_root = isqrt(number)
    if whole_root ** 2 == number:
        return out * whole_root, under
    if number >= 10 ** 12:
        raise NoAnswer
    return out, under * number


def under_one(answer):
    """1 ÷ عدد۔ نیچے جذر ہو تو اوپر نیچے ایک ہی عدد سے ضرب دے کر اسے نیچے سے ہٹاتا ہے۔ 1 ÷ (1 + π) آگے نہیں کھلتا۔"""
    if not answer or len({pies for pies, _ in answer}) > 1:
        raise NoAnswer
    if len(answer) == 1:
        ((pies, under), part), = answer.items()
        return clean({(-pies, under): 1 / (part * under)})
    prime = first_factor(max(under for _, under in answer))
    other = {(pies, under): -part if under % prime == 0 else part for (pies, under), part in answer.items()}
    return times(other, under_one(times(answer, other)))


@lru_cache(1000)
def first_factor(number):
    return next((factor for factor in range(2, isqrt(number) + 1) if number % factor == 0), number)


@lru_cache(100)
def pi_digits(places):
    """π × 10^places کا پورا عدد والا حصہ۔ π = 16 × arctan(1/5) − 4 × arctan(1/239)"""
    size = 10 ** (places + 10)

    def arctan(under):
        found, piece, step = 0, size // under, 0
        while piece:
            found += piece // (2 * step + 1) * (-1) ** step
            piece, step = piece // under ** 2, step + 1
        return found
    return (16 * arctan(5) - 4 * arctan(239)) // 10 ** 10


@lru_cache(1000)
def size_between(pies, under, places):
    """√under × π^pies کن دو عددوں کے بیچ ہے"""
    ten = 10 ** places
    down = isqrt(under * ten ** 2)
    low, high = Fraction(down, ten), Fraction(down + (down ** 2 != under * ten ** 2), ten)
    if pies:
        small, big = Fraction(pi_digits(places), ten), Fraction(pi_digits(places) + 1, ten)
        if pies.denominator == 2:               # π^(3/2) = π × √π
            low *= Fraction(isqrt(pi_digits(2 * places)), ten)
            high *= Fraction(isqrt(pi_digits(2 * places)) + 1, ten)
        times_ = floor(pies)
        low, high = low * (small if times_ > 0 else big) ** times_, high * (big if times_ > 0 else small) ** times_
    return low, high


def between(answer, places):
    """عدد کن دو عددوں کے بیچ ہے، اعشاریہ کے بعد places ہندسوں تک۔"""
    low = high = Fraction(0)
    for (pies, under), part in answer.items():
        ends = [part * end for end in size_between(pies, under, places)]
        low, high = low + min(ends), high + max(ends)
    return low, high


def positive(answer):
    """عدد صفر سے بڑا ہے۔"""
    places = 20
    while answer:
        low, high = between(answer, places)
        if low > 0 or high < 0:
            return low > 0
        places *= 2
    return False


def exact(term):
    """حساب کا جواب ایک کسر کی شکل میں۔ جواب نہ ہو، فہرست ہو، یا اس میں جذر یا π رہ جائے تو None۔"""
    try:
        answer = one_number(count(term))
    except NoAnswer:
        return None
    return answer.get(PLAIN, Fraction(0)) if set(answer) <= {PLAIN} else None


def too_long(answer):
    return max(abs(answer.numerator), answer.denominator) >= 10 ** LONGEST


def written(answer):
    """پورے عدد کی ایک ہی تحریر: 8، −3، اعشاریہ ختم ہو جائے تو 3.5، ورنہ 10/3۔"""
    sign, top, bottom = "−" if answer < 0 else "", abs(answer.numerator), answer.denominator
    places, rest = 0, bottom
    for prime in (2, 5):
        power = 0
        while rest % prime == 0:
            rest, power = rest // prime, power + 1
        places = max(places, power)
    return f"{sign}{top}/{bottom}" if rest > 1 else sign + point(top * 10 ** places // bottom, places)


def point(digits, places):
    """35 اور 1 سے 3.5"""
    text = str(digits).zfill(places + 1)
    return f"{text[:-places]}.{text[-places:]}" if places else text


def number(answer):
    """عدد کی ایک ہی تحریر، زبان کی اپنی شکل میں: 8، 10/3، 2 × √2، (1 + √5) ÷ 2، 3 × π ÷ 4، یا (3، 4)"""
    if isinstance(answer, tuple):
        return Listed(tuple(map(number, answer)), None)
    if set(answer) <= {PLAIN}:
        return Number(written(answer.get(PLAIN, Fraction(0))), None)
    bottom, term = lcm(*(part.denominator for part in answer.values())), None
    for (pies, under), part in sorted(answer.items()):
        many = int(part * bottom)
        size = abs(many) if term else many
        times_, half = floor(pies), pies.denominator == 2
        pieces = [Root(Number(str(under), None))] * (under != 1) + [pi_power(times_)] * (times_ > 0) + [Root(PI)] * half
        if not pieces:
            piece = Number(written(Fraction(size)), None)
        else:
            piece = pieces[0]
            if size == -1:
                piece = Negative(piece)
            elif size != 1:
                piece = Arithmetic("×", Number(written(Fraction(size)), None), piece)
            for one in pieces[1:]:
                piece = Arithmetic("×", piece, one)
        if times_ < 0:                          # 1 ÷ (2 × π)
            under = pi_power(-times_)
            if len(answer) == 1 and bottom != 1:
                under, bottom = Arithmetic("×", Number(str(bottom), None), under), 1
            piece = Arithmetic("÷", piece, under)
        term = Arithmetic("+" if many > 0 else "−", term, piece) if term else piece
    return term if bottom == 1 else Arithmetic("÷", term, Number(str(bottom), None))


PI = Pi(None)


def pi_power(times_):
    return PI if times_ == 1 else Arithmetic("^", PI, Number(str(times_), None))


def near(term):
    """تقریبی عدد، اعشاریہ کے بعد چار ہندسے۔ بہت چھوٹا عدد ہو تو اتنے کہ صفروں کے بعد چار ہندسے آ جائیں۔
    پورا عدد خود چھوٹا سا اعشاری عدد ہو تو None۔ فہرست ہو تو اس کے ہر عدد کا۔"""
    if isinstance(term, Listed):
        parts = [near(part) for part in term.parts]
        return f"({'، '.join(about or term_text(part) for about, part in zip(parts, term.parts))})" if any(parts) else None
    if isinstance(term, Number) and "/" not in term.digits and len(term.digits.partition(".")[2]) <= SHORT:
        return None
    answer, more = count(term), 20
    places, size = 4, abs(between(answer, more)[0])
    while size * 10 ** places < 1000:
        places += 1
    while True:                         # جذر ہو تو دونوں سرے ایک ہی ہندسوں پر آ جائیں تبھی ہندسے پکے ہیں
        ends = {(abs(end) * 10 ** places * 2 + 1) // 2 for end in between(answer, places + more)}
        if len(ends) == 1:
            return ("" if positive(answer) else "−") + point(int(ends.pop()), places).rstrip("0").rstrip(".")
        more *= 2


def near_between(low, high):
    """دو بہت قریب عددوں کے بیچ والا تقریبی عدد، اعشاریہ کے بعد چار ہندسے۔ وہ اتنے قریب نہ ہوں تو None۔"""
    ends = exact(low), exact(high)
    if None in ends or ends[1] - ends[0] > Fraction(1, 10 ** 6):
        return None
    middle = Number(written(Fraction(round((ends[0] + ends[1]) / 2 * 10 ** 4), 10 ** 4)), None)
    return middle.digits


def with_near(term):
    """10/3 سے «10/3 (تقریباً 3.3333)»"""
    about = near(term)
    return f"{term_text(term)} (تقریباً {about})" if about else term_text(term)


@lru_cache(20_000)
def calc(asked):
    """حساب کا جواب اس کی ایک ہی مقرر شکل میں، اور «3 < 5» کا جواب سچ یا جھوٹ۔ جواب نہ نکلے تو None۔ Kernel یہی بلاتا ہے۔"""
    try:
        if isinstance(asked, Holds):
            small, big = (one_number(count(side)) for side in asked.sides)
            return positive(plus(big, times(small, MINUS)))
        return number(count(asked))
    except NoAnswer:
        return None


def tidy(node):
    """بات Kernel کی شکل میں، اور منفی عدد ایک ہی عدد۔"""
    def swap(part, _):
        if isinstance(part, Negative) and isinstance(inner := change(part.value, swap), Number):
            return calc(Negative(inner))
        return calc(part) if isinstance(part, Number) else None
    return change(nameless(node), swap)


# ---------------------------------------------------------------- عددوں والی مثال
#
# بات نہ ثابت ہو نہ اس کا الٹ، تو «معلوم نہیں» یا «رد» تبھی کہا جاتا ہے جب نامعلوم حرفوں کی جگہ عدد رکھ کر ایسی
# مثال مل جائے جس میں سب سطریں سچ ہوں اور بات جھوٹی۔ مثال نہ ملے تو جواب «ابھی طے نہیں» ہے۔

CLUE = 0                                # اشارے والی سطر کا نمبر، اصل سطریں 1 سے شروع ہوتی ہیں


SMALL = tuple(Number(digits, None) for digits in "0 1 2 3 4 5 6 7 8 9 10 −1 0.5".split())


TRIES = 2000


def example(lines, goal, meanings=None, strict=True):
    """حرفوں کے عدد جن پر سب سطریں سچ ہیں اور goal جھوٹا، اور وہ دنیا۔ نہ ملے تو None۔

    meanings حساب والی تعریفیں ہیں۔ جہاں ان کا نام آئے وہاں ان کا مطلب رکھ دیا جاتا ہے، پھر تعریف کی الگ ضرورت نہیں رہتی۔
    strict نہ ہو تو یہ صرف اندازہ ہے: جو بات «ہر عدد» کی ہے اسے چھوڑ دیا جاتا ہے۔"""
    meanings = meanings or {}
    said = [fact for facts in lines.values() for fact in facts]
    spare, new = spare_letters(goal, *said), set()
    plain = [unfold(fact, meanings) for fact in (goal, *said)]
    kept = [fact for fact in plain[1:] if not defines(fact, meanings)]
    left = {part.name for fact in (plain[0], *kept) for part, _ in inside(fact) if isinstance(part, Holds)}
    waiting = [opposite(plain[0]), *kept, *(fact for fact in plain[1:] if defines(fact, meanings) in left)]
    facts = []
    while waiting:
        match waiting.pop(0):
            case Nand(ForAll(_, body), None):           # ایسا نہیں کہ ہر: کوئی ایک چیز ہے جس پر بات جھوٹی ہے
                new.add(letter := next(spare))
                waiting.insert(0, unfold(opposite(put(body, letter)), meanings))
            case Nand(Nand(), None) as both:
                waiting = together(both) + waiting
            case fact:
                facts.append(count_in(fact, calc))
    given, again = {}, True
    while again:                                        # جس حرف کی قیمت لکھی ہے وہ پہلے
        again = False
        for fact in facts:
            match fact:
                case (Same(Constant() | Variable() as letter, answer) | Same(answer, Constant() | Variable() as letter)
                      ) if is_number(answer, calc):
                    given[letter], again = answer, True
                    facts = [count_in(replace(fact, letter, answer), calc) for fact in facts]
                    break
    if not strict:
        facts = [fact for fact in facts if all(whole(part) for part, _ in inside(fact) if counts(part))]
    parts = [part for fact in facts for part, _ in inside(fact) if counts(part)]
    if not all(map(whole, parts)):
        return None                                     # حساب «ہر» کے اندر ہے، چند عدد آزمانا کافی نہیں
    letters = dict.fromkeys(part for part in parts for part, _ in inside(part) if isinstance(part, (Constant, Variable)))
    letters |= dict.fromkeys(side for fact in facts for part, _ in inside(fact) if isinstance(part, Same)
                             for side in (part.left, part.right) if side in new)
    for facts, chosen in islice(chosen_numbers(facts, list(letters)), TRIES):
        try:
            world = small_world(facts, LIMITS[0] // 10, calc)
        except Tired:
            continue
        if world and all_true(facts, world):
            given |= chosen
            world = updated(world, names={**world.names, **given})
            for part in {part for fact in (goal, *said) for part, _ in inside(fact) if isinstance(part, Holds)}:
                if part.name in meanings and whole(part) and true_in(world, unfold(part, meanings)):
                    world.facts[part.name, tuple(world_value(side, world) for side in part.sides)] = True
            return given, world
    return None


def world_value(term, world):
    return value(count_in(replace_all(term, world.names), calc), world, ())


def replace_all(node, names):
    return change(node, lambda part, _: names.get(part) if isinstance(part, (Constant, Variable)) else None)


def true_in(world, fact):
    return all_true([count_in(replace_all(fact, world.names), calc)], world)


def whole_fact(fact):
    """بات کسی ایک چیز کی ہے، اس میں «ہر» نہیں۔"""
    return not any(isinstance(part, ForAll) for part, _ in inside(fact))


def opened(fact):
    """«ہر س: ...» میں س کو عام حرف سمجھ کر، تاکہ بات پڑھی جا سکے"""
    letters = spare_letters(fact)
    while isinstance(fact, ForAll):
        fact = put(fact.body, next(letters))
    return fact


def core(fact):
    """«ہر» ہٹا کر اندر کی بات۔"""
    while isinstance(fact, ForAll):
        fact = fact.body
    return fact


def defines(fact, meanings):
    """fact ان میں سے کسی تعریف کا گیٹ ہو تو اس کا نام، ورنہ None۔"""
    return next((name for name, (_, gates) in meanings.items() if fact in gates), None)


def unfold(node, meanings):
    """حساب والے نام کی جگہ اس کا مطلب، جیسے 4 (ضعف) 2 کی جگہ 4 = 2 + 2۔"""
    def swap(part, _):
        if isinstance(part, Holds) and part.name in meanings and all(map(whole, part.sides)):
            body, _ = meanings[part.name]
            for side in part.sides:
                body = put(body.body, side)
            return unfold(body, meanings)
        return None
    return change(node, swap)


def chosen_numbers(facts, letters):
    """حرفوں کی جگہ عدد رکھ کر: (باتیں، حرفوں کے عدد)۔ جو باتیں صاف جھوٹی نکلیں وہ نہیں دی جاتیں۔"""
    if not letters:
        if all(is_number(part, calc) for fact in facts for part, _ in inside(fact) if isinstance(part, COUNTED)):
            yield facts, {}
        return
    letter, *rest = letters
    seen = dict.fromkeys(part for fact in facts for part, _ in inside(fact) if is_number(part, calc))
    near_them = [Arithmetic(sign, part, Number(step, None)) for step in ("1", "0.1") for part in seen for sign in "+−"]
    guesses = [] if rest else [*guessed(facts, letter), *seen, *map(Negative, seen), *near_them]
    for answer in dict.fromkeys(filter(None, map(calc, (*SMALL[:len(SMALL) // len(letters) + 1], SMALL[-2], *guesses)))):
        new = [count_in(replace(fact, letter, answer), calc) for fact in facts]
        if not any(map(plainly_false, new)):
            for found, chosen in chosen_numbers(new, rest):
                yield found, {letter: answer, **chosen}


def plainly_false(fact):
    """5 = 6، 5 < 3، یا «5 = 5 نہیں»"""
    match fact:
        case Holds():
            return counts(fact) and calc(fact) is False
        case Nand(Holds() as inner, None):
            return counts(inner) and calc(inner) is True
        case Nand(Same(one, two), None):
            return one == two
    return two_numbers(fact, calc)


def guessed(facts, letter):
    """وہ عدد جن پر دونوں طرف برابر ہو جائیں، پہلی اور دوسری قوت تک۔ یہ صرف اندازہ ہے، جانچ بعد میں ہوتی ہے۔"""
    for part in [part for fact in facts for part, _ in inside(fact) if isinstance(part, Same)]:
        gap = Arithmetic("−", part.left, part.right)        # ا س² + ب س + ج، پھر 0، 1 اور −1 پر اس کی قیمت سے ا، ب اور ج
        try:
            at_0, at_1, before_0 = (one_number(count(replace(gap, letter, Number(try_, None)))) for try_ in ("0", "1", "−1"))
            half = {PLAIN: Fraction(1, 2)}
            one, other = times(half, at_1), times(half, before_0)
            first = plus(plus(one, other), times(at_0, MINUS))
            second = plus(one, times(other, MINUS))
            if not first:
                yield number(times(times(at_0, MINUS), under_one(second)))
                continue
            middle = times(times(second, under_one(first)), {PLAIN: Fraction(-1, 2)})
            gap = root(plus(times(middle, middle), times(times(at_0, under_one(first)), MINUS)))
        except NoAnswer:
            continue
        yield number(plus(middle, gap))
        yield number(plus(middle, times(gap, MINUS)))


# ---------------------------------------------------------------- جواب


@dataclass(frozen=True)
class Value:
    """«2 + 3 ؟» کا جواب۔"""
    line: int
    written: str                        # جو پوچھا گیا
    exact: Fraction | None              # پورا عدد۔ جذر ہو، دو جواب ہوں یا کوئی نہ ہو تو None
    text: str                           # پورے عدد کی تحریر، جیسے 10/3، √2، یا «3 یا −3»
    approx: str | None                  # تقریبی عدد، جیسے 3.3333، یا None


@dataclass(frozen=True)
class Evaluated:
    """Kernel والے Judged میں values کا اضافہ۔"""
    verdicts: list
    names: list
    errors: list
    values: list = field(default_factory=list)


@dataclass(frozen=True)
class Risk:
    """سطر کا وہ حساب جو بگڑ سکتا ہے۔ why: thing صفر نہیں ہونا چاہیے (÷)، منفی نہیں ہونا چاہیے (√)، فرد نہیں ہونا چاہیے
    جس کا نہ ناپ لکھا ہو نہ جگہ (عدد)، یا اس میں عدد اور پتے غلط ملے ہوئے نہیں ہونے چاہییں (قسم)۔"""
    line: int
    whole: object                       # پورا حساب، دکھانے کے لیے
    thing: object
    why: str

    def broken(self, answer):
        """thing کی قیمت answer نکلے تو حساب بگڑ گیا"""
        if self.why == "÷":
            return answer == ZERO
        if self.why == "√":
            return calc(less(answer, ZERO)) is True
        return isinstance(answer, Individual)


def risks(line, node, bound=()):
    """«ہر» کے اندر والے حرفوں کی قیمت پہلے سے نہیں ہوتی، وہ شامل نہیں۔"""
    found = []
    if isinstance(node, (Same, Holds, Arithmetic, Negative, Root, Listed)) and has_names(node):
        return found                    # نوع اور اکائی والا حساب جج الگ دیکھتا ہے
    match node:
        case ForAll(variable, body):
            return risks(line, body, (*bound, variable))
        case Nand(left, right):
            return [risk for part in (left, right) if part for risk in risks(line, part, bound)]
        case Same(left, right):
            found = [risk for part in (left, right) for risk in risks(line, part, bound)] + [Risk(line, node, node, "قسم")]
        case Listed(parts):
            found = [risk for part in parts for risk in risks(line, part, bound)]
        case Arithmetic() | Negative() | Root():
            for part, _ in inside(node):
                if isinstance(part, Arithmetic) and part.sign == "÷":
                    found.append(Risk(line, part, part.right, "÷"))
                elif isinstance(part, Root):
                    found.append(Risk(line, part, part.value, "√"))
                elif isinstance(part, (Constant, Variable, Individual)):
                    found.append(Risk(line, node, part, "عدد"))
            found.append(Risk(line, node, node, "قسم"))
        case Holds(_, sides):
            found = [risk for side in sides for risk in risks(line, side, bound)]
            if counts(node):
                found += [Risk(line, node, side, "عدد") for side in sides if isinstance(side, NAMES)]
                found.append(Risk(line, node, node, "قسم"))
    return [risk for risk in found if not any(part in bound for part, _ in inside(risk.thing))]


# کس قسم کی چیز ہے: عدد (0)، دو یا تین عددوں والی جگہ (2 یا 3)، یا چیزوں کی فہرست جیسے کونے (LIST)۔ پتا نہ ہو تو None۔

LIST = "فہرست"


NAMES = Constant, Variable, Individual


class Mixed(Exception):
    """عدد اور جگہیں غلط ملی ہوئی ہیں، ساتھ وجہ۔"""


def size(term, lightest=lambda term: term):
    """حساب کے جواب کی قسم۔ lightest ہر نام کی معلوم قیمت دیتا ہے۔ غلط ملاوٹ پر Mixed۔"""
    match term:
        case Number() | Pi():
            return 0
        case Listed(parts):
            sizes = [size(part, lightest) for part in parts]
            return LIST if any(isinstance(part, Individual) or one for part, one in zip(parts, sizes)) else len(parts)
        case Constant() | Variable() | Individual():
            answer = lightest(term)
            return size(answer, lightest) if is_number(answer, calc) else None
        case Negative(inner):
            return of_sum(inner, size(inner, lightest))
        case Root(inner):
            if of_sum(inner, size(inner, lightest)):
                raise Mixed(f"{term_text(inner)} جگہ ہے، اور جذر صرف عدد کا ہوتا ہے")
            return 0
        case Arithmetic(sign, left, right):
            one, two = of_sum(left, size(left, lightest)), of_sum(right, size(right, lightest))
            if sign == "^" and one:
                raise Mixed(f"{term_text(left)} جگہ ہے، اور قوت صرف عدد کی ہوتی ہے")
            if sign == "÷" and two:
                raise Mixed(f"{term_text(right)} جگہ ہے، اور تقسیم صرف عدد سے ہوتی ہے")
            if sign == "×" and one and two:
                raise Mixed("دو جگہیں × سے ضرب نہیں ہوتیں، × میں ایک طرف عدد ہوتا ہے")
            if sign in "+−" and None not in (one, two) and one != two:
                raise Mixed(unlike(left, one, right, two) + "، یہ جمع یا تفریق نہیں ہوتے")
            return one or two if sign == "×" else one if one is not None or sign not in "+−" else two
    return None


def of_sum(term, one):
    if one == LIST:
        raise Mixed(f"{term_text(term)} کئی چیزوں کی فہرست ہے، اس کا حساب نہیں ہوتا")
    return one


def unlike(left, one, right, two):
    """«(3، 4) میں دو عدد ہیں اور (1، 2، 3) میں تین»"""
    if one and two:
        names = [f"{term_text(side)}{' کی جگہ' if isinstance(side, NAMES) else ''} میں" for side in (left, right)]
        return f"{names[0]} {COUNT.get(one, one)} عدد ہیں اور {names[1]} {COUNT.get(two, two)}"
    return f"{term_text(left)} {'جگہ' if one else 'عدد'} ہے اور {term_text(right)} {'جگہ' if two else 'عدد'}"


COUNT = {2: "دو", 3: "تین", 4: "چار", 5: "پانچ", 6: "چھ"}


def mixed(node, lightest):
    """بات میں عدد اور جگہیں غلط ملی ہوں تو وجہ، ورنہ None۔"""
    try:
        if isinstance(node, Same):
            one, two = size(node.left, lightest), size(node.right, lightest)
            if None not in (one, two) and one != two and LIST not in (one, two):
                raise Mixed(unlike(node.left, one, node.right, two) + "، یہ برابر نہیں ہو سکتے")
        elif isinstance(node, Holds):
            for side in node.sides:
                if of_sum(side, size(side, lightest)):
                    raise Mixed(f"{term_text(side)} جگہ ہے، اور چھوٹا بڑا صرف عدد ہوتے ہیں")
        else:
            of_sum(node, size(node, lightest))
    except Mixed as why:
        return str(why)
    return None


def no_worth(thing):
    """حساب یا سوال میں ایسا فرد آیا جس کا نہ ناپ لکھا گیا نہ جگہ"""
    return (f"{term_text(thing)} کا ناپ یا جگہ معلوم نہیں۔ پہلے لکھیں، جیسے {term_text(thing)} = 20 "
            f"یا {term_text(thing)} = (3، 4)")


# ---------------------------------------------------------------- نوع، افراد اور اکائیاں
#
# حساب میں آیا نوع، پیمانے یا اکائی کا لفظ Resolver والا Name ہوتا ہے، اور «2 بشرٌ» Quantity۔ ایسے حساب کا جواب پروگرام کی
# تعریفوں، تعارف اور اکائی والی سطروں پر ٹھہرا ہے، اس لیے یہ calc نہیں کرتا (اس کے لیے جواب None ہے)، جج خود
# کرتا ہے۔ اکائی اور گنتی والے جواب Kernel کا جانچنے والا حصہ دوبارہ نہیں پرکھتا۔


@dataclass(frozen=True)
class Measure:
    """ناپ یا خالی عدد۔ amount اوپر والی عدد کی شکل میں، بنیادی اکائیوں کے حساب سے۔ dims: (بنیادی اکائی، قوت)"""
    amount: dict
    dims: tuple = ()


@dataclass(frozen=True)
class Group:
    """گنے ہوئے افراد: نوع سے گنتی۔ الگ الگ گنتی محفوظ رہتی ہے۔"""
    counts: dict


@dataclass(frozen=True)
class Kinds:
    """نوع کا مفہوم: وہ بنیادی لفظ جن کی ضرب سے وہ بنی ہے۔ خالی ہو تو شيء۔"""
    parts: frozenset


class Undecided(Exception):
    """لکھی ہوئی باتوں سے طے نہیں ہوتا، ساتھ وجہ۔"""


EVERYTHING = Name("شيء", Job.KIND, 0, 0, builtin=True)


UNITS = Job.UNIT, Job.MEASURE


def has_names(node):
    """اس میں نوع یا اکائی کا حساب ہے۔"""
    return any(isinstance(part, (Name, Quantity)) for part, _ in inside(node))


def only_words(fact):
    """نوع یا اکائی کے حساب کی بات جس میں کوئی حرف یا فرد نہیں، جیسے «2 مترٌ = 200 سنمٌ»۔ جج اسے خود جانچ چکا ہے،
    اس سے منطق کو کوئی نئی خبر نہیں ملتی۔"""
    node = fact.left if isinstance(fact, Nand) and fact.right is None else fact
    return (isinstance(node, (Same, Holds)) and has_names(node)
            and not any(isinstance(part, (Constant, Variable, Individual)) for part, _ in inside(node)))


def bare_name(name):
    """لفظ بغیر اعراب کے"""
    return "".join(char for char in name.text if unicodedata.category(char) != "Mn")


def joined(one, two, sign=1):
    """دو ناپوں کی قوتیں ملا کر: ضرب میں جمع، تقسیم میں تفریق"""
    powers = dict(one)
    for unit, power_ in two:
        powers[unit] = powers.get(unit, 0) + sign * power_
    return tuple(sorted(((unit, power_) for unit, power_ in powers.items() if power_), key=lambda pair: pair[0].text))


def unit_text(dims):
    return " × ".join(f"{unit.text}{f' کی قوت {power_}' if power_ != 1 else ''}" for unit, power_ in dims) or "خالی عدد"


# ---------------------------------------------------------------- جو بات کسی بھی نامعلوم قیمت پر سچ نہ ہو سکے
#
# «ہر س: س + ا = 5» ا کی کسی ایک قیمت پر بھی ہر س کے لیے سچ نہیں۔ یہ عددوں کو ایک ایک کر کے رکھنے سے نہیں دکھتا، اس
# لیے حساب کو کثیر رقمی بنا کر دیکھا جاتا ہے: {رکن: عدد}، رکن ((حرف، قوت)، ...)۔ «ہر» والا حرف عدد ہے، کانسٹنٹ نامعلوم
# عدد ہے۔ جو شکل سمجھ نہ آئے اس پر کچھ نہیں کہا جاتا۔ ان کثیر رقمیوں سے 1 اور 0 کا حساب (ZeroOne) کام لیتا ہے۔

HIGHEST = 8                             # اس سے بڑی قوت نہیں کھولی جاتی


def combined(one, two, sign=1):
    found = dict(one)
    for term, many in two.items():
        found[term] = found.get(term, 0) + sign * many
    return {term: many for term, many in found.items() if many}


def multiplied(one, two):
    found = {}
    for (left, a), (right, b) in product(one.items(), two.items()):
        powers = dict(left)
        for letter, power_ in right:
            powers[letter] = powers.get(letter, 0) + power_
        term = tuple(sorted(powers.items()))
        found[term] = found.get(term, 0) + a * b
    if len(found) > 200 or any(sum(power_ for _, power_ in term) > HIGHEST for term in found):
        raise NoAnswer
    return {term: many for term, many in found.items() if many}


def fixed_number(poly):
    """کثیر رقمی خالی عدد ہو تو وہ عدد، ورنہ None۔"""
    return poly.get((), Fraction(0)) if not poly or list(poly) == [()] else None


def polynomial(term):
    match term:
        case Number(digits):
            value_ = Fraction(digits.replace("−", "-"))
            return {(): value_} if value_ else {}
        case Constant():
            return {((("c", term.letter), 1),): Fraction(1)}
        case Bound(index):
            return {((("v", index), 1),): Fraction(1)}
        case Negative(inner):
            return combined({}, polynomial(inner), -1)
        case Arithmetic("^", base, Number(digits)) if digits.isdigit() and int(digits) <= HIGHEST:
            found, one = {(): Fraction(1)}, polynomial(base)
            for _ in range(int(digits)):
                found = multiplied(found, one)
            return found
        case Arithmetic("+" | "−" as sign, left, right):
            return combined(polynomial(left), polynomial(right), 1 if sign == "+" else -1)
        case Arithmetic("×", left, right):
            return multiplied(polynomial(left), polynomial(right))
        case Arithmetic("÷", left, right) if fixed_number(under := polynomial(right)):
            return multiplied(polynomial(left), {(): 1 / fixed_number(under)})
    raise NoAnswer


def put_value(poly, letter, value_):
    """حرف کی جگہ کثیر رقمی value_"""
    found = {}
    for term, many in poly.items():
        part = {tuple(item for item in term if item[0] != letter): many}
        for _ in range(dict(term).get(letter, 0)):
            part = multiplied(part, value_)
        found = combined(found, part)
    return found


# ---------------------------------------------------------------- موازنے ایک ساتھ سچ ہو سکتے ہیں یا نہیں

ROWS = 400                              # ایک ساتھ اس سے زیادہ موازنے نہیں ملائے جاتے


class TooMany(Exception):
    """راستوں یا موازنوں کی حد پوری ہو گئی: پتا نہیں۔"""


def side_of(whole, many, gap):
    """whole + many × √gap کا نشان، بغیر جذر نکالے: 1، 0 یا −1"""
    one, two = ((value_ > 0) - (value_ < 0) for value_ in (whole, many * gap))
    if one * two >= 0:
        return one or two
    left = whole * whole - many * many * gap
    return one * ((left > 0) - (left < 0))


def one_letter_holds(sums, letter):
    """یہ موازنے، جن میں صرف ایک حرف اور اس کا مربع ہے، کسی عدد پر ایک ساتھ سچ ہوتے ہیں؟ جواب دونوں طرف پکا ہے: بات صرف وہاں بدلتی
    ہے جہاں کوئی کثیر رقمی صفر ہو، اس لیے وہ عدد، ہر ایک سے ذرا آگے، اور سب سے پیچھے کی جگہ دیکھنا کافی ہے۔"""
    sums = [(sign, *(poly.get(term, Fraction(0)) for term in (((letter, 2),), ((letter, 1),), ()))) for sign, poly in sums]
    right = {"<": (-1,), "≤": (-1, 0), "=": (0,), "≠": (1, -1)}
    if all((side_of(a, 0, 0) or -side_of(b, 0, 0) or side_of(c, 0, 0)) in right[sign] for sign, a, b, c in sums):
        return True
    zeros = set()
    for _, a, b, c in sums:
        gap = b * b - 4 * a * c
        if a and gap >= 0:
            zeros |= {(-b / (2 * a), many / (2 * a), gap) for many in (1, -1)}
        elif b and not a:
            zeros.add((-c / b, Fraction(0), Fraction(0)))
    for whole, many, gap in zeros:
        here, after = True, True
        for sign, a, b, c in sums:
            value_ = side_of(a * (whole * whole + many * many * gap) + b * whole + c, (2 * a * whole + b) * many, gap)
            here = here and value_ in right[sign]
            after = after and (value_ or side_of(2 * a * whole + b, 2 * a * many, gap) or side_of(a, 0, 0)) in right[sign]
            if not here and not after:
                break
        else:
            return True
    return False


def can_hold(sums):
    """یہ موازنے کانسٹنٹ کی کسی قیمت پر ایک ساتھ سچ ہو سکتے ہیں؟ حرفوں کی ہر ضرب اور قوت الگ حرف گنی جاتی ہے، بس جفت قوت منفی نہیں
    ہوتی۔ پھر جس حرف کے ساتھ اس کا مربع بھی ہو، باقی سب نکال کر ان دو کا رشتہ پورا دیکھا جاتا ہے، جیسے ا² < ا − 4 کسی ا پر سچ نہیں۔
    False پکا ہے، True کا مطلب «پتا نہیں» بھی ہے۔"""
    if not left_with(sums):
        return False
    terms = {term for _, poly in sums for term in poly}
    for letter in sorted(term[0][0] for term in terms if len(term) == 1 and term[0][1] == 2):
        try:
            if ((letter, 1),) in terms and not left_with(sums, letter):
                return False
        except TooMany:
            pass
    return True


def left_with(sums, letter=None):
    """can_hold() کا کام: ایک ایک حرف نکالا جاتا ہے۔ letter ہو تو وہ اور اس کا مربع آخر تک رہتے ہیں۔"""
    kept = {((letter, 1),), ((letter, 2),)} if letter else set()
    equal = [poly for sign, poly in sums if sign == "="]
    apart = [poly for sign, poly in sums if sign == "≠"]
    rows = [(poly, sign == "<") for sign, poly in sums if sign in "<≤"]         # poly < 0، یا poly ≤ 0
    last = []                                                                   # صرف letter والی مساواتیں
    for term in {term for _, poly in sums for term in poly if term}:
        if all(power_ % 2 == 0 for _, power_ in term):
            rows.append(({term: Fraction(-1)}, False))

    def without(poly, term, worth):
        rest = {other: many for other, many in poly.items() if other != term}
        return combined(rest, {other: many * poly[term] for other, many in worth.items()}) if term in poly else poly

    while equal:
        poly = equal.pop()
        term = next((term for term in poly if term and term not in kept), None)
        if term is None:
            if fixed_number(poly):
                return False
            last.append(("=", poly))
            continue
        worth = {other: -many / poly[term] for other, many in poly.items() if other != term}
        equal, apart = ([without(one, term, worth) for one in polys] for polys in (equal, apart))
        rows = [(without(one, term, worth), strict) for one, strict in rows]
    if not all(apart):
        return False
    while True:
        for poly, strict in rows:
            number_ = fixed_number(poly)
            if number_ is not None and (number_ > 0 or strict and number_ == 0):
                return False
        rows = [row for row in rows if fixed_number(row[0]) is None]
        above, below = {}, {}
        for poly, _ in rows:
            for term, many in poly.items():
                if term and term not in kept:
                    side = above if many > 0 else below
                    side[term] = side.get(term, 0) + 1
        if not above and not below:
            break
        term = min({**above, **below}, key=lambda one: above.get(one, 0) * below.get(one, 0))
        rest = [row for row in rows if term not in row[0]]
        for (one, first), (two, second) in product([row for row in rows if row[0].get(term, 0) > 0],
                                                   [row for row in rows if row[0].get(term, 0) < 0]):
            both = combined({other: many / one[term] for other, many in one.items()},
                            {other: many / two[term] for other, many in two.items()}, -1)
            rest.append((both, first or second))
        if len(rest) > ROWS:
            raise TooMany
        rows = rest
    if not letter:
        return True
    last += [("≠", poly) for poly in apart if set(poly) <= {(), *kept}] + [("<" if strict else "≤", poly) for poly, strict in rows]
    if len(last) > ROWS // 10:
        raise TooMany
    return one_letter_holds(last, letter)


def can_hold_multiplied(sums):
    """can_hold() جیسا سوال، جب کانسٹنٹ آپس میں ضرب ہوں یا مربع ہو۔ برابری والے حرف کی قیمت رکھ دی جاتی ہے، اور «چھوٹا» والی
    ہر دو سیدھی باتیں ضرب کی جاتی ہیں: دو منفی عددوں کا حاصل مثبت ہے، جیسے ا > 0 اور ب < 0 سے ا × ب < 0۔
    حد پوری ہو جائے تو TooMany۔"""
    def curved(poly):
        return any(sum(power_ for _, power_ in term) > 1 for term in poly)

    if not any(curved(poly) for _, poly in sums):
        return True
    for _ in range(6):
        for sign, poly in sums:
            letter = sign == "=" and next((term[0][0] for term in poly if len(term) == 1 and term[0][1] == 1 and
                                           all(term == other or term[0][0] not in dict(other) for other in poly)), None)
            if letter:
                break
        else:
            break
        many = poly[((letter, 1),)]
        worth = {term: -other / many for term, other in poly.items() if term != ((letter, 1),)}
        sums = [(sign, put_value(one, letter, worth)) for sign, one in sums if one is not poly]
    plain = [(sign, poly) for sign, poly in sums if sign in "<≤" and poly and not curved(poly)]
    known = {term for _, poly in sums for term in poly if curved({term: 1})}
    more = [("<" if first == second == "<" else "≤", combined({}, multiplied(one, two), -1))
            for place, (first, one) in enumerate(plain[:12]) for second, two in plain[:place + 1]]
    if not can_hold([*sums, *((sign, poly) for sign, poly in more if all(not curved({term: 1}) or term in known for term in poly))]):
        return False
    if len(plain) > 12:
        raise TooMany
    return True


# ---------------------------------------------------------------- 1 اور 0 کا حساب، عددوں کے ٹکڑوں پر
#
# عدد گنے نہیں جا سکتے، مگر سطروں میں لکھے عدد انہیں چند ٹکڑوں میں بانٹ دیتے ہیں: 3 سے چھوٹے، 3 خود، اور 3 سے بڑے۔ ایک ٹکڑے
# کے سب عددوں پر ہر سطر کا حال ایک ہی رہتا ہے، اس لیے ہر ٹکڑے کا ایک عدد کافی ہے۔ یہ ایک فہرست سب سطروں کے لیے مشترک ہے۔

IS_NUMBER = "#عدد"                      # «یہ چیز عدد ہے»، کیونکہ فرد عدد نہ بھی ہو سکتا ہے


FLIP = {"<": "≥", "≤": ">", "≥": "<", ">": "≤"}


MEET = {"<": {"<", "≤"}, "≤": {"≤"}, "≥": {"≥"}, ">": {">", "≥"}}      # یہ معلوم ہو تو یہ بھی پورے ہیں


@dataclass(frozen=True)
class RootPlace:
    """ایسا مقام جو سادہ عدد نہیں: whole + many × √gap"""
    whole: Fraction
    many: Fraction
    gap: Fraction


def frozen(poly):
    return tuple(sorted(poly.items(), key=repr))


def letters_of(poly):
    return {letter for term in poly for letter, _ in term}


def degree(term):
    return sum(power for _, power in term)


# ---------------------------------------------------------------- جج، حساب کے ساتھ

class Sums:
    """Kernel کا حساب کرنے والا، جو اس پروگرام کی اکائیاں بھی جانتا ہے۔"""

    def __init__(self, court):
        self.court = court
        self.found = {}                 # ناپ اکائیوں سے ہی نکلتا ہے، اس لیے ایک بار گنا ہوا کافی ہے

    def __call__(self, asked):
        return calc(asked)

    def measure(self, term):
        if term not in self.found:
            self.found[term] = self.work_out(term)
        return self.found[term]

    def work_out(self, term):
        """(بنیادی اکائیوں میں عدد، ناپ کی قسم)۔ خالی عدد کی قسم خالی ہے۔ نام، حرف، فرد یا گنتی والی بات ہو تو None:
        ان کی قیمت Kernel برابری سے خود رکھتا ہے۔"""
        if is_number(term, calc):
            return None if isinstance(term, Listed) else (term, ())
        parts = [part for part, _ in inside(term)]
        if (any(isinstance(part, (Constant, Variable, Individual, Witness, Holds, Listed)) for part in parts)
                or not any(isinstance(part, Quantity) and part.kind.job in UNITS
                           or isinstance(part, Name) and part.job in UNITS for part in parts)
                or not isinstance(term, (Quantity, Name, Arithmetic, Negative, Root))):
            return None
        try:
            found = self.court.value_of(term)
        except (Mixed, NoAnswer, Undecided):
            return None
        if not isinstance(found, Measure) or (amount := number(found.amount)) is None:
            return None
        return amount, found.dims


# ---------------------------------------------------------------- 1 اور 0 کا فیصلہ
#
# شيء = 1، لا شيء = 0۔ ہر سطر چھوٹے ٹکڑوں میں کھلتی ہے: «ہر ا ب ہے» یعنی ہر چیز پر ا × (1 − ب) = 0۔ پھر ہر چیز پر ہر نوع کو
# 1 یا 0 رکھ کر دیکھا جاتا ہے کہ سب سطریں ایک ساتھ پوری ہو سکتی ہیں یا نہیں۔ ہر ٹکڑا اپنی سطروں کے نمبر ساتھ رکھتا ہے۔


class Outside(Exception):
    """یہ بات 1 اور 0 کے حساب کی پہنچ سے باہر ہے۔"""


class ZeroOne:
    """سب سطروں کا ایک ساتھ 1 اور 0 کا حساب۔ برابر، چھوٹے، بڑے اور ناپ والی سطریں بھی اسی میں آتی ہیں:
    چیز یہاں حرفوں والے حساب (poly) کی شکل میں ہے۔"""

    STEPS = 4000                        # اس سے زیادہ قدم ہوں تو «معلوم نہیں»

    def __init__(self, units=None, seen=None, multiply=True):
        self.sure, self.spare = True, numbering()   # sure: ہر سطر حساب کی پہنچ میں تھی
        self.units, self.multiply = units or {}, multiply       # multiply: حرف ضرب حرف بھی دیکھنا ہے
        self.lengths, self.seen = set(), {} if seen is None else seen   # seen: جو موازنے پہلے دیکھے جا چکے، پورے پروگرام کے لیے

    def outside(self):
        self.sure = False
        return True

    # سطر سے ٹکڑے

    # سطر سے ٹکڑے

    def poly(self, term, letters):
        match term:
            case Individual(name):
                return {((("i", name), 1),): Fraction(1)}
            case Bound(index):
                return {((letters[-1 - index], 1),): Fraction(1)}
            case Negative(inner):
                return combined({}, self.poly(inner, letters), -1)
            case Arithmetic("+" | "−" as sign, left, right):
                return combined(self.poly(left, letters), self.poly(right, letters), 1 if sign == "+" else -1)
            case Arithmetic("×", left, right):
                return multiplied(self.poly(left, letters), self.poly(right, letters))
            case Arithmetic("÷", left, right) if under := fixed_number(self.poly(right, letters)):
                return multiplied(self.poly(left, letters), {(): 1 / under})
            case Arithmetic("^", left, Number(digits)) if digits.isdigit() and int(digits) <= HIGHEST:
                found, base = {(): Fraction(1)}, self.poly(left, letters)
                for _ in range(int(digits)):
                    found = multiplied(found, base)
                return found
            case Quantity():                            # 5 سنم = 5 × (ایک مثبت نامعلوم)، 2 متر = 200 × وہی
                many, unit = exact(term.count), getattr(term.kind, "name", term.kind)
                factor, base = self.units.get(unit, (ONE, unit))
                if many is None or set(factor) != {PLAIN}:
                    raise NoAnswer
                self.lengths.add(length := ("c", str(base)))
                return {((length, 1),): many * factor[PLAIN]} if many else {}
            case Arithmetic():
                raise NoAnswer
        return polynomial(term)

    def side(self, term, letters):
        try:
            return frozen(self.poly(term, letters))
        except (NoAnswer, IndexError):
            raise Outside from None

    def number(self, letter, true=True):
        return "kind", IS_NUMBER, (frozen({((letter, 1),): Fraction(1)}),), true

    def compare(self, fact, true, letters, counted):
        same = isinstance(fact, Same)
        one, two = (dict(self.side(term, letters)) for term in ((fact.left, fact.right) if same else fact.sides))
        bare = [len(poly) == 1 and set(poly.values()) == {1} and degree(next(iter(poly))) == 1 for poly in (one, two)]
        for poly, alone in ((one, bare[0]), (two, bare[1])):
            if not alone:
                counted |= {letter for letter in letters_of(poly) if letter[0] in "vw"}
        gap = combined(one, two, -1)
        body = ("sum", ("=" if true else "≠") if same else "<", gap) if same or true else ("sum", "≤", combined({}, gap, -1))
        if same and all(bare):
            return body
        marks = [self.number(letter, true) for letter in letters_of(one) | letters_of(two) if letter[0] in "ivw"]
        return ("and" if true else "or", [*marks, body]) if marks else body

    def mark(self, letter, body, counted):
        return ("and", [self.number(letter), body]) if letter in counted else body

    def product_form(self, fact, true, letters, every, counted):
        """سطر کا ٹکڑوں والا روپ: ("and" یا "or"، ٹکڑے)، ("kind"، نوع، چیز، 1 یا 0)، یا True (کوئی شرط نہیں)۔"""
        if isinstance(fact, Nand):
            parts = [self.product_form(part, not true, letters, every, counted) for part in (fact.left, fact.right) if part is not None]
            return "or" if true else "and", parts
        if isinstance(fact, ForAll):
            if true:
                every.append(letter := ("v", len(every)))
                return self.product_form(fact.body, true, (*letters, letter), every, counted)
            if any(one[0] == "v" for one in letters):
                return self.outside()                   # «ہر» کے اندر «بعض»
            letter, mine = ("w", next(self.spare)), set()
            body = self.product_form(fact.body, true, (*letters, letter), every, mine)
            counted |= mine                             # اندر والے «ہر» میں باہر والا حرف بھی گنا گیا ہو تو وہ بھی عدد ہے
            return self.mark(letter, body, mine)
        try:
            if isinstance(fact, Same) or fact.name is LESS:
                return self.compare(fact, true, letters, counted)
            if fact.name.builtin:
                return "and" if true else "or", []
            return "kind", fact.name.text, tuple(self.side(one, letters) for one in fact.sides), true
        except Outside:
            return self.outside()

    def spread(self, lines):
        """[(سطروں کے نمبر، ٹکڑا)]، جن میں کوئی «ہر» باقی نہیں۔"""
        laws, ground = [], []
        for line, facts in lines.items():
            for fact in facts:
                every, counted = [], set()
                part = self.put(self.product_form(fact, True, (), every, counted), None, None)
                if part is not True:
                    (laws if every else ground).append((frozenset([line]), part, every, counted))
        laws, ground = self.known_values(laws, ground)
        places = self.places(laws, ground) if laws else []
        found = [(line, part) for line, part, *_ in ground]
        for line, part, every, counted in laws:
            parts = [part]
            for letter in every:
                parts = [new for one in parts for place in places if (new := self.on_place(one, letter, place, letter in counted)) is not True]
                if len(parts) > 3000:
                    raise Tired
            found += [(line, one) for one in parts]
        return found

    def pieces(self, lines):
        """ساتھ یہ بھی کہ √7 × √7 = 7 اور √7 > 0"""
        self.roots = {}
        found = self.spread(lines)
        for root, gap in self.roots.items():
            found += [(frozenset(), ("sum", "=", {((root, 2),): Fraction(1), (): -gap})), (frozenset(), ("sum", "<", {((root, 1),): Fraction(-1)}))]
        return found

    # حرف کی جگہ مقام

    def at(self, side, letter, place):
        if side and isinstance(side, RootPlace) or letter not in letters_of(poly := dict(side)):
            return side
        if isinstance(place, RootPlace):
            return place if poly == {((letter, 1),): 1} else (*side, (place, 1))
        return frozen(put_value(poly, letter, place))

    def put_sum(self, part, letter, place):
        _, sign, poly = part
        if letter not in letters_of(poly):
            return self.settled(part)
        if not isinstance(place, RootPlace):
            return self.settled(("sum", sign, put_value(poly, letter, place)))
        if letters_of(poly) != {letter}:                # ساتھ کوئی اور نامعلوم ہو تو جذر خود ایک حرف بن جاتا ہے، جیسے √7
            root = "c", f"√{place.gap}"
            self.roots[root] = place.gap
            value_ = {(): place.whole, ((root, 1),): place.many} if place.whole else {((root, 1),): place.many}
            return self.settled(("sum", sign, put_value(poly, letter, value_)))
        if max(map(degree, poly)) > 2:
            return self.outside()
        a, b, c = (poly.get(term, Fraction(0)) for term in (((letter, 2),), ((letter, 1),), ()))
        return self.holds(sign, side_of(a * (place.whole ** 2 + place.many ** 2 * place.gap) + b * place.whole + c,
                                        (2 * a * place.whole + b) * place.many, place.gap))

    @staticmethod
    def holds(sign, value_):
        return {"<": value_ < 0, "≤": value_ <= 0, "=": value_ == 0, "≠": value_ != 0}[sign]

    def settled(self, part):
        if part[0] == "sum":
            value_ = fixed_number(part[2])
            return part if value_ is None else self.holds(part[1], value_)
        if part[1] == IS_NUMBER:
            side, = part[2]
            alone = not isinstance(side, RootPlace) and len(side) == 1 and side[0][1] == 1 and degree(side[0][0]) == 1
            return part if alone and side[0][0][0][0][0] != "c" else part[3]
        return part

    def put(self, part, letter, place):
        """حرف کی جگہ چیز رکھ کر، پوری ہو چکی یا ٹوٹ چکی باتیں نکال کر۔"""
        if part is True or part is False:
            return part
        if part[0] in ("and", "or"):
            stop, rest = part[0] == "or", []
            for one in part[1]:
                one = self.put(one, letter, place)
                if one is stop:
                    return stop
                if one is not (not stop):
                    rest.append(one)
            return (not stop) if not rest else rest[0] if len(rest) == 1 else (part[0], rest)
        if part[0] == "kind":
            return self.settled(("kind", part[1], tuple(self.at(side, letter, place) for side in part[2]), part[3]))
        return self.put_sum(part, letter, place)

    def leaves(self, part):
        if part is True or part is False:
            return
        if part[0] in ("and", "or"):
            for one in part[1]:
                yield from self.leaves(one)
        else:
            yield part

    # مقام

    def cuts(self, laws):
        """جن عددوں پر کسی سطر کا حال بدلتا ہے: سادہ عدد، جذر والے، اور وہ جو کسی نامعلوم کے ساتھ چلتے ہیں، جیسے س < ا میں ا۔"""
        plain, roots, hanging, curved = set(), [], [], False
        for _, part, every, _ in laws:
            for _, _, poly in (leaf for leaf in self.leaves(part) if leaf[0] == "sum"):
                for letter in every:
                    others = letters_of(poly) - {letter}
                    one, two = ((letter, 1),), ((letter, 2),)
                    if letter not in letters_of(poly) or any(other[0] == "v" for other in others):
                        continue
                    if {term for term in poly if letter in dict(term)} == {one}:
                        cut = {term: -many / poly[one] for term, many in poly.items() if term != one}
                        if others:
                            hanging += [cut] if cut not in hanging else []
                        else:
                            plain.add(cut.get((), Fraction(0)))
                    elif set(poly) <= {(), one, two}:
                        a, b, c = (poly.get(term, Fraction(0)) for term in (two, one, ()))
                        gap = b * b - 4 * a * c
                        if gap >= 0:
                            root = Fraction(isqrt(gap.numerator * gap.denominator), gap.denominator)
                            if root * root == gap:
                                plain |= {(-b + root) / (2 * a), (-b - root) / (2 * a)}
                            else:
                                roots += [RootPlace(-b / (2 * a), many / (2 * a), gap) for many in (1, -1)]
                    elif others:
                        curved = True
                    else:
                        self.outside()                  # س³ جیسی قوت
        return plain, list(dict.fromkeys(roots)), hanging, curved

    def things(self, parts):
        found = {}
        for leaf in (leaf for part in parts for leaf in self.leaves(part)):
            polys = [leaf[2]] if leaf[0] == "sum" else [dict(side) for side in leaf[2]]
            found.update(dict.fromkeys(letter for poly in polys for letter in letters_of(poly) if letter[0] != "v"))
            if leaf[0] == "kind":
                found.update(dict.fromkeys(("n", poly.get((), Fraction(0))) for poly in polys if set(poly) <= {()}))
        return found

    def named_side(self, thing):
        return {((thing, 1),): Fraction(1)} if thing[0] != "n" else {(): thing[1]} if thing[1] else {}

    def places(self, laws, ground):
        self.named = self.things(one[1] for one in laws + ground)
        counting = any(one[3] for one in laws) or any(leaf[0] == "sum" for one in laws + ground for leaf in self.leaves(one[1]))
        names = [self.named_side(thing) for thing in self.named]
        for side in (side for one in laws + ground for leaf in self.leaves(one[1]) if leaf[0] == "kind" for side in leaf[2]):
            poly = dict(side)                           # 'زيد' کی جگہ 9 سنم آ چکا ہو تو 9 سنم بھی دیکھا جاتا ہے
            if poly not in names and set(poly) != {()} and all(letter[0] != "v" for letter in letters_of(poly)):
                names.append(poly)
        if not counting and not any(thing[0] in "nc" for thing in self.named):
            return names or [self.named_side(("w", -1))]
        plain, roots, hanging, curved = self.cuts(laws)
        near = sorted({*plain, *(Fraction(round((float(one.whole) + float(one.many) * float(one.gap) ** .5) * 10 ** 9), 10 ** 9) for one in roots)})
        between = list(zip(near, near[1:]))
        found = [near[0] - 1, near[-1] + 1] if near else [Fraction(0)]
        found += [*plain, *((a + b) / 2 for a, b in between)]
        if curved or hanging or any(len(every) > 1 for _, _, every, _ in laws):
            found += map(Fraction, (0, 1, -1, 2))
        if curved and near:
            found += [near[0] - 2, near[-1] + 2, *(a + (b - a) / 3 for a, b in between)]
        polys = [{(): one} if one else {} for one in found]
        polys += [combined(one, {(): Fraction(far)}) if far else one for one in hanging[:6] for far in (0, 1, -1)]
        ends = hanging[:6] + [{(): one} if one else {} for one in sorted(plain)[:4]]
        polys += [multiplied(combined(one, two), {(): Fraction(1, 2)}) for at, one in enumerate(ends) for two in ends[:at] if two in hanging]
        return [*map(dict, dict.fromkeys(frozen(poly) for poly in names + polys)), *roots]

    def on_place(self, part, letter, place, counted):
        part = self.put(part, letter, place)
        if part is True or not counted or isinstance(place, RootPlace):
            return part
        marks = [self.number(one, False) for one in letters_of(place) if one[0] in "iw"]
        return ("or", [*marks, part]) if marks else part

    def known_values(self, laws, ground):
        """'زيد' = 5 یا ا = ب + 1: ہر سطر میں نام کی جگہ اس کی قیمت، اور اس سطر کا نمبر بھی ساتھ۔"""
        ground += [(frozenset(), ("sum", "<", {((length, 1),): Fraction(-1)}), [], set()) for length in self.lengths]
        for _ in range(500):
            new = []
            for line, part, *more in ground:
                waiting = [part]
                while waiting:
                    one = waiting.pop()
                    if one is not True and one is not False and one[0] == "and":
                        waiting += one[1]
                    elif one is not True:
                        new.append((line, one, *more))
            ground, chosen = new, None
            for at, (line, one, *_) in enumerate(ground):
                if one is not False and one[:2] == ("sum", "="):
                    poly = one[2]
                    letter = next((term[0][0] for term in poly if degree(term) == 1 and
                                   all(term == other or term[0][0] not in dict(other) for other in poly)), None)
                    if letter:
                        chosen = at, line, letter, {term: -many / poly[((letter, 1),)] for term, many in poly.items() if term != ((letter, 1),)}
                        break
            if not chosen:
                return laws, ground
            at, why, letter, place = chosen

            def moved(ones):
                for line, part, *more in ones:
                    new = self.put(part, letter, place)
                    if new is not True:
                        yield line | why if new != part else line, new, *more
            laws, ground = list(moved(laws)), list(moved(ground[:at] + ground[at + 1:]))
        raise Tired

    def flat(self, part):
        """ٹکڑے سے شرطیں۔ ہر شرط چند باتیں ہیں جن میں سے کم از کم ایک پوری ہونی چاہیے، یعنی «نہ ہونے» والوں کی ضرب 0 ہے۔"""
        if part is True:
            return []
        if part is False:
            return [()]
        if part[0] == "and":
            return [one for side in part[1] for one in self.flat(side)]
        if part[0] == "or":
            sides, total = [self.flat(one) for one in part[1]], 1
            for one in sides:
                total *= len(one)
            if total > 400:
                raise Tired
            return [tuple(dict.fromkeys(one for part_ in chosen for one in part_)) for chosen in product(*sides)]
        return [(self.literal(part),)]

    # شرطیں

    def literal(self, part):
        """("s"، پہچان، علامت): موازنہ اور اس کا الٹ ایک ہی پہچان رکھتے ہیں۔"""
        if part[0] == "kind":
            return "k", (part[1], part[2]), part[3]
        _, sign, poly = part
        many = poly[max(poly, key=lambda term: (term != (), repr(term)))]
        size = many if sign in "=≠" else abs(many)
        return "s", (sign in "=≠", frozen({term: one / size for term, one in poly.items()})), sign

    def touched(self, literal):
        return [literal[1]] if literal[0] == "k" else [("x", letter) for letter in letters_of(dict(literal[1][1]))]

    def same_things(self, clauses):
        """ایک چیز کے دو نام ہوں تو دونوں کی نوع ایک ہی ہے۔"""
        valued = {letter for _, clause in clauses for one in clause if one[0] == "s" for letter in letters_of(dict(one[1][1]))}
        named = {frozen(self.named_side(thing)) for thing in getattr(self, "named", ())}
        sides, more = {}, []
        for _, clause in clauses:
            for one in clause:
                if one[0] == "k" and len(one[1][1]) == 1 and one[1][1][0] in named:
                    sides.setdefault(one[1][0], {})[one[1][1]] = 1
        for kind, found in sides.items():
            found = list(found)
            for at, one in enumerate(found):
                for two in found[:at]:
                    gap = combined(dict(one[0]), dict(two[0]), -1)
                    if letters_of(gap) and letters_of(gap) <= valued:
                        apart = self.literal(("sum", "≠", gap))
                        more += [(frozenset(), (apart, ("k", (kind, one), true), ("k", (kind, two), not true))) for true in (True, False)]
                    if len(more) > 2000:
                        raise Tired
        return more

    def is_zero(self, lines):
        """سطریں ایک ساتھ پوری نہ ہو سکیں (حاصل ہمیشہ 0) تو ان کے نمبر، ورنہ None۔"""
        try:
            clauses = [(line, clause) for line, part in self.pieces(lines) for clause in self.flat(part)]
            clauses += self.same_things(clauses)
        except (Tired, Outside, RecursionError):
            self.outside()
            return None
        parent, owner = list(range(len(clauses))), {}   # جن شرطوں میں کوئی چیز مشترک نہیں وہ الگ الگ دیکھی جاتی ہیں

        def root(one):
            while parent[one] != one:
                parent[one] = one = parent[parent[one]]
            return one
        for at, (_, clause) in enumerate(clauses):
            for literal in clause:
                for key in self.touched(literal):
                    parent[root(at)] = root(owner.setdefault(key, at))
        groups, done = {}, {}
        for at, one in enumerate(clauses):
            groups.setdefault(root(at), []).append(one)
        for group in groups.values():
            key = frozenset(clause for _, clause in group)
            if key not in done:
                self.left = self.STEPS
                try:
                    done[key] = self.fits([clause for _, clause in group], {}, [])
                except Tired:
                    done[key] = self.outside()
            if not done[key]:
                return sorted(frozenset().union(*(line for line, _ in group)))
        return None

    def known(self, literal, facts):
        if literal[0] == "k":
            found = facts.get(literal[1])
            return None if found is None else found == literal[2]
        found, sign = facts.get(literal[1]), literal[2]
        if found is None:
            return None
        if sign in "=≠":
            return found == {sign}
        return True if any(sign in MEET[one] for one in found) else False if any(FLIP[sign] in MEET[one] for one in found) else None

    def learn(self, literal, facts, sums):
        if literal[0] == "k":
            facts[literal[1]] = literal[2]
            return
        sign, poly = literal[2], dict(literal[1][1])
        facts[literal[1]] = facts.get(literal[1], set()) | {sign}
        sums.append((sign, poly) if sign in "=≠<≤" else ({"≥": "≤", ">": "<"}[sign], combined({}, poly, -1)))

    def denied(self, literal):
        if literal[0] == "k":
            return "k", literal[1], not literal[2]
        return "s", literal[1], {"=": "≠", "≠": "=", **FLIP}[literal[2]]

    def tightest(self, sums):
        """ا < 3 اور ا < 7 میں سے صرف ا < 3 رکھا جاتا ہے۔"""
        best, rest = {}, {}
        for sign, poly in sums:
            if sign not in "<≤":
                rest[sign, frozen(poly)] = sign, poly
                continue
            size = abs(poly[max((term for term in poly if term), key=repr)])
            shape = frozen({term: many / size for term, many in poly.items() if term})
            bound = poly.get((), Fraction(0)) / size, sign == "<"
            if shape not in best or bound > best[shape][0]:
                best[shape] = bound, (sign, poly)
        return [*rest.values(), *(one for _, one in best.values())]

    def apart_holds(self, sums, key):
        """«ا ≤ ب، ب ≤ ا، ا ≠ ب»: برابر نہ ہونے والی بات دونوں طرف سے دیکھی جاتی ہے، چھوٹا یا بڑا۔ ایک طرف کھلی ہو تو ٹھیک۔"""
        if ("≠", key) not in self.seen:
            rest = [(sign, poly) for sign, poly in sums if sign != "≠"]
            self.seen["≠", key] = not any(sign == "≤" for sign, _ in rest) or all(
                any(can_hold([*rest, ("<", side)]) for side in (poly, combined({}, poly, -1))) for sign, poly in sums if sign == "≠")
        return self.seen["≠", key]

    def multiplied_holds(self, sums, letters):
        """can_hold_multiplied()، اور بھیڑ زیادہ ہو تو دو دو حرفوں والے موازنے الگ الگ۔"""
        key = "×", frozenset((sign, frozen(poly)) for sign, poly in sums)
        if key not in self.seen:
            try:
                self.seen[key] = can_hold_multiplied(sums)
            except (TooMany, NoAnswer):
                self.seen[key] = len(letters) < 3 or all(
                    self.multiplied_holds([one for one in sums if letters_of(one[1]) <= {*two}], two) for two in combinations(letters, 2))
        return self.seen[key]

    def all_hold(self, sums, last=False):
        """موازنے ایک ساتھ سچ ہو سکتے ہیں؟ جن میں کوئی نامعلوم مشترک نہیں وہ الگ الگ۔ حرف ضرب حرف صرف آخر میں، کیونکہ وہ مہنگا ہے۔"""
        groups = []
        for one in self.tightest(sums):
            mine, letters, rest = [one], letters_of(one[1]), []
            for more, theirs in groups:
                if theirs & letters:
                    mine, letters = mine + more, letters | theirs
                else:
                    rest.append((more, theirs))
            groups = [*rest, (mine, letters)]
        for mine, letters in groups:
            key = frozenset((sign, frozen(poly)) for sign, poly in mine)
            curved = any(degree(term) > 1 for _, poly in mine for term in poly)
            simple_ = len(letters) == 1 and all(degree(term) <= 2 for _, poly in mine for term in poly)
            try:
                if key not in self.seen:
                    self.seen[key] = one_letter_holds(mine, *letters) if simple_ else can_hold(mine)
                if not self.seen[key]:
                    return False
                if last and not simple_ and not self.apart_holds(mine, key):
                    return False
                if curved and not simple_:
                    self.outside()                      # پورا فیصلہ الجبرا کے مرحلے پر
                    if last and self.multiply and len(letters) > 1 and not self.multiplied_holds(mine, letters):
                        return False
            except TooMany:
                raise Tired from None
        return True

    def fits(self, clauses, facts, sums):
        """کوئی تقسیم ایسی ہے جس میں سب شرطیں پوری ہوں؟ پہلے وہ جو مجبوری سے نکلیں، پھر ایک بات کو 1 اور پھر 0 رکھ کر۔"""
        self.left -= 1
        if self.left < 0:
            raise Tired
        facts, sums = dict(facts), list(sums)
        while True:
            alone, rest = [], []
            for clause in clauses:
                values = [(literal, self.known(literal, facts)) for literal in clause]
                if any(value_ is True for _, value_ in values):
                    continue
                now = tuple(literal for literal, value_ in values if value_ is None)
                if not now:
                    return False
                if len(now) == 1:
                    alone.append(now[0])
                else:
                    rest.append(now)
            clauses = rest
            if not alone:
                break
            before = len(sums)
            for literal in alone:
                value_ = self.known(literal, facts)
                if value_ is False:
                    return False
                if value_ is None:
                    self.learn(literal, facts, sums)
            if len(sums) > before and not self.all_hold(sums):
                return False
        if not clauses:
            return self.all_hold(sums, True)
        shortest = min(clauses, key=len)
        chosen = next((one for one in shortest if one[0] == "k"), shortest[0])
        return any(self.fits([*clauses, (one,)], facts, sums) for one in (chosen, self.denied(chosen)))


# ---------------------------------------------------------------- جج


class Judge:
    """سطریں ترتیب سے پڑھتا ہے۔ فیصلے اور ثبوت کے قدم چھ قاعدوں والے ہیں، ساتھ ایک قدم «حساب» کا ہے۔

    closed وہ باتیں ہیں جو ہمیشہ کے لیے ہیں: تعریفیں، حکم اور بند ہو چکے ثبوتوں کے نتیجے۔
    open کھلے ثبوت کی باتیں ہیں: فرض اور ان سے نکلے نتیجے۔ ثبوت بند ہو تو open خالی ہو جاتا ہے۔

    Evaluator اسی جج کو آگے بڑھاتا ہے: وہ لائبریریاں جوڑتا ہے اور جواب کے لفظ دیتا ہے۔
    """

    calc = staticmethod(calc)           # حساب کرنے والا

    libraries = ()                      # جڑی ہوئی لائبریریاں
    speaking = ()                       # وہ لائبریریاں جن کے اپنے لفظ اس پروگرام میں آئے

    def begin(self, names, places=False):
        """لائبریری جوڑنا Evaluator کا کام ہے۔"""
        return []

    tidy = staticmethod(tidy)           # سطر کی بات Kernel کی شکل میں

    def __init__(self, elaborated):
        self.verdicts, self.errors = [], []
        self.lines, self.facts = [], {}     # facts: سطر سے اس کی باتیں
        for meaning in elaborated.lines:
            if measure := said_of_measure(meaning.gates):
                self.error(meaning.line, f"«{term_text(measure)}» ناپ یا گنتی ہے، کوئی چیز یا فرد نہیں، اس لیے اس پر یہ حکم نہیں لگتا")
                continue
            try:
                self.facts[meaning.line] = tuple(map(self.tidy, meaning.gates))
                self.lines.append(meaning)
            except RecursionError:
                self.too_deep(meaning.line)
        self.jiha = {m.line: NECESSARY if m.role is Role.DEFINITION else m.modality for m in self.lines}
        self.broken = {error.line for error in elaborated.errors + self.errors}
        self.dropped = set(self.broken)     # غلطی والی سطریں، ٹکراؤ والے حکم بھی
        self.closed = {m.line: self.facts[m.line] for m in self.lines if m.role in (Role.DEFINITION, Role.VALUE)}
        self.based = {}                 # نتیجے کی سطر سے وہ اصل سطریں جن پر وہ کھڑا ہے
        self.pending = {}               # حساب والے نتیجے، بند ہو چکے ثبوتوں کے
        self.possible = {}              # «ممکن» والی سطریں۔ ان سے نتیجہ نکالنے کے قاعدے ابھی طے نہیں
        self.model, self.modelled = None, set()     # ایک مثال، اور closed کی وہ سطریں جو اس میں سب سچ ہیں
        self.modelling = True           # مثال نہ بن سکی ہو تو دوبارہ کوشش نہیں ہوتی
        self.start_proof()
        self.begin_sums(elaborated)

    def begin_sums(self, elaborated):
        """حساب، ناپ اور گنتی: تعریفیں، اکائیاں، نوعیں، اور وہ سطریں جن کا حساب ہو ہی نہیں سکتا۔"""
        sides = [[part for part, _ in inside(node)] for meaning in self.lines for node in (*meaning.gates, *filter(None, (meaning.asked,)))]
        self.speaking = self.begin(elaborated.names, any(   # وہ لائبریریاں جن کے اپنے لفظ اس پروگرام میں آئے
            any(isinstance(part, Listed) for part in one) and any(isinstance(part, (Constant, Variable)) for part in one) for one in sides))
        self.meanings = self.sum_definitions()
        self.risks, self.has_places = {}, False         # has_places: پروگرام میں کہیں (3، 4) جیسی لکھائی ہے
        self.seen, self.zeros = {}, {}
        self.units = self.unit_table()                  # اکائی سے (کتنی بنیادی اکائیاں، بنیادی اکائی)
        self.genus, self.differences = self.kind_table()    # نوع سے اس کی جنس اور فصلیں
        self.calc = Sums(self)
        for meaning in list(self.lines):
            nodes = (meaning.asked,) if meaning.asked else meaning.gates
            self.has_places |= any(isinstance(part, Listed) for node in nodes for part, _ in inside(node))
            self.risks[meaning.line] = [risk for node in nodes for risk in risks(meaning.line, node)]
        for meaning in list(self.lines):
            every = self.risks[meaning.line]
            self.risks[meaning.line] = [risk for risk in every if risk not in self.names_in(meaning.line)]
            trouble = meaning.line in self.closed and self.trouble(meaning)             # تعریفیں سب سے پہلے
            self.risks[meaning.line] = every
            if trouble:
                self.drop(meaning, trouble)
                self.lines.remove(meaning)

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
        trouble = self.trouble(meaning) if meaning.line not in self.closed or self.names_in(meaning.line) else None
        if trouble:
            self.drop(meaning, trouble)
            if meaning.role in (Role.ASSUME, Role.THEREFORE):
                self.after_broken_line()
            return None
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

    def by_logic(self, lines, goal, limits=LIMITS, clashing=False):
        """پہلے زبان خود، پھر لائبریریوں کے ساتھ۔ حرفوں والا حساب نہ ہو تو لائبریری کا کوئی کام نہیں۔"""
        if not clashing:
            near = related(lines, goal)
            core, sure = self.is_zero({**near, 0: (opposite(goal),)}, False)
            if core is None and sure:
                return decide(lines, goal, limits, clashing, self.calc, provable=False)
            if core and 0 in core and len(core) - 1 < len(near):
                found = decide({line: lines[line] for line in core if line}, goal, limits[:1], False, self.calc)
                if found.proof:
                    return found
        found = decide(lines, goal, limits, clashing, self.calc)
        if found.sums and self.libraries:           # اسی ترتیب میں، کیونکہ لائبریریاں پہلی ضرورت پر ہی پڑھی جاتی ہیں
            return decide(lines, goal, limits, clashing, self.calc, self.libraries)
        return found

    # ثبوت، ورنہ مثال

    def decide(self, lines, goal, limits=LIMITS, clashing=False):
        if not has_names(goal):
            lines = {line: facts for line, facts in lines.items() if not (facts and all(map(only_words, facts)))}
        if self.speaking and self.speaks(lines if clashing else related(lines, goal), goal):
            found = decide(lines, goal, limits, clashing, calc, self.libraries)
            return Finding(sums=True) if found.world else found         # مثال بنانے والا لائبریری کے لفظوں کا مطلب نہیں جانتا
        found = self.by_logic(lines, goal, limits, clashing)
        if found.proof or not clashing and self.is_zero({**related(lines, goal), 0: (opposite(goal),)}, False) == (None, True):
            return found
        return self.by_example(lines, goal, clashing) or found

    def look(self, lines, goal, clashing=False):
        found = self.decide(lines, goal, clashing=clashing)
        shown = self.example(lines if clashing else related(lines, goal), goal) if found.sums else None
        return Finding(world=shown[1]) if shown else found

    def modality_of(self, lines):
        """نتیجے کی جہت، صرف ثبوت کی سطروں سے۔ سب ضروری ہوں تو ضروری، سب ضروری یا ہمیشہ ہوں تو ہمیشہ، ورنہ خالی۔"""
        kinds = {self.jiha.get(line, "") for line in lines}
        if kinds == {NECESSARY}:
            return NECESSARY
        return ALWAYS if kinds and kinds <= {NECESSARY, ALWAYS} else ""

    def waits_on_possible(self, above, fact):
        """بات «ممکن» والی سطروں کے ساتھ ہی نکلتی ہو تو یہ وجہ، ورنہ خالی۔"""
        needed = self.possible and self.needed(above, self.possible, fact)
        if not needed:
            return ()
        return f"یہ سطر {numbers(needed)} پر کھڑا ہے جو «ممکن» ہے، اور «ممکن» سے نتیجہ نکالنے کے قاعدے ابھی طے نہیں",

    def verdict(self, meaning, **found):
        if meaning.role in (Role.CLAIM, Role.ASSUME):
            found.setdefault("modality", meaning.modality)
        return Verdict(meaning.line, meaning.role, self.facts[meaning.line], **found)

    def error(self, line, message):
        self.errors.append(KernelError(message, "", line, 1, 1))

    def too_deep(self, line):
        self.error(line, "یہ سطر بہت الجھی ہوئی ہے، Kernel اسے نہیں جانچ سکا۔ اسے چھوٹی سطروں میں توڑ کر لکھیں")

    # حکم اور فرض

    def claim(self, meaning):
        """حکم اوپر کی سطروں کے خلاف ہو تو ایرر، اور یہ سطر چھوڑ دی جاتی ہے۔"""
        fact, = self.facts[meaning.line]
        if meaning.modality == POSSIBLE:
            self.possible[meaning.line] = (fact,)
            return self.verdict(meaning)
        if self.true_in_model(fact):    # سب کچھ ایک ساتھ سچ ہو سکتا ہے، اس لیے اس کا الٹ ثابت ہو ہی نہیں سکتا
            self.closed[meaning.line] = (fact,)
            self.modelled.add(meaning.line)
            return self.verdict(meaning, notes=() if self.clashing else self.clash_note())
        together_ = {**self.closed, meaning.line: (fact,)}
        near = related(together_, fact)
        lines, sure = self.is_zero(near)
        message = ""
        if lines and meaning.line in lines:
            against = decide({line: near[line] for line in lines if line != meaning.line}, opposite(fact), LIMITS[:1], False, self.calc).proof
            message = against and self.against(meaning, against) or self.clash_words(meaning, lines)
        elif not sure:                                  # جو سطر 1 اور 0 کے حساب میں پوری نہ آئے، جیسے نسبت یا حرف ضرب حرف
            against = self.decide(self.closed, opposite(fact)).proof
            message = self.against(meaning, against) if against else ""
            if not message:
                clash = contradiction(near, self.calc)
                if clash and meaning.line in clash:
                    message = Judge.against(self, meaning, Proof((), tuple(line for line in clash if line != meaning.line)))
        if message:
            self.error(meaning.line, message)
            self.dropped.add(meaning.line)
            return None
        self.closed[meaning.line] = (fact,)
        warning = self.remodel(meaning.line, fact)
        warning = () if sure else warning
        return self.verdict(meaning, notes=warning + (() if self.clashing else self.clash_note()))  # پہلے سے ٹکراؤ ہو تو بتایا جا چکا

    def new_sum(self, multiply=True):
        return ZeroOne(self.units, self.seen, multiply)

    def opened(self, fact):
        return unfold(fact, self.meanings)

    def is_zero(self, lines, multiply=True):
        """1 اور 0 کا حساب۔ انہی سطروں پر ایک بار ہو جائے تو جواب یاد رہتا ہے۔"""
        key = multiply, tuple((line, tuple(facts)) for line, facts in lines.items())
        if key not in self.zeros:
            self.zeros[key] = self.zero_or_not(lines, multiply)
        return self.zeros[key]

    def zero_or_not(self, lines, multiply):
        found, sure = self.zero_sum(lines, multiply)
        return found, sure and not self.speaks(lines) and not any(      # لائبریری کے لفظ اور چھوٹے بڑے کے قانون اس حساب کو نہیں آتے
            counts(part) for facts in lines.values() for fact in facts for part, _ in inside(fact))

    def zero_sum(self, lines, multiply=True):
        """(ایک ساتھ پوری نہ ہو سکنے والی سطریں یا None، حساب پورا تھا یا نہیں)۔ فالتو سطریں ایک ایک کر کے نکل جاتی ہیں۔"""
        said = {line: [self.opened(fact) for fact in facts] for line, facts in lines.items()}
        whole_sum = self.new_sum(multiply)
        found = whole_sum.is_zero(said)
        for line in sorted(found or (), reverse=True):
            rest = [one for one in found if one != line]
            if self.new_sum(multiply).is_zero({one: said[one] for one in rest}):
                found = rest
        return found, whole_sum.sure

    def clash_words(self, meaning, lines):
        others = [line for line in lines if line != meaning.line]
        if any(counts(part) or isinstance(part, Same) for line in lines for fact in self.facts[line] for part, _ in inside(fact)):
            said_of = f"سطر {numbers(others)} سے " if others else ""
            if isinstance(self.facts[meaning.line][0], ForAll):
                return (f"حساب غلط ہے: {said_of}اس کا مطلب ہے کہ ہر عدد کے لیے یہی ہو، اور یہ نہیں ہو سکتا۔ "
                        "کسی ایک نامعلوم کی بات ہو تو شروع میں فرضٌ لکھیں")
            return f"حساب غلط ہے: {said_of}یہ کسی عدد پر سچ نہیں ہو سکتا"
        return Judge.against(self, meaning, Proof((), tuple(others)))

    def true_in_model(self, fact):
        """یاد رکھی ہوئی مثال میں اوپر کی سب سطریں سچ ہیں، اور یہ نئی بات بھی۔"""
        if not (self.model and self.modelled == set(self.closed) and logic_only(fact)):
            return False
        new = [thing for thing in dict.fromkeys(things_in(fact)) if thing not in self.model.names]
        if len(new) > 2 or not all(isinstance(one, Individual) for one in new):
            return False
        # نیا فرد مثال کی کسی پرانی چیز کا دوسرا نام ہو سکتا ہے: چیزیں وہی رہتی ہیں، اس لیے اوپر کی سطریں سچ ہی رہتی ہیں
        worlds = (updated(self.model, names={**self.model.names, **dict(zip(new, chosen))})
                  for chosen in product(self.model.things, repeat=len(new)))
        try:
            for world in worlds:
                if truth(fact, updated(world, left=LIMITS[-1])) is True:
                    self.model = world
                    return True
        except (Tired, RecursionError):
            pass
        return False

    def remodel(self, line, fact):
        """closed کی سب سطروں کے لیے نئی مثال۔ پوری تلاش کے بعد بھی نہ ملے تو تنبیہ۔ یہ ثبوت نہیں، اس لیے ایرر نہیں۔
        تلاش ادھوری رہے (حد پوری ہو، یا دنیا بہت بڑی چاہیے)، حساب والی سطریں ہوں، یا لائبریری کے لفظ، تو کچھ نہیں کہا جاتا۔"""
        facts = [one for facts in self.closed.values() for one in facts]
        if not self.modelling or getattr(self, "speaking", ()) or not all(map(logic_only, facts)):
            return ()
        try:
            world = small_world(facts, LIMITS[-1])
        except (Tired, RecursionError):
            self.modelling = False
            return ()
        if world is None:           # پہلے کی سطریں سچ ہو سکتی تھیں، اس لیے نئی سطر سے جڑی سطریں دیکھنا کافی ہے
            near = [one for facts_ in related(self.closed, fact).values() for one in facts_]
            try:
                wrong, world = never_true(near) if len(near) == len(facts) or not small_world(near, LIMITS[-1]) else (False, None)
            except (Tired, RecursionError):
                wrong, world = False, None
            if wrong:
                self.modelling = False
                return f"سطر {line} تک کی سطریں شاید ایک ساتھ سچ نہیں ہو سکتیں، انہیں دوبارہ دیکھیں",
            if world is None or len(near) < len(facts):     # سب سطروں کی مثال نہیں ملی، اگلی سطر پر پھر دیکھا جائے گا
                return ()
        self.model, self.modelled = world, set(self.closed)
        return ()

    def against(self, meaning, proof):
        """حکم کے الٹ کا ثبوت مل گیا، اس کی غلطی کے لفظ۔"""
        lines = self.bases(proof.lines)
        return (f"یہ حکم سطر {numbers(lines)} کے خلاف ہے، سب ایک ساتھ سچ نہیں ہو سکتے۔ ان میں سے ایک بدلیں" if lines else
                "یہ حکم خود اپنے خلاف ہے، کبھی سچ نہیں ہو سکتا۔ اسے بدلیں")

    def assume(self, meaning):
        if self.concluded:
            self.end_proof()
        if meaning.modality == POSSIBLE:
            self.possible[meaning.line] = self.facts[meaning.line]
            return self.verdict(meaning)
        self.assumed[meaning.line] = self.open[meaning.line] = self.facts[meaning.line]
        return self.verdict(meaning, notes=self.clash_note())

    def clash_note(self):
        """فرض اوپر کی سطروں سے ٹکرائے تو یہ بتایا جاتا ہے۔ یہ غلطی نہیں، خلف کے ثبوت میں ایسا ہی ہوتا ہے۔"""
        facts = [fact for facts in self.assumed.values() for fact in facts]
        if not facts:
            return ()
        found, sure = self.is_zero({**self.closed, **self.assumed})
        if sure or found:
            lines = None if not found else self.bases([line for line in found if line not in self.assumed])
        else:
            together = facts.pop()
            for fact in reversed(facts):
                together = opposite(gate(fact, together))
            against = self.decide(self.closed, opposite(together)).proof
            if against:
                lines = self.bases(against.lines)
            else:
                clash = contradiction({**self.closed, **self.assumed}, self.calc)
                lines = None if clash is None else self.bases([line for line in clash if line not in self.assumed])
        self.clashing = lines is not None
        if not self.clashing:
            return ()
        against = f"سطر {numbers(lines)} کے" if lines else "خود اپنے"
        return f"فرض {against} خلاف ہے۔ یہ غلطی نہیں، خلف کے ثبوت میں ایسا ہی ہوتا ہے",

    # ثبوت

    def therefore(self, meaning):
        if found := self.statement_of(self.facts[meaning.line][0]):
            return self.therefore_words(meaning, *found)
        self.now = meaning
        self.concluded = True
        line, (fact,) = meaning.line, self.facts[meaning.line]
        above = {**self.closed, **self.open}
        found = self.look(above, fact, self.clashing)
        if found.proof:
            self.based[line] = self.bases(found.proof.lines)
            self.unfolded[line] = expand(found.proof.steps, self.unfolded)
            self.waiting[line] = self.generalise(fact, self.unfolded[line]).steps[-1].fact
            self.open[line] = (fact,)
            return self.verdict(meaning, answer=Answer.PROVED, proof=found.proof,
                                modality=self.modality_of(self.based[line]))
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
        if waits := self.waits_on_possible(above, fact):
            return Answer.UNKNOWN, waits, None
        notes = self.hints(line, fact, above)
        if self.dropped_above(line):
            return Answer.UNKNOWN, notes + self.dropped_above(line), None
        if not found.world:
            why = notes or (
                "ثبوت نہیں ملا، اور یہ بھی طے نہیں ہوا کہ ہے ہی نہیں۔ بیچ کا کوئی إذنْ لکھیں",)
            return Answer.UNKNOWN, why, None
        example = picture(found.world, fact, chain(*related(above, fact).values()))
        return Answer.REFUSED, notes or (f"ہو سکتا ہے کہ اوپر کی سب سطریں سچ ہوں اور یہ نہ ہو۔ مثال: {example}",), None

    def later(self, line, fact, above):
        """بات حساب پر ٹھہری ہے اور طے نہیں ہوئی، اس کی وجہ۔"""
        return "اس میں حساب ہے، اسے Evaluator طے کرے گا",

    def dropped_above(self, line):
        lines = [number for number in sorted(self.dropped) if number < line]
        return (f"سطر {numbers(lines)} غلطی کی وجہ سے شامل نہیں ہوئی، پہلے وہ ٹھیک کریں",) if lines else ()

    def hints(self, line, fact, above):
        """کیا بدلنے سے یہ بات نکل آئے گی۔"""
        below = {m.line: self.facts[m.line] for m in self.lines if m.role is Role.CLAIM and m.line > line}
        needed = self.needed(above, below, fact)
        if needed:
            return f"یہ سطر {numbers(needed)} سے نکلتا ہے، مگر وہ نیچے ہے۔ اسے اس سطر سے اوپر لکھیں",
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
        if words := self.statement_of(self.facts[meaning.line][0]):
            return self.question_words(meaning, *words)
        line, (fact,) = meaning.line, self.facts[meaning.line]
        found = []
        for answer, goal in ((Answer.YES, fact), (Answer.NO, opposite(fact))):
            found.append(self.look(self.closed, goal))
            proof = found[-1].proof
            if proof:
                return self.verdict(meaning, answer=answer, proof=proof,
                                    modality=self.modality_of(self.bases(proof.lines)))
        if any(one.sums for one in found):
            return self.verdict(meaning, answer=Answer.LATER, notes=self.later(line, fact, self.closed))
        notes = (self.waits_on_possible(self.closed, fact) or self.waits_on_possible(self.closed, opposite(fact))
                 or self.hints(line, fact, self.closed) or self.hints(line, opposite(fact), self.closed))
        if self.dropped_above(line):
            notes += self.dropped_above(line)
        elif not notes:
            if not all(one.world for one in found):
                notes = "نہ بات ثابت ہوئی نہ اس کا الٹ، اور یہ بھی طے نہیں ہوا کہ ثبوت ہے ہی نہیں",
        return self.verdict(meaning, answer=Answer.UNKNOWN,
                            notes=notes or ("اوپر کی سطروں کے ساتھ یہ بات بھی ہو سکتی ہے اور اس کا الٹ بھی",))

    def ask(self, meaning):
        """قیمت کا سوال، جیسے 2 + 3 ؟"""
        return self.verdict(meaning, answer=Answer.LATER, notes=("قیمت Evaluator نکالے گا",))

    # حساب، ناپ، گنتی اور مثال

    def speaks(self, lines, *facts):
        """ان باتوں میں کسی لائبریری کا اپنا لفظ آیا ہے۔ ایسی بات کا فیصلہ اسی لائبریری کے ساتھ ہوتا ہے، بنائی ہوئی مثال سے نہیں۔"""
        return any(library.speaks(part) for library in self.speaking
                   for fact in (*facts, *(fact for facts in lines.values() for fact in facts)) for part, _ in inside(fact))

    def sum_definitions(self):
        """جن ناموں کی تعریف میں حساب ہے: نام سے (مطلب، تعریف کے گیٹ)"""
        waiting, found = {}, {}
        for meaning in self.lines:
            gates = self.facts[meaning.line]
            if meaning.role is Role.DEFINITION and len(gates) == 2:
                match core(gates[0]):
                    case Nand(Holds(name), rest) if rest:
                        body, depth = opposite(rest), gates[0]
                        while isinstance(depth, ForAll):
                            body, depth = ForAll(None, body), depth.body
                        waiting[name] = body, gates
        while more := {name: one for name, one in waiting.items() if name not in found and any(
                isinstance(part, COUNTED) or isinstance(part, Holds) and part.name in found for part, _ in inside(one[0]))}:
            found |= more
        return found

    def drop(self, meaning, message):
        """سطر پر غلطی لکھ کر اسے چھوڑ دیتا ہے۔"""
        self.error(meaning.line, message)
        self.dropped.add(meaning.line)
        self.closed.pop(meaning.line, None)

    def names_in(self, line):
        """سطر کے حساب میں آئے ہوئے نام۔ تعریف سب سے پہلے پڑھی جاتی ہے، مگر نام کا ناپ اپنی باری پر دیکھا جاتا ہے۔"""
        return [risk for risk in self.risks[line] if risk.why == "عدد" and isinstance(risk.thing, Individual)]

    # نوع، افراد اور اکائیاں

    def unit_table(self):
        """«مترٌ = 100 × سنمٌ» والی سطریں۔ اکائی کی اکائی ہو تو آخر والی بنیاد تک: کلو میٹر = 1000 × متر = 100000 × سنم"""
        table = {}
        for meaning in self.lines:
            if meaning.role is not Role.UNIT:
                continue
            many, base = meaning.unit
            try:
                factor, root_ = table.get(base, (ONE, base))
                factor = times(count(many), factor)
            except NoAnswer:
                continue
            if factor:
                table[meaning.told] = factor, root_
        return table

    def kind_table(self):
        """نوع کی تعریف والی سطروں سے: ہر نوع کی جنس اور فصلیں، اور وہ سب لفظ جو کہیں فصل بنے۔"""
        genus, differences = {}, set()
        for meaning in self.lines:
            if meaning.role is not Role.DEFINITION or len(meaning.facts) < 2:
                continue
            found = []
            for fact in meaning.facts[:-1]:        # آخری بات الٹی طرف والی ہے
                match fact:
                    case ForAll(_, IfThen(Holds(word, (_,)), Holds(part, (_,)))) if word.job is Job.KIND:
                        found.append((word, part))
            if found:
                genus[found[0][0]] = tuple(part for _, part in found)
                differences.update(part for _, part in found[1:])
        return genus, differences

    def composition(self, kind, seen=()):
        """نوع کن بنیادی لفظوں کی ضرب ہے: بشر = حيي × نطق، اور حيي کی اپنی تعریف ہو تو وہ بھی کھلتی ہے۔"""
        if kind.builtin:
            return frozenset()
        if kind not in self.genus or kind in seen:
            return frozenset({kind})
        return frozenset().union(*(self.composition(part, (*seen, kind)) for part in self.genus[kind]))

    def kind_names(self):
        return list(dict.fromkeys(name for word, parts in self.genus.items() for name in (word, *parts) if not name.builtin))

    def proven(self, fact):
        return self.decide(self.closed, fact).proof

    def is_a(self, one, two):
        """ہر one، two ہے: تعریف سے، یا اوپر کے حکموں سے Kernel کے ثبوت سے۔"""
        return (two.builtin or one is two or self.composition(two) <= self.composition(one)
                or bool(self.proven(plain(Form.ALL, one, two))))

    def exclusion(self, one, two):
        """وہ لکھی ہوئی «لا شيءَ» والی بات جس سے one اور two کا کوئی فرد مشترک نہیں: ا × ب = 0 ہو، one ا ہو اور two ب۔"""
        for facts in self.closed.values():
            for fact in facts:
                match simple(fact):
                    case (Form.NONE, Name() as first, Name() as second):
                        if (self.is_a(one, first) and self.is_a(two, second)
                                or self.is_a(one, second) and self.is_a(two, first)):
                            return fact
        return None

    def count_overlap(self, kinds):
        """کوئی فرد دو بار تو نہیں گنا جا رہا۔ ہر جوڑے کی ضد لکھی ہو تو وہی باتیں دیتا ہے، ورنہ Undecided۔"""
        used = []
        for at, one in enumerate(kinds):
            for two in kinds[at + 1:]:
                if self.is_a(one, two) or self.is_a(two, one):
                    small, big = (one, two) if self.is_a(one, two) else (two, one)
                    raise Undecided(f"ہر {small.text}، {big.text} ہے، اس لیے ایک ہی فرد دو بار گنا جا سکتا ہے")
                fact = self.exclusion(one, two)
                if fact is None:
                    raise Undecided(f"یہ نہیں لکھا کہ {one.text} اور {two.text} کا کوئی فرد مشترک نہیں، اس لیے ایک ہی "
                                    f"فرد دو بار گنا جا سکتا ہے۔ ان کی یا ان کی فصلوں کی ضد لکھیں، "
                                    f"جیسے لا شيءَ {one.text}ٍ {two.text}ٌ")
                used.append(fact)
        return used

    def common_genus(self, kinds):
        """سب سے قریب مشترک جنس: وہ نوع جو سب پر لگے، اور خود باقی ہر مشترک جنس کے نیچے ہو۔ کوئی نہ ہو تو شيء۔
        جو لفظ صرف فصل ہے (جیسے نطق) وہ جنس نہیں گنا جاتا۔"""
        generas = {parts[0] for parts in self.genus.values()}
        said = [found[2] for facts in self.closed.values() for fact in facts
                if (found := simple(fact)) and found[0] is Form.ALL and isinstance(found[2], Name)]
        pool = dict.fromkeys((*self.genus, *(parts[0] for parts in self.genus.values()), *said))
        common = [genus for genus in pool
                  if not genus.builtin and not (genus in self.differences and genus not in generas and genus not in self.genus)
                  and all(self.is_a(kind, genus) for kind in kinds)]
        if not common:
            return EVERYTHING
        nearest = [genus for genus in common if all(self.is_a(genus, other) for other in common)]
        if not nearest:
            raise Undecided(f"مشترک جنسیں ایک سے زیادہ ہیں اور ان میں قریب والی طے نہیں: "
                            f"{'، '.join(genus.text for genus in common)}")
        return nearest[0]

    def total(self, group):
        """سب افراد ایک گنتی میں: (گنتی، جنس)۔ 2 بشرٌ + 3 فرسٌ سے (5، حيي)"""
        if len(group.counts) == 1:
            (kind, many), = group.counts.items()
            return many, kind
        kinds = list(group.counts)
        self.count_overlap(kinds)
        many = {}
        for one in group.counts.values():
            many = plus(many, one)
        return many, self.common_genus(kinds)

    def add_kinds(self, one, two, sign):
        """افراد جمع یا منفی۔ منفی تبھی جب دوسری چیز پہلی کے اندر ہو۔"""
        counts_ = dict(one.counts)
        for kind, many in two.counts.items():
            if sign == "+":
                counts_[kind] = plus(counts_.get(kind, {}), many)
                continue
            holder = kind if kind in counts_ else next((other for other in counts_ if self.is_a(kind, other)), None)
            if holder is None:
                raise Mixed(f"{kind.text} کا ہر فرد {' یا '.join(k.text for k in counts_)} کے اندر نہیں، اس لیے منفی نہیں ہوتا")
            counts_[holder] = plus(counts_[holder], times(many, MINUS))
            if counts_[holder] and not positive(counts_[holder]):
                raise Mixed(f"{holder.text} جتنے ہیں ان سے زیادہ نہیں گھٹائے جا سکتے")
        return Group({kind: many for kind, many in counts_.items() if many} or counts_)

    def divide_kind(self, one, two):
        """نوع ÷ نوع، صرف لکھی ہوئی تعریف پر: انسان ÷ حیوان = ناطق۔ دوسری کا ہر لفظ پہلی میں ہونا چاہیے۔"""
        if not two.parts <= one.parts:
            raise Mixed(f"تعریف میں {self.shown(two)}، {self.shown(one)} کے اندر نہیں، اس لیے تقسیم نہیں ہوتی")
        return Kinds(one.parts - two.parts)

    def name_kinds(self, parts):
        """مفہوم کو لفظوں میں: پورا ایک لفظ ہو تو وہی، ورنہ سب سے بڑے لفظوں کی ضرب۔"""
        if not parts:
            return EVERYTHING
        known = [(name, self.composition(name)) for name in self.kind_names()]
        for name, composed in known:
            if composed == parts:
                return name
        chosen, covered = [], frozenset()
        for name, composed in sorted(known, key=lambda pair: -len(pair[1])):
            if composed <= parts and not composed <= covered:
                chosen.append(name)
                covered |= composed
        chosen += sorted(parts - covered, key=lambda name: name.text)
        term = chosen[0]
        for name in chosen[1:]:
            term = Arithmetic("×", term, name)
        return term

    def unit_value(self, many, unit):
        """اتنی اکائیاں، بنیادی اکائی میں: 2 متر سے 200 سنم"""
        factor, root_ = self.units.get(unit, (ONE, unit))
        return Measure(times(many, factor), ((root_, 1),))

    def valued(self, thing, seen=()):
        """کانسٹنٹ، حرف یا فرد کی وہ قیمت جو نوع یا اکائی میں لکھی گئی، جیسے س = 2 مترٌ، یا ایسے کانسٹنٹوں سے بنی،
        جیسے ج : ا + ب۔ ورنہ None۔"""
        seen = (*seen, thing)

        def measured(value):
            return has_names(value) or any(isinstance(part, Constant) and self.valued(part, seen) is not None
                                           for part, _ in inside(value) if part not in seen)

        return next((other for facts in self.closed.values() for fact in facts if isinstance(fact, Same)
                     for one, other in ((fact.left, fact.right), (fact.right, fact.left))
                     if one == thing and all(part != thing for part, _ in inside(other)) and measured(other)), None)

    def has_words(self, node):
        return has_names(node) or any(isinstance(part, NAMES) and self.valued(part) is not None for part, _ in inside(node))

    def value_of(self, term):
        """حساب کا جواب Measure، Group یا Kinds۔ غلط ملاوٹ پر Mixed، جواب نہ ہو تو NoAnswer، پتا نہ چلے تو Undecided۔"""
        match term:
            case Number() | Pi():
                return Measure(count(term))
            case Name() if term.job in UNITS:
                return self.unit_value(ONE, term)
            case Name() if term.job is Job.KIND:
                return Kinds(self.composition(term))
            case Quantity(many, kind) if kind.job in UNITS:
                return self.unit_value(count(many), kind)
            case Quantity(many, kind) if kind.job is Job.KIND:
                return Group({kind: count(many)})
            case Constant() | Variable() | Individual():
                if (other := self.valued(term)) is not None:
                    return self.value_of(other)
                answer = self.settled(self.closed, term)(term)
                if is_number(answer, calc) and not isinstance(answer, Listed):
                    return Measure(count(answer))
                raise Undecided(f"{term_text(term)} کی قیمت معلوم نہیں")
            case Negative(inner):
                match self.value_of(inner):
                    case Measure(amount, dims):
                        return Measure(scaled(amount, MINUS), dims)
            case Root(inner):
                match self.value_of(inner):
                    case Measure(amount, dims) if all(power_ % 2 == 0 for _, power_ in dims):
                        return Measure(root(amount), tuple((unit, power_ // 2) for unit, power_ in dims))
                raise Mixed(f"{term_text(inner)} کا جذر نہیں ہوتا، جذر عدد اور مربع ناپ کا ہوتا ہے")
            case Arithmetic("^", base, Number(digits)):
                match self.value_of(base):
                    case Measure(amount, dims):
                        times_ = exponent(digits)
                        return Measure(power(amount, times_), tuple((unit, p * times_) for unit, p in dims))
                    case Kinds() as kinds:
                        return kinds                    # مفہوم دہرانے سے نہیں بدلتا: بشر × بشر = بشر
            case Arithmetic(sign, left, right):
                return self.worked(term, sign, self.value_of(left), right)
        raise Mixed(f"{term_text(term)} پر یہ حساب نہیں ہوتا")

    def worked(self, term, sign, one, right):
        # متر ÷ طول = 100 سنم: پیمانے سے تقسیم کریں تو بنیادی اکائیوں کی گنتی بچتی ہے
        if (sign == "÷" and isinstance(right, Name) and right.job is Job.MEASURE and right not in self.units
                and isinstance(one, Measure) and len(one.dims) == 1 and one.dims[0][1] == 1
                and one.dims[0][0].dimension == bare_name(right)):
            return one
        two = self.value_of(right)
        match sign, one, two:
            case ("+" | "−"), Measure(a, dims), Measure(b, others):
                if dims != others:
                    raise Mixed(f"ایک طرف {unit_text(dims)} ہے اور دوسری طرف {unit_text(others)}، یہ جمع یا تفریق نہیں ہوتے")
                return Measure(plus(a, b if sign == "+" else times(b, MINUS)), dims)
            case ("+" | "−"), Group(), Group():
                return self.add_kinds(one, two, sign)
            case "×", Measure(a, dims), Measure(b, others):
                return Measure(times(a, b), joined(dims, others))
            case "×", Kinds(a), Kinds(b):
                return Kinds(a | b)
            case ("×", Kinds() as kinds, Measure(amount, ())) | ("×", Measure(amount, ()), Kinds() as kinds) if amount == ONE:
                return kinds                            # 1 کا مطلب سب کچھ ہے
            case ("×", Measure(a, ()), Group(counts_)) | ("×", Group(counts_), Measure(a, ())):
                return Group({kind: times(many, a) for kind, many in counts_.items()})
            case "÷", Measure(a, dims), Measure(b, others):
                return Measure(times(a, under_one(b)), joined(dims, others, -1))
            case "÷", Kinds(), Kinds():
                return self.divide_kind(one, two)
            case "÷", Group(counts_), Measure(a, ()):
                part = under_one(a)
                return Group({kind: times(many, part) for kind, many in counts_.items()})
        raise Mixed(f"{term_text(term)} پر یہ حساب نہیں ہوتا")

    def measure_term(self, measure, prefer=None):
        """ناپ کو زبان کی لکھائی میں۔ prefer: وہ اکیلی اکائی جو پوچھنے والے نے لکھی، ورنہ بنیادی اکائی۔"""
        amount, dims = measure.amount, measure.dims
        if prefer is not None and len(dims) == 1:
            factor, root_ = self.units.get(prefer, (ONE, prefer))
            unit, power_ = dims[0]
            if unit is root_:
                amount = times(amount, power(under_one(factor), power_) if power_ > 0 else power(factor, -power_))
                dims = (prefer, power_),
        term = number(amount)
        if not dims:
            return term
        if len(dims) == 1 and dims[0][1] == 1 and isinstance(term, Number):
            return Quantity(term, dims[0][0])
        for unit, power_ in sorted(dims, key=lambda pair: -pair[1]):
            piece = unit if abs(power_) == 1 else Arithmetic("^", unit, Number(str(abs(power_)), None))
            term = Arithmetic("×" if power_ > 0 else "÷", term, piece)
        return term

    def preferred(self, term):
        """حساب میں ایک ہی اکائی لکھی ہو تو جواب اسی میں۔ اکیلی لکھی ہوئی مقدار، جیسے «2 مترٌ = …» کا ایک طرف، بنیادی اکائی میں۔"""
        if not isinstance(term, (Arithmetic, Negative)):
            return None
        units = {part.kind if isinstance(part, Quantity) else part for part, _ in inside(term)
                 if isinstance(part, Quantity) and part.kind.job in UNITS or isinstance(part, Name) and part.job in UNITS}
        return units.pop() if len(units) == 1 else None

    def shown(self, found, prefer=None):
        match found:
            case Measure():
                return term_text(self.measure_term(found, prefer))
            case Kinds(parts):
                return term_text(self.name_kinds(parts))
            case Group(counts_):
                return " + ".join(f"{term_text(number(many))} {kind.text}" for kind, many in counts_.items())

    def statement_of(self, fact):
        """نوع یا اکائی کے حساب کی برابری یا چھوٹے بڑے کی بات: (بات، نفی؟)، ورنہ None۔"""
        denied = isinstance(fact, Nand) and fact.right is None
        node = fact.left if denied else fact
        compares_ = isinstance(node, Same) or isinstance(node, Holds) and counts(node)
        return (node, denied) if compares_ and self.has_words(node) else None

    def weigh(self, node):
        """(سچ یا جھوٹ، حساب کے لفظ)"""
        sides = (node.left, node.right) if isinstance(node, Same) else node.sides
        one, two = map(self.value_of, sides)
        note = "، ".join(f"{term_text(side)} = {answer}" for side, found in zip(sides, (one, two))
                        if (answer := self.shown(found, self.preferred(side))) != term_text(side))
        holds = self.same_value(one, two) if isinstance(node, Same) else self.smaller(one, two)
        return holds, note or term_text(sides[0]) + " اور " + term_text(sides[1])

    def same_value(self, one, two):
        match one, two:
            case Measure(a, dims), Measure(b, others):
                if dims != others:
                    raise Mixed(f"ایک طرف {unit_text(dims)} ہے اور دوسری طرف {unit_text(others)}، یہ برابر نہیں ہو سکتے")
                return a == b
            case Kinds(a), Kinds(b):
                return a == b
            case (Kinds(parts), Measure(amount, ())) | (Measure(amount, ()), Kinds(parts)) if not amount or amount == ONE:
                return bool(amount) and not parts       # 1 شيء ہے، 0 لا شيء
            case Group(a), Group(b):
                if a == b:
                    return True
                (many, genus), (other, kind) = self.total(one), self.total(two)
                if genus is kind:
                    return many == other
                if many != other and (self.is_a(genus, kind) or self.is_a(kind, genus)):
                    return False
                if self.is_a(genus, kind):              # بائیں والا ہر فرد دائیں والی نوع ہے
                    return True
                raise Undecided(f"{genus.text} اور {kind.text} کی گنتی آپس میں طے نہیں ہوتی")
            case (Group() as group, Measure(amount, ())) | (Measure(amount, ()), Group() as group):
                return self.total(group)[0] == amount
        raise Mixed("یہ دو الگ قسم کی چیزیں ہیں، برابر نہیں ہو سکتیں")

    def smaller(self, one, two):
        if isinstance(one, Group):
            one = Measure(self.total(one)[0])
        if isinstance(two, Group):
            two = Measure(self.total(two)[0])
        if not (isinstance(one, Measure) and isinstance(two, Measure) and one.dims == two.dims):
            raise Mixed("چھوٹا بڑا صرف ایک ہی ناپ کے عدد ہوتے ہیں")
        return positive(plus(two.amount, times(one.amount, MINUS)))

    def word_trouble(self, meaning):
        """نوع یا اکائی والی سطر کی غلطی کے لفظ، ورنہ None۔ غلط حساب حکم یا فرض میں نہیں آ سکتا۔"""
        try:
            if meaning.asked:
                self.value_of(tidy(meaning.asked))
                return None
            for fact in self.facts[meaning.line]:
                if found := self.statement_of(fact):
                    node, denied = found
                    holds, note = self.weigh(node)
                    if holds == denied and meaning.role in (Role.CLAIM, Role.ASSUME):
                        return f"حساب غلط ہے: {note}"
        except Mixed as why:
            return str(why)
        except NoAnswer:
            return "اس حساب کا کوئی جواب نہیں: صفر سے تقسیم، منفی کا جذر، یا بہت بڑا عدد"
        except Undecided:
            return None
        return None

    def therefore_words(self, meaning, node, denied):
        self.now, self.concluded = meaning, True
        try:
            holds, note = self.weigh(node)
        except (Undecided, NoAnswer) as why:
            return self.verdict(meaning, answer=Answer.LATER, notes=(str(why) or "یہ حساب نہیں نکلا",))
        if holds == denied:
            self.error(meaning.line, f"یہ نتیجہ غلط ہے۔ {note}")
            return self.verdict(meaning, answer=Answer.REFUSED, notes=(note,))
        return self.verdict(meaning, answer=Answer.LATER, notes=(
            note, "حساب ٹھیک ہے، مگر نوع اور اکائی والے حساب کا ثبوت Kernel ابھی نہیں جانچتا۔ اسے سوال (؟) سے پوچھیں"))

    def question_words(self, meaning, node, denied):
        try:
            holds, note = self.weigh(node)
        except Undecided as why:
            return self.verdict(meaning, answer=Answer.UNKNOWN, notes=(str(why),))
        except (Mixed, NoAnswer) as why:
            return self.verdict(meaning, answer=Answer.LATER, notes=(str(why) or "یہ حساب نہیں نکلا",))
        return self.verdict(meaning, answer=Answer.YES if holds != denied else Answer.NO, notes=(note,))

    def all_of(self, facts):
        """سب باتیں ایک ساتھ، اور ان کا ثبوت۔ کوئی بات نہ ہو یا ثبوت نہ ملے تو None۔"""
        facts = list(dict.fromkeys(facts))
        if not facts:
            return None
        together = facts.pop()
        for fact in reversed(facts):
            together = opposite(Nand(fact, together))
        return self.proven(together)

    # قیمت

    def settled(self, lines, *things, spare=None):
        """اوپر کی باتوں سے ہر چیز کی سب سے سادہ شکل دینے والا: حساب کی جگہ جواب، حرف کی جگہ قیمت۔ سطریں آپس میں ٹکرائیں
        تو spare والی سطریں دیکھی جاتی ہیں۔"""
        branch = self.gathered(lines, *things) or spare and self.gathered(spare, *things) or Branch(Search({}, things[0], LIMITS[-1], calc))
        return lambda thing: branch.lightest(tidy(thing))

    def gathered(self, lines, *things):
        """ان چیزوں سے متعلق سطروں سے جو کچھ نکلتا ہے، لائبریریوں کی مدد سے بھی۔ سطریں آپس میں ٹکرائیں تو None۔"""
        about = Same(things[0], things[0])
        for thing in things[1:]:
            about = Nand(about, Same(thing, thing))
        lines = related(lines, about)
        search = Search(lines, about, LIMITS[0], calc, self.libraries if self.letters_in(lines) or self.speaks(lines) else ())
        search.strict = True                            # سطریں ٹکرائیں تو پکڑا جائے
        branch = Branch(search)
        try:
            for line, facts in lines.items():
                for fact in facts:
                    branch.learn(fact, search.write(Rule.LINE, fact, (), line))
            branch.settle()
            while search.help(branch):
                branch.settle()
        except Clash:
            return None
        except Tired:
            branch = Branch(search)
        search.left = LIMITS[-1]
        return branch

    @staticmethod
    def letters_in(lines):
        """کسی سطر میں ایسا حساب ہے جو صرف عددوں سے طے نہیں ہوتا، جیسے س + 3 = 7"""
        return any(counts(part) and any(isinstance(piece, (Constant, Variable)) for piece, _ in inside(part))
                   for facts in lines.values() for fact in facts for part, _ in inside(fact))

    def example(self, lines, goal, strict=True):
        return None if self.speaks(lines, goal) else example(self.base(lines), goal, self.meanings, strict)

    def base(self, lines):
        """ثابت ہو چکے نتیجوں کے بغیر۔ وہ باقی سطروں سے نکلے ہیں، اس لیے مثال میں خود ہی سچ ہوتے ہیں۔"""
        return {line: facts for line, facts in lines.items()
                if line not in self.based and not (facts and all(map(only_words, facts)))}

    def by_example(self, lines, goal, clashing):
        """«ہر س: س + 3 = 7» کا رد: Kernel کو چند عدد دیے جاتے ہیں کہ س کی جگہ یہ رکھ کر دیکھو۔ ثبوت پھر Kernel ہی بناتا ہے۔
        عدد «0 = 1 نہیں ہے» جیسی سطر میں دیے جاتے ہیں، جو ثبوت میں «حساب» کا قدم بن جاتی ہے۔"""
        match goal:
            case Nand(ForAll() as one, None) if any(isinstance(part, Same) or counts(part)
                                                    for part, _ in inside(unfold(one, self.meanings))):
                found = self.example(related(lines, goal), one, strict=False)
            case _:
                return None
        first, *more = dict.fromkeys((*(found[0].values() if found else ()), *map(Number, "01", (None, None))))
        clues = tuple(opposite(Same(first, number)) for number in more)
        near_lines = lines if clashing else related(lines, goal)        # اشارہ بھی دیکھا جائے، اس لیے چھانٹی پہلے ہی کر لی
        proof = self.by_logic({**near_lines, CLUE: clues}, goal, LIMITS[:1], clashing=True).proof
        if not proof:
            return None
        steps = [updated(step, rule=Rule.SUM, extra=None) if step.extra == CLUE and step.rule is Rule.LINE else step
                 for step in proof.steps]
        return Finding(check(lines, goal, steps, calc))

    # جو حساب ہو ہی نہیں سکتا

    def trouble(self, meaning):
        """صفر سے تقسیم ہو، منفی عدد کا جذر ہو، یا حساب میں عدد کی جگہ فرد آ جائے، تو غلطی کے لفظ، ورنہ None۔"""
        line = meaning.line
        if meaning.role is Role.UNIT and meaning.told not in self.units:
            return "اکائی صفر یا بے حد بڑے عدد سے نہیں بنتی"
        nodes = (meaning.asked,) if meaning.asked else self.facts[line]
        if meaning.role is not Role.DEFINITION and any(self.has_words(node) for node in nodes):
            return self.word_trouble(meaning)
        lines = self.closed if meaning.role in (Role.QUESTION, Role.ASK) else {**self.closed, **self.open}
        if meaning.asked and (why := self.no_worth(meaning)):
            return why
        if why := self.bad_sum(meaning, lines):
            return why
        return next(filter(None, (library.trouble(meaning) for library in self.speaking)), None)

    def bad_sum(self, meaning, lines):
        line = meaning.line
        found = self.bad(self.risks[line], lines)
        if found:
            risk, answer, because = found
            if risk.why == "قسم":
                return answer
            if risk.why == "عدد" and isinstance(risk.thing, Individual):
                return no_worth(risk.thing)
            because = f"سطر {numbers(because)} سے " if because else ""
            whole, thing = term_text(risk.whole) if risk.why != "عدد" else "", term_text(risk.thing)
            if risk.why == "عدد":
                return f"{thing} عدد نہیں، {because}وہ {term_text(answer)} ہے۔ حساب صرف عددوں کا ہوتا ہے"
            why = "" if tidy(risk.thing) == answer else f"، کیونکہ {because}{thing} = {term_text(answer)} ہے"
            return f"{whole} کا کوئی جواب نہیں{why}۔ {NEVER[risk.why]}"
        if meaning.role in (Role.CLAIM, Role.ASSUME):       # اس سطر سے اوپر کا کوئی حساب تو نہیں بگڑا
            above = [risk for at in lines if at != line for risk in self.risks.get(at, ())]
            above = [risk for risk in above + self.risks[line] if not isinstance(risk.thing, Individual)]     # وہ اوپر دیکھے گئے
            found = self.bad(above, {**lines, line: self.facts[line]})
        if found:
            risk, answer, _ = found
            if risk.why == "قسم":
                return answer if risk.line == line else f"اس سے سطر {risk.line} کا حساب نہیں رہتا: {answer}"
            whole, thing = text(risk.whole) if counts(risk.whole) and isinstance(risk.whole, Holds) else term_text(risk.whole), term_text(risk.thing)
            if risk.why == "عدد":
                return (f"اس سے {thing} عدد نہیں رہتا، {term_text(answer)} بن جاتا ہے، مگر سطر {risk.line} میں {whole} ہے۔ "
                        "حساب صرف عددوں کا ہوتا ہے")
            return f"اس سے {thing} = {term_text(answer)} ہو جاتا ہے، اور سطر {risk.line} میں {whole} ہے۔ {NEVER[risk.why]}"
        return None

    def bad(self, found, lines):
        """پہلا بگڑا ہوا حساب: (Risk، وہ چیز جو نکلی، جن سطروں سے نکلی)"""
        found = [risk for risk in found if risk.why != "قسم" or self.has_places]
        names = [part for risk in found for part, _ in inside(risk.thing) if risk.why == "قسم" and isinstance(part, NAMES)]
        things = dict.fromkeys((*(tidy(risk.thing) for risk in found if risk.why != "قسم"), *names))
        if not found:
            return None
        lightest = self.settled(lines, *things) if things else lambda thing: thing
        for risk in found:
            if risk.why == "قسم":
                if why := mixed(risk.whole, lightest):
                    return risk, why, []
                continue
            answer = lightest(risk.thing)
            if risk.broken(answer):
                proof = self.decide(lines, Same(tidy(risk.thing), answer)).proof
                return risk, answer, self.bases(proof.lines) if proof else []
        return None

    # قیمت کا سوال

    def no_worth(self, meaning):
        """«'زيد' ؟» پر غلطی، جب 'زيد' کا نہ ناپ لکھا ہو نہ جگہ۔"""
        asked = meaning.asked
        if not isinstance(asked, Individual) or size(asked, self.settled(self.closed, asked)) is not None:
            return None
        if about := next(filter(None, (library.about(tidy(asked)) for library in self.speaking)), None):
            return about
        return no_worth(asked)

    def answers(self, lines, asked):
        """asked کی وہ قیمتیں جو ان سطروں سے نکلتی ہیں۔ ایک، یا «س = 3 یا س = −3» سے دو۔ سطروں کے ساتھ کوئی بھی نہ
        چلے تو خالی فہرست، پتا نہ چلے تو None۔ یہ صرف تلاش ہے، ثبوت الگ بنتا ہے۔"""
        branch = self.gathered(lines, asked)
        if branch is None:
            return []
        answer = branch.lightest(asked)
        if is_number(answer, calc):
            return [answer]
        for fact in branch.gates:
            letter, found = None, []
            while isinstance(fact, Nand) and fact.right is not None:
                found.append(opposite(fact.left))
                fact = opposite(fact.right)
            for one in (*found, fact):
                match one:
                    case Same(Constant() | Variable() as left, right) if is_number(right, calc) and letter in (None, left):
                        letter = left
                    case _:
                        break
            else:
                each = [branch.lightest(replace(answer, letter, one.right)) for one in (*found, fact)]
                if letter and all(is_number(one, calc) for one in each):
                    return [one for one in dict.fromkeys(each) if not self.decide(lines, opposite(Same(asked, one))).proof]
        return None


def judge(source):
    """پوری عبارت لیتا ہے، Judged دیتا ہے۔ اگلا مرحلہ یہی بلائے گا۔"""
    elaborated = elaborate(source)
    court = Judge(elaborated)
    court.run()
    return Judged(court.verdicts, elaborated.names,
                  sorted(elaborated.errors + court.errors, key=lambda error: (error.line, error.piece)))


# ================================================================ دکھانا


def witness_letters(facts):
    """باتوں کی ہر مثالی چیز کے لیے ایک خالی حرف، جس ترتیب سے وہ آئیں۔"""
    found = list(dict.fromkeys(part for fact in facts for part, _ in inside(fact) if isinstance(part, Witness)))
    return dict(zip(found, spare_letters(*facts)))


def text(fact, named=None):
    """بات اردو میں، گنتیوں کی جگہ حرف اور NAND کی جگہ «اگر … تو …» کے ساتھ۔ جو گیٹ أوْ سے بنا اس میں «… یا …»۔
    named: مثالی چیزوں کے حرف، پورے ثبوت میں ایک جیسے رہیں اس لیے باہر سے آتے ہیں۔"""
    named = witness_letters([fact]) if named is None else named
    fact = change(fact, lambda part, _: named.get(part) if isinstance(part, Witness) else None)
    letters = list(islice(spare_letters(fact, *named.values()), 1 + max(depth for _, depth in inside(fact))))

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
                               if isinstance(part, Holds) and part.name is not LESS and not part.name.builtin))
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


def proof_rows(proof):
    """ثبوت کے قدم: (بات، دلیل)۔ «ہر» والی سطر اور اس کا ایک چیز پر لگنا ایک ہی قدم میں آتا ہے۔
    لائبریری کے چھپے قدم اس قدم کی دلیل میں سمٹ جاتے ہیں جس کے کام آئے۔"""
    steps = proof.steps
    named = witness_letters([step.fact for step in steps])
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
        uses = sorted(shown(step))
        return f"{step.rule.value}، قدم {numbers(uses)}" if uses else step.rule.value

    rows = []
    for at, step in enumerate(steps):
        if at not in hidden:
            number[at] = len(rows) + 1
            rows.append((text(step.fact, named), why(step)))
    return rows


def rows_of(proof):
    """ثبوت کی سطریں، نمبر کے ساتھ"""
    return [f"{at}. {fact} ({why})" for at, (fact, why) in enumerate(proof_rows(proof), 1)]


def describe(verdict):
    rows = [f"سطر {verdict.line}، {verdict.role.value}" + (f": {verdict.answer.value}" if verdict.answer else "")]
    if verdict.answer and verdict.modality:
        rows[0] += f"، {SHOWN[verdict.modality]}"
    if verdict.answer:
        rows += [f"  {text(fact)}" for fact in verdict.facts]
    rows += [f"  {note}" for note in verdict.notes]
    if verdict.figure:
        rows.append(f"  {verdict.figure}")
    if verdict.proof:
        rows += [f"  {row}" for row in rows_of(verdict.proof)]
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
