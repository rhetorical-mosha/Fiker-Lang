"""فکر لینگ کا Evaluator

حساب کرتا ہے اور Kernel کو اس کا جواب دیتا ہے۔ یوں حساب والی بات کا بھی پورا فیصلہ ہو جاتا ہے، غلط حساب پکڑا
جاتا ہے، اور «2 + 3 ؟» جیسے سوال پر قیمت ملتی ہے۔ عدد ہمیشہ پورا رہتا ہے: 10 ÷ 3 کا جواب 10/3 ہے۔

    python3 evaluator.py            خود سطریں لکھ کر آزمائیں
    python3 evaluator.py فائل.txt   پوری فائل پڑھیں

kernel.py اور اس سے پہلے کی فائلیں اسی فولڈر میں ہوں، یا ساتھ والے اپنے اپنے فولڈروں میں۔
"""

import importlib.util
import re
import sys
from dataclasses import dataclass, field, replace as updated
from fractions import Fraction
from functools import lru_cache
from itertools import islice, product
from math import floor, gcd, isqrt, lcm
from pathlib import Path

for _name in ("kernel", "Kernel"):
    sys.path.append(str(Path(__file__).resolve().parent.parent / _name))

from kernel import decide as prove
from kernel import (COUNTED, LIMITS, Answer, Branch, Clash, Finding, Given, Judge, Library, Rule, Search, Tired, all_true,
                    change, check, count_in, counts, inside, is_number, main, nameless, numbers, put, related, replace,
                    small_world, spare_letters, text, two_numbers, value, variables, whole)
from resolver import Job
from elaborator import ForAll, Holds, Nand, Role, Same, elaborate, less, opposite, _term as term_text, _together as together
from parser import Arithmetic, Constant, Individual, Listed, Negative, Number, Pi, Root, Variable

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
            return power(one_number(count(base)), int(digits))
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

CLUE = "اشارہ"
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


# ---------------------------------------------------------------- لائبریری جوڑنا
#
# لائبریری ایک الگ Python فائل ہے جس میں یہ پہلی تین چیزیں ہوں، باقی ہوں تو اچھا ہے:
#
#   LIBRARY = "الجبرا"                  اس کا نام
#   LAWS = {"نام": "س + ص = ص + س"}     اس کے قانون، فکر لینگ میں لکھے ہوئے
#   help(book, known, goal)             اپنے قدم book میں لکھتی ہے (kernel.py کی کلاس Book) اور ان کے نمبر دیتی ہے
#   reason(facts, every)                بات طے نہ ہو تو وجہ کے لفظ
#   WORDS = {"بعد": 3}                  اس کے اپنے لفظ، ہر ایک کے فریقوں کی تعداد کے ساتھ
#   begin(court, library, names)        لفظ لانے والی لائبریری ہر پروگرام کے لیے نئے سرے سے شروع ہوتی ہے۔ یہ وہ چیز دیتی
#                                       ہے جس میں name، laws، help اور reason ہوں، اور یہ تین بھی:
#                                       trouble(meaning) سطر کے غلط ناپ کی وجہ، یا None
#                                       because(fact) بات غلط نکلی تو اصل ناپ کیا ہے، یا خالی
#                                       about(asked) جس چیز کی پوری قیمت نہ نکلے اس کی تقریبی قیمت کے لفظ، یا خالی
#
# فائل اسی فولڈر میں ہو یا ساتھ والے اپنے نام کے فولڈر میں، تو خود جڑ جاتی ہے۔ زبان اس پر بھروسا نہیں کرتی: قانون چند
# عددوں پر آزمائے جاتے ہیں، اور ہر قدم Kernel کی جانچ سے گزرتا ہے۔


class LibraryError(Exception):
    """لائبریری نہیں جڑی، ساتھ وجہ۔"""


def library_files(here=Path(__file__).resolve().parent):
    """لائبریری کی فائلیں: اسی فولڈر کی، اور ساتھ والے فولڈر کی وہ فائل جس کا نام فولڈر والا ہو۔"""
    beside = [folder / f"{folder.name.lower()}.py" for folder in sorted(here.parent.iterdir()) if folder != here]
    found = {}
    for path in (*sorted(here.glob("*.py")), *beside):
        try:
            if path.name not in found and path.is_file() and re.search(r"^LIBRARY = ", path.read_text(encoding="utf-8"), re.M):
                found[path.name] = path
        except (OSError, UnicodeDecodeError):       # ساتھ کی جو فائل یا فولڈر کھل نہ سکے وہ لائبریری نہیں
            continue
    return list(found.values())


@lru_cache(maxsize=None)
def load(path):
    """فائل سے جڑی ہوئی لائبریری۔ ایک فائل ایک ہی بار پڑھی جاتی ہے۔"""
    spec = importlib.util.spec_from_file_location(path.stem, path)
    module = importlib.util.module_from_spec(spec)
    try:
        spec.loader.exec_module(module)
    except Exception as error:
        raise LibraryError(f"{path.name} نہیں چلی ({type(error).__name__}: {error})") from error
    return attach(module)


def attach(module):
    """لائبریری کے قانون فکر لینگ سے پڑھ کر آزماتا ہے، اور Library دیتا ہے۔"""
    name = module.LIBRARY
    laws = {title: Given(name, title, law(name, title, text)) for title, text in module.LAWS.items()}
    return Library(name, laws, getattr(module, "help", None), getattr(module, "reason", lambda facts, every: ""),
                   getattr(module, "WORDS", {}), getattr(module, "begin", None))


@lru_cache(maxsize=None)
def words_in(path):
    """فائل کی لائبریری کے اپنے لفظ، فائل چلائے بغیر"""
    found = re.search(r"^WORDS = ({.*?^})", path.read_text(encoding="utf-8"), re.M | re.S)
    return dict(re.findall(r'"(\w+)": (\d+)', found[1])) if found else {}


SAMPLES = [calc(term) for term in (*map(Number, "2 0.5 −3 0 1 −1 7".split(), [None] * 7), Root(Number("2", None)))]


def law(library, title, text):
    """قانون کا مطلب، چند عددوں پر آزما کر۔ آزمائش ثبوت نہیں، صرف کھلی غلطی پکڑتی ہے۔"""
    bad = f"لائبریری «{library}» نہیں جڑی، اس کا قانون «{title}»"
    read = elaborate(text)
    if read.errors or len(read.lines) != 1 or read.lines[0].role is not Role.CLAIM:
        raise LibraryError(f"{bad} پڑھا نہیں گیا: {text}")
    fact = body = tidy(read.lines[0].gates[0])
    letters = 0
    while isinstance(body, ForAll):
        letters, body = letters + 1, body.body
    for things in product(SAMPLES[:8 if letters < 3 else 5 if letters < 5 else 3], repeat=letters):
        one = fact
        for thing in things:
            one = put(one.body, thing)
        if true(one) is False:
            raise LibraryError(f"{bad} {'، '.join(map(term_text, things))} پر غلط نکلتا ہے: {text}")
    return fact


def true(fact):
    """بغیر حرف والی بات سچ ہے یا نہیں۔ اس کا حساب نہ ہو سکے، جیسے 1 ÷ 0، تو None۔"""
    match fact:
        case Same(left, right):
            one, two = calc(left), calc(right)
            return None if one is None or two is None else one == two
        case Holds():
            return calc(fact) if counts(fact) else None
        case Nand(left, right):
            found = {true(part) for part in (left, right) if part is not None}
            return True if False in found else None if None in found else False
    return None


# ---------------------------------------------------------------- جج، حساب کے ساتھ


class Evaluator(Judge):
    """Kernel کا جج، جسے حساب بھی آتا ہے۔ فیصلے اور ثبوت کے قدم وہی چھ قاعدوں والے ہیں، ساتھ ایک قدم «حساب» کا ہے۔"""

    calc = staticmethod(calc)
    tidy = staticmethod(tidy)

    def __init__(self, elaborated, libraries=None):
        super().__init__(elaborated)
        self.values = []
        self.given, self.unattached = libraries, []     # None: ملنے والی سب لائبریریاں، ضرورت پڑنے پر
        sides = [[part for part, _ in inside(node)] for meaning in self.lines for node in (*meaning.gates, *filter(None, (meaning.asked,)))]
        self.speaking = self.begin(elaborated.names, any(   # وہ لائبریریاں جن کے اپنے لفظ اس پروگرام میں آئے
            any(isinstance(part, Listed) for part in one) and any(isinstance(part, (Constant, Variable)) for part in one) for one in sides))
        self.meanings = self.sum_definitions()
        self.risks, self.has_places = {}, False         # has_places: پروگرام میں کہیں (3، 4) جیسی لکھائی ہے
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

    @property
    def libraries(self):
        """جڑی ہوئی لائبریریاں۔ پہلی بار تب پڑھی جاتی ہیں جب کوئی بات حرفوں والے حساب پر ٹھہرے۔"""
        if self.given is None:
            self.given = self.loaded(path for path in library_files() if not words_in(path))
        return [*self.speaking, *(library for library in self.given if not library.words)]

    def loaded(self, paths):
        found = []
        for path in paths:
            try:
                found.append(load(path))
            except LibraryError as error:
                self.unattached.append(str(error))
        return found

    def begin(self, names, places=False):
        """جس لائبریری کا کوئی لفظ پروگرام میں اتنے ہی فریقوں کے ساتھ آیا ہو، اور پروگرام نے اس کی اپنی تعریف نہ لکھی ہو، وہ شروع
        ہو جاتی ہے۔ places: نقطے کے ساتھ حرف ہے، جیسے (س، 4) = (3، 4)، اس کا حساب بھی وہی لائبریری جانتی ہے۔"""
        names = {name.text: name for name in names if name.job is Job.RELATION and not name.defined}

        def used(words):
            return any(text in words and names[text].sides == int(words[text]) for text in names) or bool(places and words)
        if not names and not places:
            return []
        libraries = (self.loaded(path for path in library_files() if used(words_in(path))) if self.given is None else
                     [library for library in self.given if used(library.words)])
        return [library.begin(self, library, {text: name for text, name in names.items() if text in library.words})
                for library in libraries]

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

    def judge(self, meaning):
        trouble = self.trouble(meaning) if meaning.line not in self.closed or self.names_in(meaning.line) else None
        if not trouble:
            return super().judge(meaning)
        self.drop(meaning, trouble)
        if meaning.role in (Role.ASSUME, Role.THEREFORE):
            self.after_broken_line()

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

    # ثبوت، ورنہ مثال

    def decide(self, lines, goal, limits=LIMITS, clashing=False):
        if self.speaking and self.speaks(lines if clashing else related(lines, goal), goal):
            found = prove(lines, goal, limits, clashing, calc, self.libraries)
            return Finding(sums=True) if found.world else found         # مثال بنانے والا لائبریری کے لفظوں کا مطلب نہیں جانتا
        found = super().decide(lines, goal, limits, clashing)
        return found if found.proof else self.by_example(lines, goal, clashing) or found

    def look(self, lines, goal, clashing=False):
        found = super().look(lines, goal, clashing)
        shown = self.example(lines if clashing else related(lines, goal), goal) if found.sums else None
        return Finding(world=shown[1]) if shown else found

    def example(self, lines, goal, strict=True):
        return None if self.speaks(lines, goal) else example(self.base(lines), goal, self.meanings, strict)

    def base(self, lines):
        """ثابت ہو چکے نتیجوں کے بغیر۔ وہ باقی سطروں سے نکلے ہیں، اس لیے مثال میں خود ہی سچ ہوتے ہیں۔"""
        return {line: facts for line, facts in lines.items() if line not in self.based}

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
        proof = super().decide({**near_lines, CLUE: clues}, goal, LIMITS[:1], clashing=True).proof
        if not proof:
            return None
        steps = [updated(step, rule=Rule.SUM, extra=None) if step.extra == CLUE and step.rule is Rule.LINE else step
                 for step in proof.steps]
        return Finding(check(lines, goal, steps, calc))

    # جو حساب ہو ہی نہیں سکتا

    def trouble(self, meaning):
        """صفر سے تقسیم ہو، منفی عدد کا جذر ہو، یا حساب میں عدد کی جگہ فرد آ جائے، تو غلطی کے لفظ، ورنہ None۔"""
        line = meaning.line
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

    # غلط بات کی وجہ، عددوں کے ساتھ

    def because(self, meaning, lines, proof):
        """بات غلط نکلی: کون سا حساب کتنا بنتا ہے۔ برابری کی بات نہ ہو تو خالی۔"""
        match meaning.gates[0]:
            case Same(left, right):
                lightest = self.settled(lines, tidy(left), tidy(right))
                return self.not_equal(left, right, lightest(left), lightest(right))
            case Nand(Same(left, right), None):
                answer = self.settled(lines, tidy(left), tidy(right))(left)
                if is_number(answer, calc):
                    left = right if is_number(tidy(left), calc) else left
                    return f"{self.name(left, answer)} {with_near(answer)} ہی ہے"
            case Holds() | Nand(Holds(), None) if why := next(filter(None, (
                    library.because(meaning.gates[0]) for library in self.speaking)), None):
                return why
            case (Holds() as node) | Nand(Holds() as node, None) if counts(node):
                lightest = self.settled(lines, *map(tidy, node.sides))
                return self.compared(*(node.sides[::-1] if node.turned else node.sides), lightest)
            case ForAll() as node if any(isinstance(part, Same) or counts(part) for part, _ in inside(node)):
                letters, body = [], node
                while isinstance(body, ForAll):
                    letters.append(body.variable.letter)
                    body = body.body
                for things in islice(chosen_things(tidy(node), proof), 3):
                    things = [Number("1", None) if isinstance(thing, Variable) else thing for thing in things]   # «ہر» پر ثابت تو 1 پر بھی
                    one = tidy(node)
                    for thing in things:
                        one = put(one.body, thing)
                    if len(things) == len(letters) and self.decide(lines, opposite(one)).proof:
                        chosen = "، ".join(f"{letter} = {term_text(thing)}" for letter, thing in zip(letters, things))
                        return f"اس کا مطلب ہے کہ ہر {'، '.join(letters)} کے لیے یہی ہو، مگر {chosen} پر یہ غلط ہے"
                return f"اس کا مطلب ہے کہ ہر {'، '.join(letters)} کے لیے یہی ہو، اور یہ نہیں ہو سکتا"
        return ""

    def not_equal(self, left, right, one, two):
        if not (is_number(one, calc) and is_number(two, calc)):
            return ""
        fixed = is_number(tidy(left), calc), is_number(tidy(right), calc)
        if all(fixed):
            return f"{term_text(one)} اور {term_text(two)} ایک {'جگہ' if isinstance(one, Listed) else 'عدد'} نہیں"
        if fixed[0]:
            left, right, one, two = right, left, two, one
        if any(fixed):
            return f"{self.name(left, one)} {with_near(one)} ہے، {term_text(two)} نہیں"
        return f"{self.name(left, one)} {with_near(one)} ہے اور {self.name(right, two)} {with_near(two)}"

    def compared(self, left, right, lightest):
        """2 + 3 < 4 پر: «2 + 3 کا جواب 5 ہے اور 5، 4 سے بڑا ہے»"""
        one, two = lightest(left), lightest(right)
        if not (is_number(one, calc) and is_number(two, calc)):
            return ""
        said = [f"{self.name(side, answer)} {with_near(answer)} ہے" for side, answer in ((left, one), (right, two)) if tidy(side) != answer]
        how = "کے برابر" if one == two else "سے چھوٹا" if calc(less(one, two)) else "سے بڑا"
        return " اور ".join(filter(None, ("، ".join(said), f"{term_text(one)}، {term_text(two)} {how} ہے")))

    @staticmethod
    def name(term, answer):
        return f"{term_text(term)} {'کی جگہ' if isinstance(answer, Listed) and isinstance(term, Individual) else 'کی قیمت' if isinstance(term, NAMES) else 'کا جواب'}"

    def against(self, meaning, proof):
        because = self.because(meaning, self.closed, proof)
        if not because:
            return super().against(meaning, proof)
        lines = self.bases(proof.lines)
        hint = "۔ کسی ایک نامعلوم کی بات ہو تو شروع میں فرضٌ لکھیں" if isinstance(meaning.gates[0], ForAll) else ""
        return f"حساب غلط ہے: {f'سطر {numbers(lines)} سے ' if lines else ''}{because}{hint}"

    def therefore(self, meaning):
        self.now = meaning
        return super().therefore(meaning)

    def why_not(self, line, fact, above, found):
        answer, notes, against = super().why_not(line, fact, above, found)
        because = self.because(self.now, above, against) if against else ""
        return answer, (because,) if because else notes, against

    def question(self, meaning):
        found = super().question(meaning)
        if found.answer is Answer.LATER and (idle := self.idle()):
            whole_book, self.closed = self.closed, {line: facts for line, facts in self.closed.items() if line not in idle}
            found, self.closed = super().question(meaning), whole_book
        if found.answer is Answer.NO and (because := self.because(meaning, self.closed, found.proof)):
            return updated(found, notes=(because, *found.notes))
        if found.answer is Answer.UNKNOWN and (missing := self.missing(meaning)) and not self.hints(
                meaning.line, *self.facts[meaning.line], self.closed):
            return updated(found, notes=missing + self.dropped_above(meaning.line))
        if found.answer is Answer.LATER:
            return updated(found, notes=found.notes + self.dropped_above(meaning.line))
        return found

    def idle(self):
        """وہ سطریں جو بغیر کسی اور سطر کے ثابت ہیں، جیسے س + ص = ص + س۔ ان سے کوئی نئی خبر نہیں ملتی، اس لیے جواب نہیں روکتیں۔"""
        return {line for line, facts in self.closed.items() if any(counts(part) for fact in facts for part, _ in inside(fact))
                and all(self.decide({}, fact).proof for fact in facts)}

    # قیمت نہ ملے تو وجہ

    def missing(self, meaning):
        """جن کانسٹنٹ کی قیمت معلوم نہیں، ان کی خبر۔"""
        nodes = [meaning.asked] if meaning.asked else [
            node for fact in self.facts[meaning.line] for node, _ in inside(unfold(fact, self.meanings))
            if isinstance(node, Same) and any(isinstance(part, (*COUNTED, Number)) for part, _ in inside(node))]
        letters = self.unknown(nodes)
        if not letters:
            return ()
        opened = self.settled({**self.closed, **self.open}, *letters)
        return tuple(
            f"{letter.letter} کی قیمت صرف فرضٌ میں ہے، سوال کا جواب فرض سے نہیں دیا جاتا" if is_number(opened(letter), calc)
            else f"{letter.letter} عدد نہیں، {term_text(opened(letter))} ہے" if isinstance(opened(letter), Individual)
            else f"{letter.letter} کی ایک قیمت طے نہیں، {' یا '.join(map(term_text, both))} ہے" if (both := self.answers(self.closed, letter))
            else f"{letter.letter} کی قیمت معلوم نہیں۔ اوپر لکھیں، جیسے {letter.letter} = 5" for letter in letters)

    def unknown(self, nodes):
        """وہ کانسٹنٹ جن کی قیمت لکھنے سے nodes کی قیمت نکل آئے۔ ا = ب + 1 ہو تو ا کے لیے ب چاہیے۔"""
        def constants(node):
            return list(dict.fromkeys(part for part, _ in inside(node) if isinstance(part, Constant)))
        first = list(dict.fromkeys(letter for node in nodes for letter in constants(node)))
        if not first:
            return []
        equal = [(one, other) for fact, *_ in self.closed.values() if isinstance(fact, Same)
                 for one, other in ((fact.left, fact.right), (fact.right, fact.left))]
        waiting, seen, found = list(first), set(), []
        while waiting:
            letter = waiting.pop(0)
            if letter in seen:
                continue
            seen.add(letter)
            if is_number(self.settled(self.closed, letter)(letter), calc):
                continue
            behind = [part for one, other in equal if one == letter and letter not in constants(other) for part in constants(other)]
            if behind:
                waiting = behind + waiting
            else:
                found.append(letter)
        return found or [letter for letter in first if not is_number(self.settled(self.closed, letter)(letter), calc)]

    def later(self, line, fact, above):
        """طے نہ ہونے کی وجہ۔ وہ حساب اسی سطر کا ہے یا اوپر کی کسی سطر کا۔"""
        facts = {line: (fact,), **self.base(related(above, fact))}
        if self.speaks(facts) and (why := next(filter(None, (
                library.reason([fact for facts in facts.values() for fact in facts], not whole_fact(fact))
                for library in self.speaking)), None)):
            return why,
        sums = [(at, part) for at, facts in facts.items() for one in facts
                for part, _ in inside(count_in(unfold(one, self.meanings), calc)) if counts(part)]
        letters = dict.fromkeys(part.letter for _, one in sums for part, _ in inside(one)
                                if whole(one) and isinstance(part, (Constant, Variable)))
        if letters or any(not whole(part) for _, part in sums):
            asked = f"{' اور '.join(letters)} کی قیمت معلوم ہوئے بغیر یہ حساب طے نہیں ہوا" if letters else "یہ حساب ہر عدد کے بارے میں ہے"
            if self.unattached and not self.libraries:
                return f"{asked}۔ {self.unattached[0]}",
            if not self.libraries:
                return f"{asked}۔ اس کے لیے الجبرا کی لائبریری چاہیے: algebra.py کو باقی فائلوں کے ساتھ رکھیں",
            return f"{asked}۔ {self.reason(facts, not whole_fact(fact)) or 'لائبریری بھی اسے طے نہیں کر سکی'}",
        for at, part in sums:
            where = "یہ حساب" if at == line else f"سطر {at} کا حساب"
            if nested(part):
                return f"{where} جذر کے اندر جذر کا ہے، یہ ابھی نہیں نکلتا",
            if any(isinstance(one, Pi) for one, _ in inside(part)):
                return f"{where} π والے جوڑ سے تقسیم یا اس کے جذر کا ہے، جیسے 1 ÷ (1 + π)، یہ ابھی نہیں نکلتا",
            if calc(part) is not None:
                continue
            return f"{where} بہت بڑے عدد تک جاتا ہے۔ {LONGEST} سے زیادہ ہندسوں کا حساب نہیں ہوتا",
        return "حساب کی وجہ سے نہ یہ بات ثابت ہوئی نہ اس کا الٹ",

    def reason(self, facts, every=False):
        """لائبریری سے پوچھنا کہ ان باتوں سے بات طے کیوں نہ ہوئی۔ اسے بھی پتا نہ ہو تو خالی۔"""
        said = [opened(one) for facts in facts.values() for one in facts]
        return next(filter(None, (library.reason(said, every) for library in self.libraries)), "")

    # قیمت کا سوال

    def no_worth(self, meaning):
        """«'زيد' ؟» پر غلطی، جب 'زيد' کا نہ ناپ لکھا ہو نہ جگہ۔"""
        asked = meaning.asked
        if not isinstance(asked, Individual) or size(asked, self.settled(self.closed, asked)) is not None:
            return None
        if about := next(filter(None, (library.about(tidy(asked)) for library in self.speaking)), None):
            return about
        return no_worth(asked)

    def ask(self, meaning):
        """قیمت کا سوال۔ «س ؟» میں س وہی نامعلوم ہے جو فرضٌ میں ہے، اس لیے جواب کھلے ثبوت سے آتا ہے، اور إذنْ کی طرح
        اس کے بعد والا فرضٌ نیا ثبوت شروع کرتا ہے۔ کانسٹنٹ کی قیمت فرض سے نہیں بتائی جاتی۔"""
        line, asked, lines = meaning.line, tidy(meaning.asked), self.closed
        if variables(asked):
            self.concluded, lines = True, {**self.closed, **self.open}
        answers = self.answers(lines, asked)
        if answers == [] and variables(asked):
            return self.no_number(meaning, asked)
        if answers:
            fact = Same(asked, answers[-1])
            for answer in reversed(answers[:-1]):
                fact = Nand(opposite(Same(asked, answer)), opposite(fact), either=True)
            proof = self.decide(lines, fact).proof
            if proof:
                about = " یا ".join(near(answer) or term_text(answer) for answer in answers) if any(map(near, answers)) else None
                self.values.append(Value(line, term_text(meaning.asked), exact(answers[0]) if len(answers) == 1 else None,
                                         " یا ".join(map(term_text, answers)), about))
                return updated(self.verdict(meaning, answer=Answer.FOUND, proof=proof,
                                            notes=(f"تقریباً {about}",) if about else ()), facts=(fact,))
        if found := self.squeezed(lines, asked):
            low, high, fact, proof = found
            about = near_between(low, high)
            self.values.append(Value(line, term_text(meaning.asked), None, f"{term_text(low)} اور {term_text(high)} کے بیچ", about))
            return updated(self.verdict(meaning, answer=Answer.FOUND, proof=proof, notes=(
                f"تقریباً {about}۔ اس کی پوری قیمت نہیں لکھی جا سکتی، یہ ان دو عددوں کے بیچ ہے",)), facts=(fact,))
        return self.verdict(meaning, **self.no_value(line, asked, meaning))

    def squeezed(self, lines, asked):
        """پوری قیمت نہ نکلے مگر معلوم ہو کہ asked دو بہت قریب عددوں کے بیچ ہے، جیسے sin 20، تو (نیچے، اوپر، بات، ثبوت)، ورنہ None۔"""
        branch = self.gathered(lines, asked) if self.speaking else None
        answer = branch and branch.lightest(asked)
        lows = [fact.sides[0] for fact in branch.known if isinstance(fact, Holds) and counts(fact) and fact.sides[1] == answer] if branch else ()
        highs = [fact.sides[1] for fact in branch.known if isinstance(fact, Holds) and counts(fact) and fact.sides[0] == answer] if branch else ()
        for low, high in product(lows, highs):
            if near_between(low, high):
                fact = opposite(Nand(less(low, asked), less(asked, high)))
                proof = self.decide(lines, fact).proof
                return proof and (low, high, fact, proof)
        return None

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

    def no_number(self, meaning, asked):
        """فرض پر پورا اترنے والا کوئی عدد نہیں، اور اس کا ثبوت۔"""
        line, together = meaning.line, None
        for fact, in reversed(self.assumed.values()):
            together = fact if together is None else opposite(Nand(fact, together))
        proof = together and self.decide(self.closed, opposite(together)).proof
        if not proof:
            return self.verdict(meaning, answer=Answer.LATER, notes=self.later(line, Same(asked, asked), {**self.closed, **self.open}))
        self.values.append(Value(line, term_text(meaning.asked), None, NO_NUMBER, None))
        return updated(self.verdict(meaning, answer=Answer.FOUND, proof=proof,
                                    notes=("جو فرض کیا وہ کسی عدد پر سچ نہیں",)), facts=(opposite(together),))

    def no_value(self, line, asked, meaning):
        free = variables(asked)
        if free and not any(set(free) & set(variables(fact)) for facts in self.open.values() for fact in facts):
            letter = free[0].letter
            return {"answer": Answer.UNKNOWN,
                    "notes": (f"{letter} کے بارے میں اوپر کوئی فرضٌ نہیں۔ پہلے لکھیں، جیسے فرضٌ {letter} + 3 = 7",
                              *self.dropped_above(line))}
        if free:
            above = {**self.closed, **self.open}
            two = self.two_values(above, asked)
            if two is not None:
                like = f"، {' بھی ہو سکتی ہے اور '.join(map(term_text, two))} بھی" if two else ""
                facts = self.base(related(above, Same(asked, asked)))
                alone = {letter for one in facts.values() for fact in one for letter in variables(fact)} == set(free)
                equation = alone and any(isinstance(fact, Same) and variables(fact) for one in facts.values() for fact in one)
                why = self.reason(facts) if equation else ""        # مساوات کی سب قیمتیں نکل سکتی تھیں، نہ نکلیں تو کیوں
                return {"answer": Answer.UNKNOWN,
                        "notes": (f"{term_text(asked)} کی ایک قیمت طے نہیں ہوتی{like}",
                                  *([f"سب قیمتیں ابھی نہیں نکلیں۔ {why}"] if why else ()), *self.dropped_above(line))}
            return {"answer": Answer.LATER, "notes": self.later(line, Same(asked, asked), above) + self.dropped_above(line)}
        below = {m.line: self.facts[m.line] for m in self.lines if m.role is Role.CLAIM and m.line > line}
        answer = self.settled({**self.closed, **below}, asked)(asked)
        needed = is_number(answer, calc) and self.needed(self.closed, below, Same(asked, answer))
        if needed:
            return {"answer": Answer.UNKNOWN,
                    "notes": (f"یہ قیمت سطر {numbers(needed)} سے نکلتی ہے، مگر وہ نیچے ہے۔ اسے اس سطر سے اوپر لکھیں",)}
        missing = self.missing(meaning)
        if missing and self.can_vary(asked):
            return {"answer": Answer.UNKNOWN, "notes": missing + self.dropped_above(line)}
        return {"answer": Answer.LATER,
                "notes": self.later(line, Same(asked, asked), self.closed) + self.dropped_above(line)}

    def two_values(self, lines, asked):
        """دو الگ قیمتیں جن میں سے ہر ایک کے ساتھ سب سطریں سچ رہتی ہیں۔ ایک قیمت طے نہ ہو مگر وہ عدد بھی نہ ہوں تو خالی،
        پتا نہ چلے تو None۔"""
        first = self.example(lines, Nand(Same(asked, asked), None))
        if not first or not is_number(one := world_value(asked, first[1]), calc):
            return () if first else None
        second = self.example(lines, Same(asked, one))
        if not second or not is_number(two := world_value(asked, second[1]), calc):
            return () if second else None
        return one, two

    def can_vary(self, asked):
        """اوپر کی سطروں سے asked کی ایک قیمت طے نہیں ہوتی: وہ ایک مثال میں کچھ ہے اور دوسری میں کچھ اور۔"""
        above = {part for facts in self.closed.values() for fact in facts for part, _ in inside(fact)}
        lines = self.closed
        if not above.intersection(self.unknown([asked])):   # جس حرف کا اوپر ذکر ہی نہیں اسے «ہر» والی باتیں نہیں روکتیں
            lines = {line: facts for line, facts in lines.items() if all(whole_fact(fact) for fact in facts)}
        first = self.example(lines, Nand(Same(asked, asked), None))
        one = first and world_value(asked, first[1])
        return bool(first) and (not is_number(one, calc) or bool(self.example(lines, Same(asked, one))))


def nested(term):
    """جذر کے اندر ایسا عدد ہے جس میں خود جذر رہ جاتا ہے، جیسے √(1 + √2)"""
    return any(isinstance(part, Root) and exact(part.value) is None and calc(part.value) for part, _ in inside(term))


def chosen_things(fact, proof):
    """ثبوت میں «ہر» والی بات جن چیزوں پر رکھی گئی، جیسے س کی جگہ 0"""
    if not isinstance(fact, ForAll):
        yield ()
        return
    for step in proof.steps:
        if step.rule is Rule.ONE and proof.steps[step.uses[0]].fact == fact:
            for rest in chosen_things(step.fact, proof):
                yield step.extra, *rest


def evaluate(source, libraries=None):
    """پوری عبارت لیتا ہے، Evaluated دیتا ہے۔ اگلا مرحلہ یہی بلائے گا۔
    libraries: Library کی فہرست۔ نہ دی جائے تو جو لائبریریاں ساتھ رکھی ہوں وہ خود جڑ جاتی ہیں۔"""
    elaborated = elaborate(source)
    court = Evaluator(elaborated, libraries)
    court.run()
    return Evaluated(court.verdicts, elaborated.names,
                     sorted(elaborated.errors + court.errors, key=lambda error: (error.line, error.piece)), court.values)


if __name__ == "__main__":
    main(evaluate)
