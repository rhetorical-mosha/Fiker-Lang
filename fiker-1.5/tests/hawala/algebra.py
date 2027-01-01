"""فکر لینگ کی الجبرا لائبریری

زبان سے الگ فائل ہے۔ اسے evaluator.py کے ساتھ اسی فولڈر میں رکھیں، یا ساتھ والے algebra فولڈر میں، تو خود جڑ جاتی ہے۔

یہ خود کوئی فیصلہ نہیں سناتی۔ زبان پوچھتی ہے کہ «ان باتوں سے اور کیا نکلتا ہے؟»، یہ ثبوت کے قدم لکھ کر دیتی ہے، اور زبان
ہر قدم جانچ کر مانتی ہے۔ ہر قدم زبان کے چھ قاعدوں میں سے ایک ہے، یا عددوں کا حساب، یا نیچے LAWS کا کوئی قانون۔

    پہلا حصہ    سادہ شکل: ہر جملے کی ایک ہی پکی شکل، تاکہ دو جملے ملائے جا سکیں
    دوسرا حصہ   مساوات حل کرنا
    تیسرا حصہ   چھوٹا بڑا
    چوتھا حصہ   زبان سے بات چیت: help اور reason
"""

import sys
from itertools import combinations_with_replacement
from pathlib import Path

for _name in ("kernel", "Kernel"):
    sys.path.append(str(Path(__file__).resolve().parent.parent / _name))

from kernel import Witness, by_sum, counts, inside, is_number, replace
from elaborator import Holds, Nand, Same, less, opposite, _term as term_text
from parser import Arithmetic, Constant, Individual, Negative, Number, Root, Variable

LIBRARY = "الجبرا"

LAWS = {
    "جمع کی ترتیب": "س + ص = ص + س",
    "جمع کے بریکٹ": "(س + ص) + ع = س + (ص + ع)",
    "صفر جمع": "س + 0 = س",
    "گھٹانا": "س − ص = س + ص × (−1)",
    "نشان بدلنا": "−س = س × (−1)",
    "ضرب کی ترتیب": "س × ص = ص × س",
    "ضرب کے بریکٹ": "(س × ص) × ع = س × (ص × ع)",
    "ایک سے ضرب": "س × 1 = س",
    "صفر سے ضرب": "س × 0 = 0",
    "بریکٹ کھولنا": "س × (ص + ع) = س × ص + س × ع",
    "بانٹنا": "إنْ لا ص = 0 فَ س ÷ ص = س × (1 ÷ ص)",
    "بانٹ کر ضرب": "إنْ لا ص = 0 فَ (1 ÷ ص) × ص = 1",
    "مربع": "س^2 = س × س",
    **{f"قوت {n}": f"س^{n} = س^{n - 1} × س" for n in range(3, 11)},
    "جذر کا مربع": "إنْ لا س < 0 فَ (√س)^2 = س",
    "صفر والی ضرب": "إنْ س × ص = 0 فَ س = 0 أوْ ص = 0",
    "مربع منفی نہیں": "إنْ س × ص < 0 فَ لا س = ص",
    "جذر منفی نہیں": "إنْ لا س < 0 فَ لا √س < 0",
    "ایک طرف کا چھوٹا": "إنْ س < ص فَ لا ص < س",
    "چھوٹے سے چھوٹا": "إنْ لا ص < س وَ ص < ع فَ س < ع",
    "تین میں سے ایک": "إنْ لا س < ص وَ لا ص < س فَ س = ص",
    "چھوٹے میں جمع": "إنْ س < ص فَ س + ع < ص + ع",
    "چھوٹے کو ضرب": "إنْ 0 < ع وَ س < ص فَ س × ع < ص × ع",
}

LETTERS = Constant, Variable
MOST_ROWS = 300                         # چھوٹے بڑے کی اس سے زیادہ باتیں بن جائیں تو کوشش چھوڑ دی جاتی ہے
MOST_PAIRED = 6                         # اتنی باتوں کو آپس میں ضرب دے کر بھی دیکھا جاتا ہے


def digit(text):
    return Number(text, None)


ZERO, ONE, MINUS, TWO = map(digit, ("0", "1", "−1", "2"))


def plus(one, two):
    return Arithmetic("+", one, two)


def minus(one, two):
    return Arithmetic("−", one, two)


def times(one, two):
    return Arithmetic("×", one, two)


def over(one, two):
    return Arithmetic("÷", one, two)


def squared(one):
    return Arithmetic("^", one, TWO)


class Stuck(Exception):
    """یہ بات لائبریری کے بس کی نہیں۔"""


def letters_of(node):
    """بات کے حرف، ہر ایک ایک بار"""
    return list(dict.fromkeys(part for part, _ in inside(node) if isinstance(part, LETTERS)))


def below_letter(terms):
    """ان میں کہیں کسی حرف سے بانٹا گیا ہے"""
    return any(isinstance(part, Arithmetic) and part.sign == "÷" and letters_of(part.right) for term in terms for part, _ in inside(term))


# ================================================================ پہلا حصہ: سادہ شکل
#
# ہر جملہ ایک ہی پکی شکل میں آتا ہے: ٹکڑا + (ٹکڑا + (... + 0))۔ ہر ٹکڑا «حرف × (حرف × (... × 1)) × عدد» ہے، حرف اور ٹکڑے
# ایک طے ترتیب میں۔ دو جملوں کی پکی شکل ایک نکلے تو وہ ہر عدد پر برابر ہیں۔ یہ شکل صرف اندر استعمال ہوتی ہے، دکھائی نہیں جاتی۔


class Line:
    """برابریوں کی زنجیر: first = ... = now، at اس کا قدم ہے۔"""

    def __init__(self, book, first):
        self.book, self.first, self.now, self.at = book, first, first, None

    def to(self, now, why):
        """why والی برابری لگا کر اگلی شکل"""
        if now == self.now:
            return self
        fact = Same(self.first, now)
        if self.at is None and self.book[why] == fact:
            self.at = why
        else:
            self.at = self.book.equal(why, self.end()[1], fact)
        self.now = now
        return self

    def end(self):
        return self.now, self.book.same(self.first) if self.at is None else self.at


def order(atom):
    if any(isinstance(part, Witness) for part, _ in inside(atom)):     # «بعض» کی مثالی چیز کا لکھا ہوا نام نہیں
        return True, repr(atom)
    return not isinstance(atom, LETTERS), term_text(atom)


def atoms(product):
    """«س × (ص × 1)» سے (س، ص)"""
    found = []
    while product != ONE:
        found.append(product.left)
        product = product.right
    return tuple(found)


def rank(product):
    """بڑی قوت والا ٹکڑا پہلے"""
    found = atoms(product)
    return -len(found), tuple(map(order, found))


def pieces(total):
    """پکی شکل سے {حرفوں کی ضرب: عدد}"""
    found = {}
    while total != ZERO:
        found[total.left.left] = total.left.right
        total = total.right
    return found


def pretty(total):
    """پکی شکل سے پڑھنے والی شکل، جیسے س² + 5 × س − 6"""
    whole = None
    for product, number in pieces(total).items():
        found, negative = atoms(product), isinstance(number, Number) and number.digits.startswith("−")
        size = digit(number.digits[1:]) if negative else number
        term = None if found and size == ONE else size
        for atom in dict.fromkeys(found):
            power = found.count(atom)
            atom = atom if power == 1 else Arithmetic("^", atom, digit(str(power)))
            term = atom if term is None else times(term, atom)
        if whole is not None:
            whole = (minus if negative else plus)(whole, term)
        elif negative:                              # −3، −س یا −3 × س
            whole = number if not found else Negative(term) if size == ONE else replace(term, size, number)
        else:
            whole = term
    return whole or ZERO


class Algebra:
    """ایک بار کی مدد: book ثبوت کی کاپی ہے، known اب تک کی باتیں، ہر ایک اپنے قدم کے ساتھ۔"""

    def __init__(self, book, known):
        self.book, self.known, self.calc = book, known, book.calc
        self.law, self.memo, self.asked = book.law, {}, {}

    # عددوں کا حساب

    def number(self, term):
        answer = self.calc(term)
        if answer is None:
            raise Stuck
        return answer

    def sign(self, number):
        """−1، 0 یا 1"""
        return 0 if number == ZERO else -1 if self.calc(less(number, ZERO)) else 1

    # کس کا صفر نہ ہونا یا منفی نہ ہونا معلوم ہے

    def not_zero(self, term):
        """«term = 0 نہیں» کا قدم، نہ ملے تو None"""
        if is_number(term, self.calc):
            return self.book.sum(opposite(Same(term, ZERO))) if term != ZERO else None
        for fact in (opposite(Same(term, ZERO)), opposite(Same(ZERO, term))):
            if fact in self.known:
                if fact.left.left == term:
                    return self.known[fact]
                supposed = self.book.suppose(Same(term, ZERO))
                turned = self.book.equal(supposed, self.book.same(term), Same(ZERO, term))
                return self.book.absurd(supposed, turned, self.known[fact])
        for fact in (less(ZERO, term), less(term, ZERO)):
            at = self.sure(fact)
            if at is not None:
                supposed = self.book.suppose(Same(term, ZERO))
                wrong = self.book.equal(supposed, at, less(ZERO, ZERO))
                return self.book.absurd(supposed, wrong, self.book.sum(opposite(less(ZERO, ZERO))))
        return None

    def not_negative(self, term):
        """«term < 0 نہیں» کا قدم، نہ ملے تو None"""
        return self.sure(opposite(less(term, ZERO)))

    def positive(self, term):
        """«0 < term» کا قدم، نہ ملے تو None"""
        return self.sure(less(ZERO, term))

    def sure(self, fact):
        """چھوٹے بڑے کی بات کا قدم: معلوم ہو، حساب سے ہو، یا معلوم باتوں سے نکلے، جیسے س > 2 سے س > 0"""
        if fact in self.known:
            return self.known[fact]
        if not letters_of(fact):
            return self.book.sum(fact) if by_sum(self.calc, fact) else None
        clues = any(isinstance(part, Holds) and counts(part) for one in self.known for part, _ in inside(one)) or any(
            isinstance(part, Arithmetic) and part.sign == "^" for part, _ in inside(fact))      # مربع منفی نہیں ہوتا، یہ بتائے بغیر معلوم ہے
        if fact not in self.asked and clues:
            memo, self.asked[fact] = dict(self.memo), None      # ڈھونڈتے ہوئے یہی بات پھر پوچھی جائے تو «معلوم نہیں»
            try:
                self.asked[fact] = self.compare(fact)
            except Stuck:
                pass
            self.memo = memo
        return self.asked.get(fact)

    # پکی شکل

    def normal(self, term):
        """(پکی شکل، «term = پکی شکل» کا قدم)"""
        saved = self.book.plain
        if term not in self.memo:
            if ("سادہ", term) not in saved:
                found = self.make_normal(term)
                if self.book.search.needs[found[1]] or any(
                        isinstance(part, Root) or isinstance(part, Arithmetic) and part.sign == "÷" for part, _ in inside(term)):
                    self.memo[term] = found         # صرف ان باتوں کے ہوتے ہوئے ٹھیک ہے
                    return found
                saved["سادہ", term] = found
            self.memo[term] = saved["سادہ", term]
        return self.memo[term]

    def make_normal(self, term):
        line, answer = Line(self.book, term), self.calc(term)
        if answer is not None:
            if answer != term:
                line.to(answer, self.book.sum(Same(term, answer)))
            if answer == ZERO:
                return line.end()
            one = times(ONE, answer)
            line.to(times(answer, ONE), self.law("ایک سے ضرب", answer)).to(one, self.law("ضرب کی ترتیب", answer, ONE))
            return line.to(plus(one, ZERO), self.law("صفر جمع", one)).end()
        match term:
            case Arithmetic("+", left, right):
                return self.joined(line, self.add, left, right)
            case Arithmetic("−", left, right):
                turned = times(right, MINUS)
                line.to(plus(left, turned), self.law("گھٹانا", left, right))
                return self.joined(line, self.add, left, turned)
            case Negative(inner):
                line.to(times(inner, MINUS), self.law("نشان بدلنا", inner))
                return self.joined(line, self.multiply, inner, MINUS)
            case Arithmetic("×", left, right):
                return self.joined(line, self.multiply, left, right)
            case Arithmetic("^", base, power):
                least = int(power.digits) - 1
                left = base if least == 1 else Arithmetic("^", base, digit(str(least)))
                line.to(times(left, base), self.law("مربع" if least == 1 else f"قوت {least + 1}", base))
                return self.joined(line, self.multiply, left, base)
            case Arithmetic("÷", above, below) if above != ONE or is_number(below, self.calc):
                fine = self.not_zero(below)
                if fine is not None:
                    return self.divide(line, above, below, fine)
        whole = times(term, ONE)                    # ایک حرف، یا وہ چیز جسے کھولا نہیں جا سکتا
        line.to(whole, self.law("ایک سے ضرب", term)).to(times(whole, ONE), self.law("ایک سے ضرب", whole))
        return line.to(plus(times(whole, ONE), ZERO), self.law("صفر جمع", times(whole, ONE))).end()

    def joined(self, line, how, left, right):
        """دونوں حصوں کی پکی شکل بنا کر انہیں جوڑنا یا ضرب دینا"""
        sign = line.now.sign
        one, why = self.normal(left)
        line.to(Arithmetic(sign, one, right), why)
        two, why = self.normal(right)
        line.to(Arithmetic(sign, one, two), why)
        return line.to(*how(one, two)).end()

    def divide(self, line, above, below, fine):
        """above ÷ below، جب below صفر نہیں"""
        part = over(ONE, below)
        if not is_number(below, self.calc):         # اوپر نیچے والے کا کوئی گنا ہو تو کٹ جاتا ہے
            number = self.ratio(self.normal(above)[0], self.normal(below)[0])
            if number is not None:
                many = times(number, below)
                line.to(over(many, below), self.equal(above, many))
                line.to(times(many, part), self.book.result(self.law("بانٹنا", below, many), fine))
                line.to(times(number, times(below, part)), self.law("ضرب کے بریکٹ", number, below, part))
                line.to(times(number, times(part, below)), self.law("ضرب کی ترتیب", below, part))
                line.to(times(number, ONE), self.book.result(self.law("بانٹ کر ضرب", below), fine))
                return line.to(*self.normal(line.now)).end()
        line.to(times(above, part), self.book.result(self.law("بانٹنا", below, above), fine))
        return self.joined(line, self.multiply, above, part)

    def ratio(self, one, two):
        """one = عدد × two ہو تو وہ عدد"""
        one, two = pieces(one), pieces(two)
        if not two or list(one) != list(two):
            return ZERO if two and not one else None
        found = {self.calc(over(one[product], two[product])) for product in one}
        return found.pop() if len(found) == 1 else None

    def add(self, one, two):
        """دو پکی شکلوں کی جمع: (پکی شکل، قدم)"""
        line, law = Line(self.book, plus(one, two)), self.law
        if two == ZERO:
            return line.to(one, law("صفر جمع", one)).end()
        if one == ZERO:
            return line.to(plus(two, ZERO), law("جمع کی ترتیب", ZERO, two)).to(two, law("صفر جمع", two)).end()
        first, second = one.left, two.left
        if rank(second.left) < rank(first.left):    # دوسری کا پہلا ٹکڑا آگے آتا ہے
            line.to(plus(plus(one, second), two.right), law("جمع کے بریکٹ", one, second, two.right))
            line.to(plus(plus(second, one), two.right), law("جمع کی ترتیب", one, second))
            line.to(plus(second, plus(one, two.right)), law("جمع کے بریکٹ", second, one, two.right))
            rest, why = self.add(one, two.right)
            return line.to(plus(second, rest), why).end()
        rest, why = self.add(one.right, two)
        line.to(plus(first, plus(one.right, two)), law("جمع کے بریکٹ", first, one.right, two)).to(plus(first, rest), why)
        if first.left != second.left:
            return line.end()
        product, number = first.left, self.number(plus(first.right, second.right))
        line.to(plus(plus(first, second), rest.right), law("جمع کے بریکٹ", first, second, rest.right))
        both = plus(first.right, second.right)
        line.to(plus(times(product, both), rest.right), law("بریکٹ کھولنا", product, first.right, second.right))
        line.to(plus(times(product, number), rest.right), self.book.sum(Same(both, number)))
        if number != ZERO:
            return line.end()
        line.to(plus(ZERO, rest.right), law("صفر سے ضرب", product))
        return line.to(*self.add(ZERO, rest.right)).end()

    def multiply(self, one, two):
        """دو پکی شکلوں کی ضرب"""
        line, law = Line(self.book, times(one, two)), self.law
        if one == ZERO:
            return line.to(times(two, ZERO), law("ضرب کی ترتیب", ZERO, two)).to(ZERO, law("صفر سے ضرب", two)).end()
        first, rest = one.left, one.right
        if rest == ZERO:
            line.to(times(first, two), law("صفر جمع", first))
            return line.to(*self.spread(first, two)).end()
        line.to(times(two, one), law("ضرب کی ترتیب", one, two))
        line.to(plus(times(two, first), times(two, rest)), law("بریکٹ کھولنا", two, first, rest))
        line.to(plus(times(first, two), times(two, rest)), law("ضرب کی ترتیب", two, first))
        line.to(plus(times(first, two), times(rest, two)), law("ضرب کی ترتیب", two, rest))
        left, why = self.spread(first, two)
        line.to(plus(left, times(rest, two)), why)
        right, why = self.multiply(rest, two)
        line.to(plus(left, right), why)
        return line.to(*self.add(left, right)).end()

    def spread(self, piece, total):
        """ایک ٹکڑے کی ضرب پوری پکی شکل سے"""
        line, law = Line(self.book, times(piece, total)), self.law
        if total == ZERO:
            return line.to(ZERO, law("صفر سے ضرب", piece)).end()
        first, rest = total.left, total.right
        line.to(plus(times(piece, first), times(piece, rest)), law("بریکٹ کھولنا", piece, first, rest))
        one, why = self.pair(piece, first)
        line.to(plus(one, times(piece, rest)), why)
        more, why = self.spread(piece, rest)
        line.to(plus(one, more), why)
        if more == ZERO or rank(one.left) < rank(more.left.left):
            return line.end()
        line.to(plus(plus(one, ZERO), more), law("صفر جمع", one))
        return line.to(*self.add(plus(one, ZERO), more)).end()

    def pair(self, one, two):
        """دو ٹکڑوں کی ضرب: (حرف × عدد) × (حرف × عدد)"""
        line, law = Line(self.book, times(one, two)), self.law
        a, c, b, d = one.left, one.right, two.left, two.right
        line.to(times(a, times(c, two)), law("ضرب کے بریکٹ", a, c, two))
        line.to(times(a, times(times(c, b), d)), law("ضرب کے بریکٹ", c, b, d))
        line.to(times(a, times(times(b, c), d)), law("ضرب کی ترتیب", c, b))
        line.to(times(a, times(b, times(c, d))), law("ضرب کے بریکٹ", b, c, d))
        line.to(times(times(a, b), times(c, d)), law("ضرب کے بریکٹ", a, b, times(c, d)))
        number = self.number(times(c, d))
        line.to(times(times(a, b), number), self.book.sum(Same(times(c, d), number)))
        product, why = self.merge(a, b)
        return line.to(times(product, number), why).end()

    def merge(self, one, two):
        """حرفوں کی دو ضربیں ایک ترتیب میں"""
        line, law = Line(self.book, times(one, two)), self.law
        if two == ONE:
            return line.to(one, law("ایک سے ضرب", one)).end()
        if one == ONE:
            return line.to(times(two, ONE), law("ضرب کی ترتیب", ONE, two)).to(two, law("ایک سے ضرب", two)).end()
        first, second = one.left, two.left
        if order(first) <= order(second):
            line.to(times(first, times(one.right, two)), law("ضرب کے بریکٹ", first, one.right, two))
            rest, why = self.merge(one.right, two)
        else:
            line.to(times(times(one, second), two.right), law("ضرب کے بریکٹ", one, second, two.right))
            line.to(times(times(second, one), two.right), law("ضرب کی ترتیب", one, second))
            line.to(times(second, times(one, two.right)), law("ضرب کے بریکٹ", second, one, two.right))
            first = second
            rest, why = self.merge(one, two.right)
        line.to(times(first, rest), why)
        return self.cancel(line, first, rest)

    def cancel(self, line, first, rest):
        """س × (1 ÷ س) کٹ کر 1 رہ جاتا ہے، اور √س × √س سے س۔ حرف ترتیب میں پہلے آتے ہیں، ان کا بانٹنا بعد میں۔"""
        part = over(ONE, first)
        if isinstance(first, Root) and isinstance(first.value, LETTERS) and first in atoms(rest):
            fine, inner, last = self.not_negative(first.value), first.value, rest.right
            if fine is not None:
                line.to(times(times(first, first), last), self.law("ضرب کے بریکٹ", first, first, last))
                whole = self.book.result(self.law("جذر کا مربع", inner), fine)
                line.to(times(inner, last), self.book.equal(self.law("مربع", first), whole, Same(times(first, first), inner)))
                line.to(times(times(inner, ONE), last), self.law("ایک سے ضرب", inner))
                return line.to(*self.merge(times(inner, ONE), last)).end()
        if part not in atoms(rest):
            return line.end()
        found, law = list(atoms(rest)), self.law
        found.remove(part)
        less_ = ONE
        for atom in reversed(found):
            less_ = times(atom, less_)
        again, why = self.merge(times(part, ONE), less_)        # rest = (1 ÷ س) × باقی
        if again != rest:
            raise Stuck
        line.to(times(first, times(times(part, ONE), less_)), why)
        line.to(times(first, times(part, less_)), law("ایک سے ضرب", part))
        line.to(times(times(first, part), less_), law("ضرب کے بریکٹ", first, part, less_))
        line.to(times(times(part, first), less_), law("ضرب کی ترتیب", first, part))
        if (fine := self.not_zero(first)) is None:
            raise Stuck
        line.to(times(ONE, less_), self.book.result(law("بانٹ کر ضرب", first), fine))
        return line.to(times(less_, ONE), law("ضرب کی ترتیب", ONE, less_)).to(less_, law("ایک سے ضرب", less_)).end()

    def equal(self, one, two, note=""):
        """«one = two» کا قدم، اگر یہ ہر عدد پر سچ ہے، ورنہ None"""
        (left, why), (right, because) = self.normal(one), self.normal(two)
        return self.book.equal(because, why, Same(one, two), note) if left == right else None

    # ================================================================ دوسرا حصہ: مساوات حل کرنا
    #
    # ایک نامعلوم والی مساوات قدم قدم چلتی ہے، جیسے کاپی پر۔ حالت ایک یا دو برابریاں ہیں، دو ہوں تو بیچ میں «یا»۔

    def solve(self, sides, at):
        """اس برابری (یا «یا» والی دو برابریوں) سے جو آخر میں نکلتا ہے: قدموں کے نمبر۔ ناممکن نکلے تو ٹکرانے والے دونوں قدم"""
        letter, = letters_of([Same(*pair) for pair in sides][0])
        start = at
        for _ in range(30):
            moves = [self.move(letter, *pair, alone=len(sides) == 1) for pair in sides]
            if any(move and move[0] == "حساب" for move in moves):       # پہلے ادھورا حساب پورا
                moves = [move if move and move[0] == "حساب" else None for move in moves]
            if not any(moves):
                break
            if len(sides) == 1:
                (note, sides, prove), = moves
                before, at = at, prove(at, note)
                if not sides:
                    return [before, at]
            else:
                notes = [move and move[0] for move in moves]
                note = notes[0] if notes[0] == notes[1] or not notes[1] else notes[1] if not notes[0] else (
                    f"پہلی میں {notes[0]}، دوسری میں {notes[1]}")
                if any(move and not move[1] for move in moves):         # ایک حصہ ناممکن نکلا
                    break
                new = [move[1][0] if move else pair for move, pair in zip(moves, sides)]
                at = self.cases(at, sides, new, [move and move[2] for move in moves], note)
                sides = new if new[0] != new[1] else new[:1]
        return [at] if at != start else []

    def cases(self, at, old, new, proves, note):
        """«پہلی یا دوسری» سے «نئی پہلی یا نئی دوسری»: پہلی نہ ہو تو دوسری ہے"""
        book, (first, second), (one, two) = self.book, [Same(*pair) for pair in old], [Same(*pair) for pair in new]
        denied, supposed = book.suppose(opposite(one)), book.suppose(first)
        found = proves[0](supposed, "") if proves[0] else supposed
        other = book.result(at, book.absurd(supposed, found, denied))
        return book.when(denied, proves[1](other, "") if proves[1] else other, note, either=True)

    def move(self, letter, left, right, alone):
        """ایک برابری کا اگلا قدم: (وجہ کے لفظ، نئی برابریاں، ثبوت لکھنے والا)۔ حل ہو چکی ہو تو None"""
        here, there = (sum(part == letter for part, _ in inside(side)) for side in (left, right))
        if not here and there:                      # نامعلوم بائیں طرف نہیں، دائیں طرف ہے
            found = self.move(letter, right, left, alone)
            turn = lambda at: self.book.equal(at, self.book.same(left), Same(right, left))
            if not found:
                return None
            return found[0], found[1], lambda at, note: found[2](turn(at), note)
        if not there and (answer := self.number(right)) != right:
            return "حساب", [(left, answer)], lambda at, note: self.book.equal(
                self.book.sum(Same(right, answer)), at, Same(left, answer), note)
        if here + there == 1:
            return None if left == letter else self.peel(letter, left, right, alone)
        if not alone:
            raise Stuck
        return self.collect(letter, left, right) if here + there else None

    def balance(self, old, new):
        """دونوں طرف ایک ہی کام کرنے والا قدم، جیسے س + 3 = 7 سے س = 7 − 3۔ یعنی نئی برابری کا فرق پرانی کے فرق کا گنا ہے"""
        many = self.ratio(self.normal(minus(*new))[0], self.normal(minus(*old))[0])
        if many is None or many == ZERO:
            raise Stuck
        (left, right), (one, two) = old, new

        def prove(at, note):
            before, after = (plus(times(many, minus(side, right)), two) for side in (left, right))
            step = self.book.equal(at, self.equal(one, before), Same(one, after))
            return self.book.equal(self.equal(after, two), step, Same(one, two), note)
        return prove

    def step(self, note, old, *new):
        return note, [new], self.balance(old, new)

    def peel(self, letter, left, right, alone):
        """نامعلوم ایک ہی بار ہے: اس کے گرد سے ایک چیز ہٹانا"""
        old, has = (left, right), lambda term: letter in letters_of(term)
        match left:
            case Negative(one):
                return self.step("دونوں طرف کا نشان بدلا", old, one, self.number(Negative(right)))
            case Arithmetic("+", one, two):
                one, two = (one, two) if has(one) else (two, one)
                return self.step(f"دونوں طرف سے {term_text(two)} گھٹایا", old, one,
                                 minus(right, two) if right != ZERO else self.number(Negative(two)))
            case Arithmetic("−", one, two) if has(one):
                return self.step(f"دونوں طرف {term_text(two)} جمع کیا", old, one, plus(right, two) if right != ZERO else two)
            case Arithmetic("−", one, two):
                return self.step(f"دونوں طرف {term_text(two)} جمع کیا اور {term_text(right)} گھٹایا", old, two, minus(one, right))
            case Arithmetic("×", one, two):
                one, two = (one, two) if has(one) else (two, one)
                if self.number(two) == ZERO:
                    return self.collect(letter, left, right)
                return self.step(f"دونوں طرف کو {term_text(two)} سے بانٹا", old, one, over(right, two))
            case Arithmetic("÷", one, two) if has(one):
                return self.step(f"دونوں طرف کو {term_text(two)} سے ضرب دی", old, one, times(right, two))
            case Arithmetic("÷", one, two):
                return self.lifted(left, right, turned=True)
            case Root(one) if (fine := self.not_negative(one)) is not None:
                if self.sign(right) < 0:
                    return "جذر کبھی منفی نہیں ہوتا", [], lambda at, note: self.book.result(self.law("جذر منفی نہیں", one), fine, note=note)

                def prove(at, note):
                    why = self.book.result(self.law("جذر کا مربع", one), fine)
                    turned = self.book.equal(why, self.book.same(one), Same(one, squared(left)))
                    return self.book.equal(at, turned, Same(one, squared(right)), note)
                return "دونوں طرف کا مربع لیا", [(one, squared(right))], prove
            case Arithmetic("^", one, Number("2")) if alone:
                return self.both_roots(one, right)
        raise Stuck

    def both_roots(self, one, right):
        """one² = right"""
        book, two = self.book, times(one, one)

        def product(at):                            # one² = right سے one × one = right
            return book.equal(self.law("مربع", one), at, Same(two, right))
        if self.sign(right) == 0:
            return "صرف 0 کا مربع 0 ہے", [(one, ZERO)], lambda at, note: book.result(
                self.law("صفر والی ضرب", one, one), product(at), note=note)
        if self.sign(right) < 0:
            def never(at, note):                    # one² منفی ہو تو one = one بھی نہ رہے
                supposed = book.suppose(less(squared(one), ZERO))
                wrong = book.result(self.law("مربع منفی نہیں", one, one),
                                    book.equal(self.law("مربع", one), supposed, less(two, ZERO)))
                return book.absurd(supposed, book.same(one), wrong, note)
            return "کوئی مربع منفی نہیں ہوتا", [], never
        root, answer = Root(right), self.number(Root(right))
        old, new = [(minus(one, answer), ZERO), (plus(one, answer), ZERO)], [(one, root), (one, Negative(root))]
        moves = [self.balance(*pair) for pair in zip(old, new)]
        split = times(old[0][0], old[1][0])

        def prove(at, note):                        # (one − √) × (one + √) = 0
            at = self.balance((squared(one), right), (split, ZERO))(at, "")
            either = book.result(self.law("صفر والی ضرب", old[0][0], old[1][0]), at)
            return self.cases(either, old, new, moves, note)
        return "دونوں طرف کا جذر لیا", new, prove

    def collect(self, letter, left, right):
        """نامعلوم کئی بار ہے: ایک جیسے حصے جمع کر کے سیدھی یا مربع والی مساوات بنانا"""
        old, name, book = (left, right), term_text(letter), self.book
        if right == ZERO and isinstance(left, Arithmetic) and left.sign == "×" and all(map(letters_of, (left.left, left.right))):
            return ("ضرب 0 ہے تو ایک حصہ 0 ہے", [(left.left, ZERO), (left.right, ZERO)],
                    lambda at, note: book.result(self.law("صفر والی ضرب", left.left, left.right), at, note=note))
        cut = [pretty(self.normal(side)[0]) for side in old]
        if below_letter(old) and not below_letter(cut):
            return self.step("اوپر نیچے سے ایک جیسا حصہ کٹا", old, *cut)
        if below_letter(old):
            return self.cleared(left, right)
        gap = pieces(self.normal(minus(left, right))[0])
        size = {len(atoms(product)): number for product, number in gap.items() if set(atoms(product)) <= {letter}}
        if len(size) != len(gap) or max(size, default=0) > 2:
            raise Stuck
        third, second, first = (size.get(power, ZERO) for power in range(3))
        minus_ = lambda number: self.number(Negative(number))
        if first == second == ZERO:
            if third == ZERO:
                return None                         # ہر عدد پر سچ ہے، اس سے کچھ نہیں نکلتا
            return f"{name} دونوں طرف سے کٹ گیا", [], self.balance(old, (third, ZERO))
        if first == ZERO:
            if self.sign(second) < 0:               # −3 × س = −9 کی جگہ 3 × س = 9
                second, third = minus_(second), minus_(third)
            line = letter if second == ONE else times(second, letter)
            note = f"{name} والے حصے ایک طرف، عدد دوسری طرف" if letters_of(right) else f"{name} والے حصے جمع کیے"
            return self.step(note, old, line, minus_(third))
        half = self.number(over(second, times(TWO, first)))
        rest = self.number(over(third, first))
        if second == ZERO:
            return self.step(f"{name}² ایک طرف، عدد دوسری طرف", old, squared(letter), minus_(rest))
        gap = self.number(minus(squared(half), rest))
        root = self.calc(Root(gap)) if self.sign(gap) > 0 else None
        whole, square = (pretty(self.normal(term)[0]) for term in (minus(left, right), over(minus(left, right), first)))
        if (left, right) not in ((whole, ZERO), (square, ZERO)):
            return self.step("سب کچھ ایک طرف کیا", old, whole, ZERO)
        if left != square:
            return self.step(f"دونوں طرف کو {term_text(first)} سے بانٹا", old, square, ZERO)
        if isinstance(root, Number):                # دو سیدھے عدد، تو دو حصوں کی ضرب بنتی ہے
            signs = (plus, minus) if self.sign(half) < 0 else (minus, plus)     # چھوٹا جواب پہلے
            parts = [self.shifted(letter, self.number(sign(half, root))) for sign in signs]
            return self.step("دو حصوں کی ضرب بنائی", old, times(*parts), ZERO)
        return self.step("مربع پورا کیا", old, squared(self.shifted(letter, half)), gap)

    def lifted(self, left, right, turned=False):
        """«اوپر ÷ نیچے = دائیں» سے «اوپر = دائیں × نیچے»۔ نیچے والا حصہ 0 نہ ہو، یہ معلوم ہونا چاہیے"""
        book, above, below = self.book, left.left, left.right
        if self.not_zero(below) is None:
            raise Stuck
        many = lambda number: below if number == ONE else times(number, below)
        new = ZERO if right == ZERO else many(right)
        if isinstance(right, Arithmetic) and right.sign == "÷" and letters_of(right.right):
            new = over(many(right.left), right.right)

        def prove(at, note):
            under = over(ONE, below)                # (اوپر ÷ نیچے) × نیچے = اوپر، قانونوں سے ایک ایک کر کے
            line = Line(book, times(left, below))
            line.to(times(times(above, under), below), book.result(self.law("بانٹنا", below, above), self.not_zero(below)))
            line.to(times(above, times(under, below)), self.law("ضرب کے بریکٹ", above, under, below))
            line.to(times(above, ONE), book.result(self.law("بانٹ کر ضرب", below), self.not_zero(below)))
            _, why = line.to(above, self.law("ایک سے ضرب", above)).end()
            moved = book.equal(at, why, Same(times(right, below), above))
            if new != times(right, below):
                moved = book.equal(self.equal(times(right, below), new), moved, Same(new, above))
            moved = moved if turned else book.equal(moved, book.same(new), Same(above, new))
            return book.equal(book.same(new), moved, book[moved], note)
        return f"دونوں طرف کو {term_text(below)} سے ضرب دی", [(new, above) if turned else (above, new)], prove

    def cleared(self, left, right):
        """حرف ÷ کے نیچے بھی ہے: دونوں طرف کو نیچے والے حصے سے ضرب دے کر اسے ہٹانا"""
        match left, right:
            case Arithmetic("÷", _, below), _ if letters_of(below):
                return self.lifted(left, right)
            case _, Arithmetic("÷", _, below) if letters_of(below):
                note, new, prove = self.lifted(right, left)
                return note, new, lambda at, note: prove(self.book.equal(at, self.book.same(left), Same(right, left)), note)
        below = next(part.right for side in (left, right) for part, _ in inside(side)
                     if isinstance(part, Arithmetic) and part.sign == "÷" and letters_of(part.right))
        whole = [times(side, below) for side in (left, right)]
        new = [pretty(self.normal(side)[0]) for side in whole]
        if below_letter(new):
            raise Stuck

        def prove(at, note):
            step = self.book.equal(at, self.book.same(whole[0]), Same(*whole))
            step = self.book.equal(self.equal(whole[0], new[0]), step, Same(new[0], whole[1]))
            return self.book.equal(self.equal(whole[1], new[1]), step, Same(*new), note)
        return f"دونوں طرف کو {term_text(below)} سے ضرب دی", [tuple(new)], prove

    def shifted(self, letter, number):
        """س + 3، یا عدد منفی ہو تو س − 3"""
        return letter if number == ZERO else plus(letter, number) if self.sign(number) > 0 else (
            minus(letter, self.number(Negative(number))))

    # ================================================================ تیسرا حصہ: چھوٹا بڑا
    #
    # ہر بات «0 < فرق» یا «فرق < 0 نہیں» بنتی ہے۔ انہیں کسی عدد سے ضرب دے کر جمع کرنے سے سب حرف کٹ جائیں اور «0 < 0» جیسی بات
    # رہ جائے تو وہ سب ایک ساتھ سچ نہیں۔ ثابت کرنی ہو تو اس بات کا الٹ بھی ساتھ رکھا جاتا ہے۔

    def orders(self, goal=None):
        """چھوٹے بڑے کی معلوم باتیں: (فرق، سختی سے ہے؟، ثبوت لکھنے والا)"""
        found, squares = [], {}
        for fact, at in self.known.items():
            match fact:
                case Holds() | Nand(Holds(), None) if counts(core := fact if isinstance(fact, Holds) else fact.left) and letters_of(fact):
                    found.append(self.gap(core.sides, fact is core, at))
                case Same(left, right) if letters_of(fact) and not any(isinstance(part, Individual) for part, _ in inside(fact)):
                    if any(isinstance(side, Arithmetic) for side in (left, right)):
                        found += [self.level(left, right, at), self.level(right, left, at)]
        shown = [part for fact in (*self.known, *([goal] if goal else [])) if counts(fact) or isinstance(fact, Nand) and
                 fact.right is None and counts(fact.left) for part, _ in inside(fact)]
        for part in shown:
            match part:
                case Arithmetic("^", base, Number(power)) if letters_of(base) and power in "2 4 6 8 10".split():
                    half = int(power) // 2
                    squares[base if half == 1 else Arithmetic("^", base, digit(str(half)))] = True
                case Arithmetic("×", one, two) if one == two and letters_of(one):
                    squares[one] = True
                case Arithmetic("×", one, two) if None not in (self.positive(one), self.positive(two)):
                    found.append(self.both_positive(part, one, two))
                case Root(base) if letters_of(base) and (fine := self.not_negative(base)) is not None:
                    found.append(self.root_sign(part, base, fine))
        found += [self.both_positive(squared(base), base, base) for base in squares if self.positive(base) is not None]
        return found + [self.never_negative(base) for base in squares]

    def both_positive(self, term, one, two):
        """دو مثبت چیزوں کی ضرب مثبت ہے"""
        def prove():
            fact = self.known_both(self.law("چھوٹے کو ضرب", two, ZERO, one), self.positive(two), self.positive(one))
            fact = self.book.equal(self.equal(times(ZERO, two), ZERO), fact, less(ZERO, times(one, two)))
            return fact if term == times(one, two) else self.book.equal(self.law("مربع", one), fact, less(ZERO, term))
        return term, True, prove

    def root_sign(self, root, base, fine):
        """جذر منفی نہیں ہوتا، اور مثبت چیز کا جذر مثبت ہے: √base = 0 ہوتا تو base بھی 0 ہوتا"""
        book, at = self.book, self.positive(base)

        def prove():
            low = book.result(self.law("جذر منفی نہیں", base), fine)
            if at is None:
                return low
            supposed = book.suppose(opposite(less(ZERO, root)))
            zero = book.result(self.law("تین میں سے ایک", root, ZERO), book.both(low, supposed))
            back = book.equal(zero, book.result(self.law("جذر کا مربع", base), fine), Same(squared(ZERO), base))
            back = book.equal(book.sum(Same(squared(ZERO), ZERO)), back, Same(ZERO, base))
            return book.absurd(supposed, book.equal(back, at, less(ZERO, ZERO)), book.sum(opposite(less(ZERO, ZERO))))
        return root, at is not None, prove

    def product(self, one, two):
        """دو معلوم باتوں کی ضرب، جن میں کم سے کم ایک سختی سے مثبت ہے: «0 < ایک × دوسری»، یا «ایک × دوسری < 0 نہیں»"""
        if not two[1]:
            one, two = two, one
        (left, strict, prove), (right, _, positive), book = one, two, self.book

        def grown(at):                              # 0 < left سے 0 < left × right
            fact = self.known_both(self.law("چھوٹے کو ضرب", right, ZERO, left), positive(), at)
            return book.equal(self.equal(times(ZERO, right), ZERO), fact, less(ZERO, times(left, right)))

        def fine():
            if strict:
                return grown(prove())
            supposed, bigger = book.suppose(less(times(left, right), ZERO)), book.suppose(less(ZERO, left))
            small = book.absurd(bigger, supposed, book.result(self.law("ایک طرف کا چھوٹا", ZERO, times(left, right)), grown(bigger)))
            zero = book.result(self.law("تین میں سے ایک", left, ZERO), book.both(prove(), small))
            wrong = book.equal(zero, supposed, less(times(ZERO, right), ZERO))
            wrong = book.equal(self.equal(times(ZERO, right), ZERO), wrong, less(ZERO, ZERO))
            return book.absurd(supposed, wrong, book.sum(opposite(less(ZERO, ZERO))))
        return times(left, right), strict, fine

    def gap(self, sides, strict, at):
        """left < right سے «0 < right − left»، اور اس کی نفی سے «left − right < 0 نہیں»"""
        left, right = sides
        one, two = (left, right) if strict else (right, left)       # one ≤ two
        gap = minus(two, one)

        def prove():
            fact = self.shift(left, right, at, times(one, MINUS), strict)
            zero, why = (self.equal(plus(side, times(one, MINUS)), new) for side, new in ((one, ZERO), (two, gap)))
            new = less(ZERO, plus(two, times(one, MINUS))) if strict else opposite(less(plus(two, times(one, MINUS)), ZERO))
            fact = self.book.equal(zero, fact, new)
            return self.book.equal(why, fact, less(ZERO, gap) if strict else opposite(less(gap, ZERO)))
        return gap, strict, prove

    def shift(self, left, right, at, more, strict):
        """دونوں طرف more جمع کرنا، «چھوٹا ہے» یا «چھوٹا نہیں» دونوں میں"""
        book = self.book
        if strict:
            return book.result(self.law("چھوٹے میں جمع", left, right, more), at)
        one, two, back = plus(left, more), plus(right, more), times(more, MINUS)
        supposed = book.suppose(less(one, two))
        fact = book.result(self.law("چھوٹے میں جمع", one, two, back), supposed)
        fact = book.equal(self.equal(plus(one, back), left), fact, less(left, plus(two, back)))
        fact = book.equal(self.equal(plus(two, back), right), fact, less(left, right))
        return book.absurd(supposed, fact, at)

    def grown(self, gap, strict, at, number):
        """مثبت عدد سے ضرب"""
        book, new = self.book, times(gap, number)
        if number == ONE:
            return gap, at
        positive = book.sum(less(ZERO, number))
        if strict:
            fact = self.known_both(self.law("چھوٹے کو ضرب", number, ZERO, gap), positive, at)
            return new, book.equal(self.equal(times(ZERO, number), ZERO), fact, less(ZERO, new))
        back, supposed = self.number(over(ONE, number)), book.suppose(less(new, ZERO))
        fact = self.known_both(self.law("چھوٹے کو ضرب", back, new, ZERO), book.sum(less(ZERO, back)), supposed)
        fact = book.equal(self.equal(times(new, back), gap), fact, less(gap, times(ZERO, back)))
        fact = book.equal(self.equal(times(ZERO, back), ZERO), fact, less(gap, ZERO))
        return new, book.absurd(supposed, fact, at)

    def known_both(self, law, one, two):
        """«اگر ایک اور دوسری تو ...» والا قانون، دونوں باتیں معلوم ہوں"""
        same = self.book[one] == self.book[two]             # «اگر ایک اور وہی ایک» خود «اگر ایک» لکھا جاتا ہے
        return self.book.result(law, one if same else self.book.both(one, two))

    def joined_orders(self, one, two):
        """«0 < ایک» اور «0 < دوسرا» سے «0 < ایک + دوسرا»، اور نفی والی باتوں سے بھی"""
        book, (left, strict, at), (right, tight, why) = self.book, one, two
        if tight and not strict:
            return self.joined_orders(two, one)
        whole, zero = plus(left, right), self.equal(plus(ZERO, right), right)
        if strict:                                  # right < left + right، اور right منفی نہیں
            fact = book.equal(zero, self.shift(ZERO, left, at, right, True), less(right, whole))
            fine = book.result(self.law("ایک طرف کا چھوٹا", ZERO, right), why) if tight else why
            return whole, True, self.known_both(self.law("چھوٹے سے چھوٹا", right, ZERO, whole), fine, fact)
        supposed = book.suppose(less(whole, ZERO))  # left + right < right نہیں، تو right < 0 نکلتا ہے
        fact = book.equal(zero, self.shift(left, ZERO, at, right, False), opposite(less(whole, right)))
        fact = self.known_both(self.law("چھوٹے سے چھوٹا", whole, right, ZERO), fact, supposed)
        return whole, False, book.absurd(supposed, fact, why)

    def level(self, one, two, at):
        """برابری سے «one − two < 0 نہیں»"""
        gap = minus(one, two)

        def prove():
            same = self.book.equal(at, self.book.same(gap), Same(gap, minus(two, two)))
            zero = self.book.equal(self.equal(minus(two, two), ZERO), same, Same(gap, ZERO))
            return self.book.equal(zero, self.book.sum(opposite(less(ZERO, ZERO))), opposite(less(gap, ZERO)))
        return gap, False, prove

    def never_negative(self, base):
        """«base² < 0 نہیں»"""
        return squared(base), False, lambda: self.both_roots(base, MINUS)[2](None, "")

    def clash(self, orders):
        """وہ باتیں اور ان کے گنا جن کی جمع میں سب حرف کٹ جاتے ہیں اور ناممکن بات بچتی ہے، نہ ہوں تو None"""
        rows, sum_ = [], lambda one, two: self.number(plus(one, two))
        for at, (gap, strict, _) in enumerate(orders):
            rows.append((pieces(self.normal(gap)[0]), strict, {at: ONE}))
        while True:
            for gap, strict, used in rows:
                if not any(product != ONE for product in gap):
                    sign = self.sign(gap.get(ONE, ZERO))
                    if sign < 0 or strict and sign == 0:
                        return used
            products = {product: None for gap, _, _ in rows for product in gap if product != ONE}
            if not products or len(rows) > MOST_ROWS:
                return None

            def many(product):
                signs = [self.sign(gap.get(product, ZERO)) for gap, _, _ in rows]
                return signs.count(1) * signs.count(-1)
            product = min(products, key=many)
            up, down, rest = ([row for row in rows if self.sign(row[0].get(product, ZERO)) == sign] for sign in (1, -1, 0))
            for one, strict, used in up:
                for two, tight, others in down:
                    a, b = self.number(Negative(two[product])), one[product]
                    mixed = [{key: sum_(times(first.get(key, ZERO), a), times(second.get(key, ZERO), b)) for key in {**first, **second}}
                             for first, second in ((one, two), (used, others))]
                    rest.append(({key: number for key, number in mixed[0].items() if number != ZERO}, strict or tight,
                                 {key: number for key, number in mixed[1].items() if number != ZERO}))
            rows = rest

    def impossible(self, orders, note=""):
        """ان باتوں سے «0 < عدد» یا «عدد < 0 نہیں» کا قدم جو خود غلط ہے، اور اس کا عدد"""
        used = self.clash(orders) if orders else None
        if not used:
            return None
        whole = None
        for at, number in used.items():
            gap, strict, prove = orders[at]
            gap, fact = self.grown(gap, strict, prove(), number)
            one = gap, strict, fact
            whole = one if whole is None else self.joined_orders(whole, one)
        gap, strict, at = whole
        number = self.number(pretty(self.normal(gap)[0]))
        fact = less(ZERO, number) if strict else opposite(less(number, ZERO))
        return self.book.equal(self.equal(gap, number), at, fact, note), used, number

    def compare(self, goal):
        """چھوٹے بڑے کی بات ثابت کرنا: اس کا الٹ مان کر ناممکن بات نکالنا"""
        if goal in self.known:
            return self.known[goal]
        core, denied = (goal, opposite(goal)) if isinstance(goal, Holds) else (goal.left, goal.left)
        supposed = self.book.suppose(denied)
        mine, others = self.gap(core.sides, denied is core, supposed), self.orders(goal)
        orders = [mine] if self.clash([mine]) else [mine, *others]
        mined = {0}                                 # وہ باتیں جو الٹ پر کھڑی ہیں۔ ٹکراؤ ان کے بغیر ہو تو یہ خلف نہیں
        found = self.impossible(orders)
        if found and not mined & set(found[1]):
            found = None
        if not found and any(len(atoms(product)) > 1 for gap, *_ in orders for product in pieces(self.normal(gap)[0])):
            for (at, one), (_, two) in combinations_with_replacement(list(enumerate(orders[:MOST_PAIRED])), 2):
                if one[1] or two[1]:
                    if at == 0:                     # پہلی بات الٹ ہی ہے
                        mined.add(len(orders))
                    orders.append(self.product(one, two))
            found = self.impossible(orders)         # حرفوں کی ضرب والی بات، جیسے س > 0 اور س² > 4 سے س > 2
        if not found or not mined & set(found[1]):
            return None
        at, used, number = found
        squares = [orders[one][0] for one in used if one and self.is_square(orders[one])]
        note = ("دونوں طرف کا فرق نکالا" if len(used) == 1 else
                "کوئی مربع منفی نہیں ہوتا" if len(squares) == len(used) - 1 else
                "اوپر کی باتیں جوڑ کر" if len(used) > 2 else
                "دونوں طرف ایک جیسا عمل کیا" if number == ZERO else "اوپر کی بات سے نکلا")
        return self.book.absurd(supposed, at, self.book.sum(opposite(self.book[at])), note)

    @staticmethod
    def is_square(order_):
        """یہ بات کسی مربع کے منفی نہ ہونے کی ہے، اوپر کی کسی سطر کی نہیں"""
        gap, strict, _ = order_
        return not strict and isinstance(gap, Arithmetic) and gap.sign == "^"

    # ================================================================ چوتھا حصہ: زبان سے بات چیت

    def same(self, left, right):
        """برابری ثابت کرنا: ہر عدد پر سچ ہو، کسی معلوم مساوات کا گنا ہو، یا نہ چھوٹا نکلے نہ بڑا"""
        at = self.equal(left, right, "دونوں طرف کھول کر ایک ہی چیز بنتی ہے")
        if at is not None:
            return at
        gap = self.normal(minus(left, right))[0]
        for fact, why in self.known.items():
            if isinstance(fact, Same) and letters_of(fact) and not self.straight(fact) and self.ratio(gap, self.normal(minus(fact.left, fact.right))[0]):
                return self.balance((fact.left, fact.right), (left, right))(why, "دونوں طرف ایک جیسا عمل کیا")
        if any(counts(getattr(fact, "left", fact) if isinstance(fact, Nand) else fact) for fact in self.known if not isinstance(fact, Same)
               ) and not any(isinstance(fact, Same) and letters_of(fact) for fact in self.known):
            sides = [self.compare(opposite(less(*pair))) for pair in ((left, right), (right, left))]
            if None not in sides:
                return self.book.result(self.law("تین میں سے ایک", left, right), self.book.both(*sides), note="نہ چھوٹا ہے نہ بڑا")
        return None

    def straight(self, fact):
        """ایک نامعلوم والی سیدھی مساوات۔ یہ حل ہی ہو جاتی ہے، اس لیے اس کے قدم دکھائے جاتے ہیں"""
        gap = pieces(self.normal(minus(fact.left, fact.right))[0])
        return len(letters_of(fact)) == 1 and all(len(atoms(product)) < 2 for product in gap)

    def prove(self, goal):
        """اس بات کا قدم، نہ بنے تو None"""
        core = goal.left if isinstance(goal, Nand) and goal.right is None else goal
        if not letters_of(goal) or any(isinstance(part, Individual) for part, _ in inside(goal)):
            return None
        try:
            if isinstance(goal, Same):
                return self.same(goal.left, goal.right)
            if isinstance(core, Holds) and counts(core):
                return self.compare(goal)
        except Stuck:
            pass
        return None

    def follow(self, fact, at):
        """ایک معلوم بات سے جو نکلتا ہے، قدموں کے نمبر"""
        sides = None
        match fact:
            case Same(left, right):
                sides = [(left, right)]
            case Nand(Nand(Same(a, b), None), Nand(Same(c, d), None)):
                sides = [(a, b), (c, d)]
            case Nand(Same(left, right), None) if letters_of(fact):
                at = self.equal(left, right, "دونوں طرف کھول کر ایک ہی چیز بنتی ہے")
                return [] if at is None else [at]
        if not sides or any(isinstance(part, Individual) for part, _ in inside(fact)):
            return []
        letters = letters_of(fact)
        if len(letters) == 1:                       # «یا» کا جو حصہ صرف عددوں کا ہو اسے زبان خود طے کر لیتی ہے
            return self.solve(sides, at) if all(letters_of(Same(*pair)) for pair in sides) else []
        match sides:
            case [(Arithmetic("×", one, two), side)] | [(side, Arithmetic("×", one, two))] if (
                    side == ZERO and letters_of(one) and letters_of(two)):
                turned = self.book.equal(at, self.book.same(ZERO), Same(times(one, two), ZERO)) if fact.left == ZERO else at
                return [self.book.result(self.law("صفر والی ضرب", one, two), turned, note="ضرب 0 ہے تو ایک حصہ 0 ہے")]
        return []

    def work(self, goal):
        """قدموں کے نمبر، جن کی باتیں زبان کو بتانی ہیں"""
        if goal is not None and (at := self.prove(goal)) is not None:
            return [at]
        found, saved = [], self.book.plain
        for fact, at in self.known.items():
            if ("آگے", fact, at) not in saved:
                try:
                    saved["آگے", fact, at] = self.follow(fact, at)
                except Stuck:
                    saved["آگے", fact, at] = []
            found += saved["آگے", fact, at]
        found = [at for at in found if self.book[at] not in self.known]
        if found:
            return found
        for fact in self.known:                     # «اگر» والی بات کی شرط خود الجبرا سے ثابت ہو تو
            if isinstance(fact, Nand) and fact.right is not None:
                found += [self.prove(side) for side in (fact.left, fact.right) if side not in self.known]
        found = [at for at in found if at is not None]
        if not found and any(counts(part) and isinstance(part, Holds) for fact in self.known for part, _ in inside(fact)):
            try:
                if wrong := self.impossible(self.orders(), "اوپر کی باتیں جوڑ کر"):
                    return [wrong[0]]
            except Stuck:
                pass
        return found


def help(book, known, goal):
    """known باتوں سے اور کیا نکلتا ہے۔ goal وہ بات ہے جو ثابت کرنی ہے، خالی ہو تو ٹکراؤ ڈھونڈا جا رہا ہے۔"""
    known = {fact: at for fact, at in known.items() if isinstance(fact, (Same, Nand, Holds))}
    return Algebra(book, known).work(goal)


def degree(term, letter):
    """اس حساب میں حرف زیادہ سے زیادہ کس قوت تک جاتا ہے: س × (س² − 4) میں 3"""
    match term:
        case Arithmetic("×", one, two):
            return degree(one, letter) + degree(two, letter)
        case Arithmetic("^", one, Number(digits)):
            return degree(one, letter) * int(digits)
        case Arithmetic(_, one, two):
            return max(degree(one, letter), degree(two, letter))
        case Negative(one) | Root(one):
            return degree(one, letter)
    return int(term == letter)


def reason(facts, every=False):
    """بات کیوں طے نہ ہوئی۔ وجہ معلوم نہ ہو تو خالی۔ every: پوچھی ہوئی بات خود «ہر» والی ہے، تو شرط اسی میں «إنْ» سے آتی ہے۔"""
    parts = [part for fact in facts for part, _ in inside(fact)]
    for part in parts:
        match part:
            case Arithmetic("÷", _, term) if letters_of(term):
                fact, wrong = Same(term, ZERO), "صفر"
            case Root(Arithmetic("^", _, power)) if letters_of(part) and power == TWO:       # مربع منفی ہوتا ہی نہیں
                return f"{term_text(part)} ابھی سادہ نہیں ہوتا، جذر کے اندر حرف کا مربع ابھی نہیں کھلتا"
            case Root(term) if letters_of(term):
                fact, wrong = less(term, ZERO), "منفی"
            case _:
                continue
        if opposite(fact) not in parts and less(ZERO, term) not in parts:
            name = term_text(term)
            fine = f"لا {name} {'=' if wrong == 'صفر' else '<'} 0"
            line = fine if all(isinstance(letter, Constant) for letter in letters_of(term)) else (
                f"إنْ {fine} فَ ..." if every else f"فرضٌ {fine}")
            return f"{term_text(part)} میں {name} {wrong} نہیں ہو سکتا، یہ شرط بھی لکھیں: {line}"
    if every:
        return ""
    if any(isinstance(fact, Same) and len(letters_of(fact)) > 1 for fact in facts):
        return "ایک سے زیادہ نامعلوم والی مساوات ابھی حل نہیں ہوتی"
    if any(isinstance(part, Arithmetic) and degree(part, letter) > 2 for part in parts for letter in letters_of(part)):
        return "ابھی صرف سیدھی اور مربع والی مساوات حل ہوتی ہے، اس سے بڑی قوت والی نہیں"
    if below_letter(parts) or any(isinstance(part, Root) and letters_of(part) for part in parts):
        return "حرف کئی جگہ ÷ یا √ کے نیچے ہو تو مساوات ابھی حل نہیں ہوتی"
    return ""
