"""Kernel کی جانچ: python3 -m unittest discover -s tests -p test_kernel.py"""

import io
import random
import sys
import unittest
from collections import Counter
from contextlib import redirect_stdout
from itertools import product
from pathlib import Path
from unittest.mock import patch

import kernel
from kernel import (Answer, Book, Bound, Checker, Form, Given, Judge, Library, Proof, Refused, Role, Rule, Search, Step, change,
                    check, decide, describe, exchanged, exists, gate, is_number, judge, laws_of, nameless, opposite, plain,
                    proof_rows, proper, rows_of, show, text)
from elaborator import ForAll, Holds, Nand, Same, elaborate, less
from parser import Arithmetic, Constant, Individual, Listed, Negative, Number, Pi, Root, Variable

sys.path.append(str(Path(elaborate.__code__.co_filename).parent))
from test_elaborator import random_statement, random_world, true

PROVED, REFUSED, YES, NO, UNKNOWN, LATER, FOUND = Answer
SEEN, HAJAR, ZAID = Variable("س", None), Variable("ص", None), Individual("زيد", None)


def facts(*lines):
    """ہر سطر کی بات، Kernel کی شکل میں۔ «فرضٌ» والی سطر میں ویری ایبل ایک چیز ہے، ورنہ «ہر»۔"""
    result = elaborate("\n".join(lines))
    assert not result.errors, (lines, [str(error) for error in result.errors])
    return [nameless(line.gates[0]) for line in result.lines]


def last(*lines):
    """آخری سطر کا فیصلہ"""
    return judge("\n".join(lines)).verdicts[-1]


def answers(*lines):
    return [verdict.answer for verdict in judge("\n".join(lines)).verdicts if verdict.answer]


def errors(*lines):
    return [str(error) for error in judge("\n".join(lines)).errors]


# ================================================================ جانچنے والا حصہ، ایک ایک قاعدہ


class Steps(unittest.TestCase):
    """قدم ہاتھ سے لکھ کر سیدھے جانچنے والے حصے کو دیے جاتے ہیں، ڈھونڈنے والا حصہ بیچ میں نہیں آتا"""

    def accept(self, given, *steps):
        book = Checker({line: (fact,) for line, fact in enumerate(given, 1)})
        for step in steps:
            book.add(step)
        return book

    def refuse(self, given, *steps):
        """آخری قدم رد ہونا چاہیے، پہلے والے سب درست ہیں"""
        book = self.accept(given, *steps[:-1])
        with self.assertRaises(Refused):
            book.add(steps[-1])
        self.assertEqual(len(book.steps), len(steps) - 1)


class Lines(Steps):
    def test_right(self):
        fact, = facts("'زيد' بشرٌ")
        self.assertEqual(self.accept([fact], Step(fact, Rule.LINE, (), 1)).rests, [{0}])

    def test_wrong(self):
        fact, other = facts("'زيد' بشرٌ", "'زيد' جسمٌ")
        self.refuse([fact], Step(other, Rule.LINE, (), 1))      # اس سطر میں یہ نہیں لکھا
        self.refuse([fact], Step(fact, Rule.LINE, (), 2))       # یہ سطر ہے ہی نہیں
        self.refuse([fact], Step(fact, Rule.LINE))
        self.refuse([fact], Step(fact, Rule.LINE, (), 1), Step(fact, Rule.LINE, (0,), 1))

    def test_step_must_be_before(self):
        law, fact = facts("كللُ بشرٍ جسمٌ", "فرضٌ إنْ 'زيد' بشرٌ فَ 'زيد' جسمٌ")
        for use in (-1, 1, 5, None, "0"):
            self.refuse([law], Step(law, Rule.LINE, (), 1), Step(fact, Rule.ONE, (use,), ZAID))

    def test_not_a_fact(self):
        law, = facts("كللُ بشرٍ جسمٌ")
        for fact in (None, ZAID, "بات", law.body):              # law.body میں «ہر» کے بغیر گنتی رہ گئی
            self.refuse([law], Step(fact, Rule.SUPPOSE))


class RuleOne(Steps):
    """قاعدہ 1: ہر سے ایک"""

    def test_right(self):
        law, zaid, seen = facts("كللُ بشرٍ جسمٌ", "فرضٌ إنْ 'زيد' بشرٌ فَ 'زيد' جسمٌ", "فرضٌ إنْ س بشرٌ فَ س جسمٌ")
        line = Step(law, Rule.LINE, (), 1)
        self.accept([law], line, Step(zaid, Rule.ONE, (0,), ZAID), Step(seen, Rule.ONE, (0,), SEEN))

    def test_two(self):
        law, once, twice = facts("س (حببٌ) ص", "فرضٌ س (حببٌ) س", "فرضٌ 'زيد' (حببٌ) س")
        line = Step(law, Rule.LINE, (), 1)
        middle = ForAll(None, Holds(once.name, (SEEN, Bound(0))))
        self.accept([law], line, Step(middle, Rule.ONE, (0,), SEEN), Step(once, Rule.ONE, (1,), SEEN))
        self.refuse([law], line, Step(middle, Rule.ONE, (0,), SEEN), Step(twice, Rule.ONE, (1,), SEEN))

    def test_wrong(self):
        law, mixed, zaid, single = facts("كللُ بشرٍ جسمٌ", "فرضٌ إنْ 'زيد' بشرٌ فَ 'عمر' جسمٌ",
                                         "فرضٌ إنْ 'زيد' بشرٌ فَ 'زيد' جسمٌ", "'زيد' جسمٌ")
        line = Step(law, Rule.LINE, (), 1)
        self.refuse([law], line, Step(mixed, Rule.ONE, (0,), ZAID))         # دو جگہ دو چیزیں
        self.refuse([law], line, Step(zaid, Rule.ONE, (0,), SEEN))          # چیز کوئی اور لکھی
        self.refuse([law], line, Step(zaid, Rule.ONE, (0,), Bound(0)))      # گنتی کوئی چیز نہیں
        self.refuse([law], line, Step(zaid, Rule.ONE, (0,)))
        self.refuse([single], Step(single, Rule.LINE, (), 1), Step(single, Rule.ONE, (0,), ZAID))


class RuleTwo(Steps):
    """قاعدہ 2: شرط پوری، نتیجہ لازم"""

    def setUp(self):
        self.law, self.human, self.body, self.no_body, self.no_human = facts(
            "فرضٌ إنْ س بشرٌ فَ س جسمٌ", "فرضٌ س بشرٌ", "فرضٌ س جسمٌ", "فرضٌ س ليسَ جسمً", "فرضٌ س ليسَ بشرً")

    def lines(self, *facts):
        return facts, *(Step(fact, Rule.LINE, (), line) for line, fact in enumerate(facts, 1))

    def test_right(self):
        self.accept(*self.lines(self.law, self.human), Step(self.body, Rule.RESULT, (0, 1)))

    def test_other_side(self):
        """نتیجہ جھوٹا ہو تو شرط بھی جھوٹی"""
        self.accept(*self.lines(self.law, self.no_body), Step(self.no_human, Rule.RESULT, (0, 1)))

    def test_wrong(self):
        for known, claimed in ((self.body, self.human),             # نتیجے سے شرط نہیں نکلتی
                               (self.no_human, self.no_body),       # شرط جھوٹی ہو تو نتیجہ جھوٹا نہیں ہو جاتا
                               (self.human, self.no_body), (self.human, self.human)):
            self.refuse(*self.lines(self.law, known), Step(claimed, Rule.RESULT, (0, 1)))
        self.refuse(*self.lines(self.law, self.human), Step(self.body, Rule.RESULT, (1, 0)))
        self.refuse(*self.lines(self.law, self.human), Step(self.body, Rule.RESULT, (0,)))


class RuleThree(Steps):
    """قاعدہ 3: خلف"""

    def setUp(self):
        self.human, self.no_human, self.body = facts("فرضٌ س بشرٌ", "فرضٌ س ليسَ بشرً", "فرضٌ س جسمٌ")

    def test_right(self):
        book = self.accept([self.human, self.no_human], Step(self.body, Rule.SUPPOSE), Step(self.human, Rule.LINE, (), 1),
                           Step(self.no_human, Rule.LINE, (), 2), Step(opposite(self.body), Rule.ABSURD, (0, 1, 2)))
        self.assertEqual(book.rests[-1], {1, 2})                    # مانی ہوئی بات نکل گئی

    def test_supposed_one_side(self):
        """جو مانا وہی اوپر والی سطر سے ٹکرایا"""
        book = self.accept([self.human], Step(self.no_human, Rule.SUPPOSE), Step(self.human, Rule.LINE, (), 1),
                           Step(self.human, Rule.ABSURD, (0, 0, 1)))
        self.assertEqual(book.rests[-1], {1})

    def test_wrong(self):
        given = [self.human, self.body]
        supposed = Step(self.no_human, Rule.SUPPOSE)
        human, body = (Step(fact, Rule.LINE, (), line) for line, fact in enumerate(given, 1))
        self.refuse(given, supposed, human, body, Step(self.human, Rule.ABSURD, (0, 1, 2)))         # ٹکراؤ نہیں
        self.refuse(given, supposed, human, body, Step(opposite(self.body), Rule.ABSURD, (0, 0, 1)))  # مانا کچھ اور تھا
        law, = facts("كللُ بشرٍ جسمٌ")
        found = Step(nameless(kernel.put(law.body, SEEN)), Rule.ONE, (0,), SEEN)
        self.refuse([law], Step(law, Rule.LINE, (), 1), found, supposed,
                    Step(opposite(found.fact), Rule.ABSURD, (1, 2, 2)))                             # یہ مانی ہوئی بات نہیں


class RuleFour(Steps):
    """قاعدہ 4: مان کر نکلا تو «اگر … تو …»"""

    def setUp(self):
        self.human, self.body, self.law, self.back = facts(
            "فرضٌ س بشرٌ", "فرضٌ س جسمٌ", "فرضٌ إنْ س بشرٌ فَ س جسمٌ", "فرضٌ إنْ س جسمٌ فَ س بشرٌ")
        self.start = [self.body], Step(self.human, Rule.SUPPOSE), Step(self.body, Rule.LINE, (), 1)

    def test_right(self):
        book = self.accept(*self.start, Step(self.law, Rule.IF, (0, 1)))
        self.assertEqual(book.rests[-1], {1})

    def test_wrong(self):
        self.refuse(*self.start, Step(self.back, Rule.IF, (0, 1)))              # الٹی شرط
        self.refuse(*self.start, Step(self.body, Rule.IF, (0, 1)))              # شرط ہی غائب
        self.refuse(*self.start, Step(self.law, Rule.IF, (0,)))
        derived = Step(self.body, Rule.EQUAL, (2, 1))
        self.refuse(*self.start, Step(Same(SEEN, SEEN), Rule.SELF), derived,    # جو نکلا ہو وہ شرط نہیں بنتا
                    Step(gate(self.body, opposite(self.body)), Rule.IF, (3, 1)))


class RuleFive(Steps):
    """قاعدہ 5: ایک سے ہر"""

    def setUp(self):
        self.every, self.seen, self.zaid = facts("س بشرٌ", "فرضٌ س بشرٌ", "'زيد' بشرٌ")

    def test_right(self):
        self.accept([self.every], Step(self.every, Rule.LINE, (), 1), Step(self.seen, Rule.ONE, (0,), SEEN),
                    Step(self.every, Rule.EVERY, (1,), SEEN))

    def test_after_condition(self):
        law, once, seen = facts("كللُ بشرٍ بشرٌ", "فرضٌ إنْ س بشرٌ فَ س بشرٌ", "فرضٌ س بشرٌ")
        self.accept([], Step(seen, Rule.SUPPOSE), Step(once, Rule.IF, (0, 0)), Step(law, Rule.EVERY, (1,), SEEN))

    def test_wrong(self):
        every = Step(self.every, Rule.EVERY, (0,), SEEN)
        self.refuse([self.seen], Step(self.seen, Rule.LINE, (), 1), every)      # س پر سطر میں خاص بات کہی گئی
        self.refuse([], Step(self.seen, Rule.SUPPOSE), every)                   # س پر خاص بات مانی گئی
        self.refuse([self.zaid], Step(self.zaid, Rule.LINE, (), 1), Step(self.every, Rule.EVERY, (0,), ZAID))
        self.refuse([self.every], Step(self.every, Rule.LINE, (), 1), Step(self.seen, Rule.ONE, (0,), SEEN),
                    Step(self.every, Rule.EVERY, (1,), HAJAR))                  # ہر کسی اور حرف پر

    def test_letter_left_inside(self):
        """«ہر» کے اندر وہی حرف کھلا رہ جائے تو قدم رد"""
        law, = facts("س (حببٌ) س")
        once = Holds(law.body.name, (SEEN, SEEN))
        half = ForAll(None, Holds(law.body.name, (Bound(0), SEEN)))
        self.refuse([law], Step(law, Rule.LINE, (), 1), Step(once, Rule.ONE, (0,), SEEN), Step(half, Rule.EVERY, (1,), SEEN))


class RuleSix(Steps):
    """قاعدہ 6: برابر کی جگہ برابر"""

    def setUp(self):
        self.same, self.zaid, self.umar, self.both, self.mixed, self.other = facts(
            "'زيد' = 'عمر'", "'زيد' بشرٌ", "'عمر' بشرٌ", "'زيد' (حببٌ) 'زيد'", "'زيد' (حببٌ) 'عمر'", "'بكر' بشرٌ")

    def lines(self, *facts):
        return facts, *(Step(fact, Rule.LINE, (), line) for line, fact in enumerate(facts, 1))

    def test_right(self):
        self.accept(*self.lines(self.same, self.zaid), Step(self.umar, Rule.EQUAL, (0, 1)))
        self.accept(*self.lines(self.same, self.umar), Step(self.zaid, Rule.EQUAL, (0, 1)))     # دوسری طرف سے بھی
        self.accept(*self.lines(self.same, self.both), Step(self.mixed, Rule.EQUAL, (0, 1)))    # ایک جگہ بھی

    def test_itself(self):
        self.accept([], Step(Same(ZAID, ZAID), Rule.SELF))
        self.refuse([], Step(Same(ZAID, SEEN), Rule.SELF))
        self.refuse([], Step(self.zaid, Rule.SELF))

    def test_wrong(self):
        self.refuse(*self.lines(self.same, self.zaid), Step(self.other, Rule.EQUAL, (0, 1)))
        self.refuse(*self.lines(self.zaid, self.zaid), Step(self.umar, Rule.EQUAL, (0, 1)))     # برابری ہے ہی نہیں
        self.refuse(*self.lines(self.same, self.other), Step(self.umar, Rule.EQUAL, (0, 1)))
        self.refuse(*self.lines(opposite(self.same), self.zaid), Step(self.umar, Rule.EQUAL, (0, 1)))

    def test_inside_every(self):
        given, right, wrong = facts("إنْ س بشرٌ فَ س (حببٌ) 'زيد'", "إنْ س بشرٌ فَ س (حببٌ) 'عمر'",
                                    "إنْ س بشرٌ فَ 'عمر' (حببٌ) س")
        same = nameless(Same(ZAID, Individual("عمر", None)))
        self.accept(*self.lines(same, given), Step(right, Rule.EQUAL, (0, 1)))
        self.refuse(*self.lines(same, given), Step(wrong, Rule.EQUAL, (0, 1)))


class Gate(Steps):
    """گیٹ جھوٹا ہو تو اس کی دونوں باتیں سچ ہیں"""

    def setUp(self):
        self.human, self.body, self.other = facts("فرضٌ س بشرٌ", "فرضٌ س جسمٌ", "فرضٌ س حجرٌ")
        self.both = opposite(Nand(self.human, self.body))

    def test_right(self):
        line = Step(self.both, Rule.LINE, (), 1)
        self.accept([self.both], line, Step(self.human, Rule.GATE, (0,)), Step(self.body, Rule.GATE, (0,)))

    def test_wrong(self):
        self.refuse([self.both], Step(self.both, Rule.LINE, (), 1), Step(self.other, Rule.GATE, (0,)))
        one = Nand(self.human, self.body)                           # گیٹ سچ ہو تو کسی ایک کا پتا نہیں چلتا
        self.refuse([one], Step(one, Rule.LINE, (), 1), Step(self.human, Rule.GATE, (0,)))
        self.refuse([one], Step(one, Rule.LINE, (), 1), Step(opposite(self.human), Rule.GATE, (0,)))

    def test_follows_from_the_rules(self):
        """گیٹ الگ قاعدہ نہیں، قاعدہ 3 اور 4 سے خود نکل آتا ہے"""
        human, body = self.human, self.body
        for goal, left, right in ((human, human, body), (body, body, human)):
            steps = [Step(self.both, Rule.LINE, (), 1), Step(opposite(goal), Rule.SUPPOSE), Step(left, Rule.SUPPOSE),
                     Step(right, Rule.SUPPOSE), Step(opposite(right), Rule.ABSURD, (3, 2, 1))]
            if goal is human:
                steps.append(Step(Nand(human, body), Rule.IF, (2, 4)))
            else:                                                   # دوسری بات کے لیے گیٹ کی ترتیب الٹی بنتی ہے
                steps[2:] = [Step(human, Rule.SUPPOSE), Step(Nand(human, body), Rule.IF, (2, 1))]
            steps.append(Step(goal, Rule.ABSURD, (1, len(steps) - 1, 0)))
            self.assertEqual(check({1: (self.both,)}, goal, steps).lines, (1,))


# ================================================================ خراب ثبوت


def small_calc(term):
    """ٹیسٹ کے لیے چھوٹا سا حساب کرنے والا: پورے عدد، + − × ^، تقسیم جب پوری ہو، √ اکیلا، اور «3 < 5» کا سچ جھوٹ۔
    اصل والا Evaluator کے فولڈر میں ہے۔"""
    match term:
        case Holds(_, (one, two)):
            one, two = (value and (int(value.digits.replace("−", "-")) if isinstance(value, Number) else
                                   int(value.value.digits) ** .5) for value in map(small_calc, (one, two)))
            return None if None in (one, two) else one < two
        case Root(inner):
            inner = small_calc(inner)
            if not isinstance(inner, Number) or inner.digits.startswith("−"):
                return None
            whole = round(int(inner.digits) ** .5)
            return Number(str(whole), None) if whole ** 2 == int(inner.digits) else Root(inner)
        case Number(digits):
            return Number(str(int(digits.replace("−", "-"))).replace("-", "−"), None)
        case Negative(inner):
            sign, left, right = "−", Number("0", None), small_calc(inner)
        case Arithmetic(sign, left, right):
            left, right = small_calc(left), small_calc(right)
        case _:
            return None
    if not isinstance(left, Number) or not isinstance(right, Number):
        return None
    left, right = (int(side.digits.replace("−", "-")) for side in (left, right))
    if sign == "÷" and (right == 0 or left % right):
        return None
    if sign == "^" and right < 0:
        return None
    answer = (left + right if sign == "+" else left - right if sign == "−" else left * right if sign == "×" else
              left ** right if sign == "^" else left // right)
    return Number(str(answer).replace("-", "−"), None)


class Sums(Steps):
    """«حساب» والے قدم لکھنے کا سامان"""

    def book(self, calc=small_calc):
        return Checker({}, calc)

    def step(self, source):
        fact, = facts(source)
        return Step(change(fact, lambda part, _: small_calc(part) if part == Negative(Number('5', None)) else None), Rule.SUM)


class SumStep(Sums):
    """«حساب» والا قدم، جو صرف حساب کرنے والے کے ساتھ مانا جاتا ہے"""

    def test_right(self):
        for source in ("2 + 3 = 5", "5 = 2 + 3", "2 + 3 × 4 = 14", "−(2 + 3) = −5", "−5 + 5 = 0", "10 ÷ 5 = 2", "ليسَ 2 = 3"):
            self.book().add(self.step(source))

    def test_wrong(self):
        for source in ("2 + 3 = 6",             # غلط جواب
                       "10 ÷ 0 = 0",            # جواب ہے ہی نہیں
                       "ا + 3 = 5",             # ا معلوم نہیں
                       "2 + 3 = 4 + 1",         # ایک طرف عدد ہونا چاہیے، یہ دو قدموں کی بات ہے
                       "ليسَ 2 = 2",
                       "ليسَ 2 + 2 = 5",        # یہ بھی دو قدموں کی بات ہے
                       "2 = 3", "'زيد' بشرٌ", "ليسَ 'زيد' = 'خالد'"):
            with self.assertRaises(Refused, msg=source):
                self.book().add(self.step(source))

    def test_nobody_to_count(self):
        """حساب کرنے والا نہ ہو تو درست حساب بھی نہیں مانا جاتا"""
        for source in ("2 + 3 = 5", "ليسَ 2 = 3"):
            with self.assertRaises(Refused):
                self.book(None).add(self.step(source))

    def test_wrong_counter(self):
        """جانچنے والا حصہ حساب خود دہراتا ہے، لکھے ہوئے جواب پر بھروسہ نہیں کرتا"""
        with self.assertRaises(Refused):
            self.book(lambda term: Number("7", None)).add(self.step("2 + 3 = 5"))

    def test_needs_no_step(self):
        step = self.step("2 + 3 = 5")
        book = self.book()
        book.add(step)
        with self.assertRaises(Refused):
            book.add(Step(step.fact, Rule.SUM, (0,)))

    def test_whole_proof(self):
        lines = dict(enumerate(((fact,) for fact in facts("ا = 5", "ب = ا + 3")), 1))
        goal, wrong = facts("ب = 8", "ب = 9")
        proof = decide(lines, goal, calc=small_calc).proof
        self.assertEqual(rows_of(proof)[2], "3. 5 + 3 = 8 (حساب)")
        check(lines, goal, proof.steps, small_calc)
        for steps, asked, calc in ((proof.steps, goal, None), (proof.steps, wrong, small_calc)):
            with self.assertRaises(Refused):
                check(lines, asked, steps, calc)

    def test_with_and_without(self):
        """ایک ہی سوال، حساب کرنے والے کے ساتھ اور اس کے بغیر"""
        lines = dict(enumerate(((fact,) for fact in facts("ا = 5", "ب = ا + 3")), 1))
        for source, yes in (("ب = 8", True), ("ليسَ ب = 9", True), ("ب = 9", False)):
            goal, = facts(source)
            self.assertEqual(decide(lines, goal, calc=small_calc).proof is not None, yes, source)
            found = decide(lines, goal)
            self.assertIsNone(found.proof)
            self.assertTrue(found.sums)

    def test_equation_is_not_an_answer(self):
        """«ا + 3 = 8» لکھا ہے مگر ا کا عدد نہیں، تو ایسی دنیا مثال نہیں بنتی جس میں ا کچھ اور ہو"""
        lines = {1: tuple(facts("ا + 3 = 8"))}
        found = decide(lines, *facts("ا = 5"), calc=small_calc)
        self.assertEqual((found.proof, found.world, found.sums), (None, None, True))

    def test_general_laws_stop(self):
        """«س + ص = ص + س» سے حساب کے اندر حساب بنتا نہ چلا جائے"""
        lines = dict(enumerate(((fact,) for fact in facts("س + ص = ص + س", "(س + ص) + ع = س + (ص + ع)")), 1))
        self.assertIsNotNone(decide(lines, *facts("ا + 1 = 1 + ا"), calc=small_calc).proof)
        self.assertIsNone(decide(lines, *facts("ا = ب"), calc=small_calc).proof)

    def test_random(self):
        """اتفاقی حساب: درست جواب مانا جائے، ایک زیادہ والا رد ہو"""
        rng = random.Random(9)
        for _ in range(300):
            term = Number(str(rng.randint(0, 9)), None)
            for _ in range(rng.randint(1, 4)):
                term = Arithmetic(rng.choice("+−×"), term, Number(str(rng.randint(0, 9)), None))
            answer = small_calc(term)
            more = small_calc(Arithmetic("+", answer, Number("1", None)))
            self.book().add(Step(Same(term, answer), Rule.SUM))
            self.book().add(Step(opposite(Same(answer, more)), Rule.SUM))
            for fact in (Same(term, more), opposite(Same(answer, answer))):
                with self.assertRaises(Refused):
                    self.book().add(Step(fact, Rule.SUM))


class NewSigns(Sums):
    """< > ² √ والا «حساب»، اور وہ جواب جو خود جذر ہے"""

    def test_right(self):
        for source in ("5² = 25", "√25 = 5", "3 < 5", "5 > 3", "−5 < 1", "ليسَ 5 < 3", "ليسَ 3 < 3", "1 < √2", "√2 < 2", "ليسَ √2 = 1"):
            self.book().add(self.step(source))

    def test_wrong(self):
        for source in ("5² = 24", "√25 = 4", "√2 = 1", "5 < 3", "3 < 3", "ليسَ 3 < 5",
                       "2 + 2 < 5",             # پہلے جمع کا قدم، پھر چھوٹے کا
                       "ا < 5",                 # ا معلوم نہیں
                       "√(0 − 4) = 2", "ليسَ √2 = √2"):
            with self.assertRaises(Refused, msg=source):
                self.book().add(self.step(source))

    def test_root_is_a_number(self):
        self.assertTrue(is_number(Root(Number("2", None)), small_calc))
        self.assertFalse(is_number(Root(Number("4", None)), small_calc))        # یہ تو 2 ہے
        self.assertFalse(is_number(Root(SEEN), small_calc))
        self.assertFalse(is_number(Root(Number("2", None))))                    # حساب کرنے والے کے بغیر پتا نہیں چلتا

    def test_less_is_not_a_free_word(self):
        """«<» کوئی عام نسبت نہیں: عددوں کی بات حساب سے طے ہوتی ہے، مثال کی دنیا میں من مانی نہیں"""
        lines = {1: tuple(facts("ا = 5"))}
        for source, yes in (("ا > 3", True), ("ليسَ ا < 3", True), ("ا < 3", False)):
            found = decide(lines, *facts(source), calc=small_calc)
            self.assertEqual((found.proof is not None, found.world is not None, found.sums), (yes, not yes, False), source)
        self.assertTrue(decide({1: tuple(facts("ا > 5"))}, *facts("ا > 3"), calc=small_calc).sums)     # یہ لائبریری کا کام ہے


class PiAndLists(Sums):
    """π اور (3، 4)"""

    @staticmethod
    def calc(term):
        """small_calc، جو π اور فہرست کا جواب بھی دیتا ہے"""
        match term:
            case Pi():
                return term
            case Listed(parts):
                parts = tuple(map(PiAndLists.calc, parts))
                return None if None in parts else Listed(parts, None)
            case Arithmetic("+", Listed(one), Listed(two)) if len(one) == len(two):
                return PiAndLists.calc(Listed(tuple(Arithmetic("+", *pair) for pair in zip(one, two)), None))
        return small_calc(term)

    def test_sums(self):
        for source in ("(3، 4) + (1، 2) = (4، 6)", "(1 + 1، 2) = (2، 2)", "ليسَ (3، 4) = (3، 5)", "ليسَ (3، 4) = 3", "ليسَ π = 3"):
            self.book(self.calc).add(self.step(source))

    def test_wrong_sums(self):
        for source in ("(3، 4) + (1، 2) = (4، 5)", "(3، 4) = 3", "ليسَ (3، 4) = (3، 4)", "π = 3", "(ا، 4) = (3، 4)",
                       "ليسَ (0، 0) = 0",                          # صفروں کی فہرست اور 0 پر حساب کچھ نہیں کہتا
                       "ليسَ (0، 0) = (0، 0، 0)"):
            with self.assertRaises(Refused, msg=source):
                self.book(self.calc).add(self.step(source))

    def test_places_are_numbers(self):
        self.assertTrue(is_number(Listed((Number("3", None), Number("4", None)), None), self.calc))
        self.assertTrue(is_number(Pi(None), self.calc))
        self.assertFalse(is_number(Listed((SEEN, Number("4", None)), None), self.calc))
        self.assertFalse(is_number(Pi(None)))

    def test_exchange_inside(self):
        """قاعدہ 6 فہرست کے اندر بھی چلتا ہے"""
        for calc in (None, self.calc):
            for source, yes in (("'ب' (خططٌ) (3، 4)", True), ("'ب' (خططٌ) (4، 3)", False), ("'ب' (خططٌ) (3، 4، 0)", False)):
                one, two, goal = facts("ا = 3", "'ب' (خططٌ) (ا، 4)", source)
                self.assertEqual(decide({1: (one,), 2: (two,)}, goal, calc=calc).proof is not None, yes, source)

    def test_law(self):
        """«ہر س، ص» والی بات فہرست کے اندر کی چیزوں پر لگتی ہے، اور صرف اسی لمبائی کی فہرست پر"""
        law = "إنْ 'ا' (خططٌ) (س، ص) فَ 'ا' (نقطٌ) ص"
        for above, source, yes in (("'ا' (خططٌ) (3، 4)", "'ا' (نقطٌ) 4", True), ("'ا' (خططٌ) (3، 4)", "'ا' (نقطٌ) 3", False),
                                   ("'ا' (خططٌ) (3، 4، 5)", "'ا' (نقطٌ) 4", False), ("'ا' (خططٌ) 4", "'ا' (نقطٌ) 4", False)):
            one, two, goal = facts(law, above, source)
            found = decide({1: (one,), 2: (two,)}, goal, calc=self.calc)
            self.assertEqual((found.proof is not None, found.world is not None), (yes, not yes), (above, source))

    def test_same_place_twice(self):
        """'ا' کی دو الگ جگہیں ہوں تو سطریں ٹکراتی ہیں"""
        given = {1: tuple(facts("'ا' = (0، 1)")), 2: tuple(facts("'ا' = (1، 1)"))}
        self.assertIsNotNone(decide(given, *facts("5 = 6"), calc=self.calc, clashing=True).proof)


class Exchange(Steps):
    """قاعدہ 6: برابر چیز کہیں کہیں بھی رکھی جا سکتی ہے، سب جگہ ضروری نہیں"""

    def test_some_places(self):
        same, before = facts("ا = ب + ا", "ا + ا = 5")
        for source, yes in (("(ب + ا) + ا = 5", True), ("ا + (ب + ا) = 5", True), ("(ب + ا) + (ب + ا) = 5", True), ("ا + ا = 5", True),
                            ("ب + ا = 5", False), ("(ب + ا) + ا = 6", False), ("(ب + ا) × ا = 5", False)):
            after, = facts(source)
            self.assertEqual(exchanged(before, after, same.left, same.right), yes, source)
            steps = Step(same, Rule.LINE, (), 1), Step(before, Rule.LINE, (), 2), Step(after, Rule.EQUAL, (0, 1))
            (self.accept if yes else self.refuse)([same, before], *steps)

    def test_every_shape(self):
        """منفی، جذر، «ہر»، گیٹ اور نسبت کے اندر بھی"""
        same, = facts("ا = ب")
        for one, two in (("−ا = 3", "−ب = 3"), ("√ا = 3", "√ب = 3"), ("ا بشرٌ", "ب بشرٌ"), ("إنْ ا بشرٌ فَ ا جسمٌ", "إنْ ب بشرٌ فَ ا جسمٌ"),
                         ("كللُ بشرٍ (أبوٌ) ا", "كللُ بشرٍ (أبوٌ) ب"), ("ا < 3", "ب < 3")):
            before, after, other = facts(one, two, "ج بشرٌ")
            self.assertTrue(exchanged(before, after, same.left, same.right), one)
            self.assertFalse(exchanged(before, other, same.left, same.right), one)
        self.assertFalse(exchanged(*facts("ا بشرٌ", "ا جسمٌ"), same.left, same.right))
        self.assertFalse(exchanged(*facts("√ا = 3", "−ا = 3"), same.left, same.right))


# ================================================================ لائبریری


SWAP, ZERO_ADDED = facts("س + ص = ص + س", "س + 0 = س")
LAWS = {"ترتیب": Given("گنتی", "ترتیب", SWAP), "صفر": Given("گنتی", "صفر", ZERO_ADDED)}


def swapping(book, known, goal):
    """ٹیسٹ کی چھوٹی لائبریری: صرف «ایک + دو = دو + ایک» جانتی ہے"""
    match goal:
        case Same(Arithmetic("+", one, two), Arithmetic("+", three, four)) if (one, two) == (four, three):
            return [book.equal(book.law("ترتیب", one, two), book.same(goal.left), goal, "جگہ بدلی")]
    return []


COUNTING = Library("گنتی", LAWS, swapping)


class LawStep(Steps):
    """«قانون» والا قدم: صرف جڑی ہوئی لائبریری کا قانون، ہوبہو"""

    def test_right(self):
        Checker({}, laws=laws_of([COUNTING])).add(Step(SWAP, Rule.LAW, (), LAWS["ترتیب"]))

    def test_wrong(self):
        fact, = facts("س + ص = س")
        for laws, step in (((), Step(SWAP, Rule.LAW, (), LAWS["ترتیب"])),                                 # لائبریری جڑی ہی نہیں
                           (laws_of([COUNTING]), Step(fact, Rule.LAW, (), LAWS["ترتیب"])),                 # قانون میں یہ نہیں لکھا
                           (laws_of([COUNTING]), Step(fact, Rule.LAW, (), Given("گنتی", "ترتیب", fact))),   # گھڑا ہوا قانون
                           (laws_of([COUNTING]), Step(SWAP, Rule.LAW)),
                           (laws_of([COUNTING]), Step(SWAP, Rule.LAW, (0,), LAWS["ترتیب"]))):
            with self.assertRaises(Refused):
                Checker({}, laws=laws).add(step)


class WithLibrary(unittest.TestCase):
    def ask(self, *lines, libraries=(COUNTING,)):
        *above, goal = facts(*lines)
        return decide({line: (fact,) for line, fact in enumerate(above, 1)}, goal, calc=small_calc, libraries=libraries)

    def test_asked(self):
        found = self.ask("ا + ب = ب + ا")
        self.assertEqual(rows_of(found.proof), ["1. ا + ب = ب + ا (گنتی: جگہ بدلی)"])
        self.assertEqual([step.rule for step in found.proof.steps], [Rule.LAW, Rule.ONE, Rule.ONE, Rule.SELF, Rule.EQUAL])
        self.assertTrue(self.ask("ا + ب = ب + ا", libraries=()).sums)
        self.assertTrue(self.ask("ا + ب = ا").sums)                             # لائبریری یہ نہیں جانتی

    def test_with_the_language(self):
        """لائبریری کی دی ہوئی بات زبان کے اپنے قاعدوں کے ساتھ چلتی ہے"""
        lines = "إنْ ا + ب = ب + ا فَ 'زيد' بشرٌ", "'زيد' بشرٌ"
        self.assertIsNone(self.ask(*lines).proof)       # یہ لائبریری صرف وہی بتاتی ہے جو پوچھی جائے
        telling = Library("گنتی", LAWS, lambda book, known, goal: [book.law("ترتیب", *(Constant(letter, None) for letter in "اب"))])
        self.assertIsNotNone(self.ask(*lines, libraries=(telling,)).proof)

    def test_lying(self):
        """لائبریری غلط قدم لکھے تو جواب «ثابت» نہیں ہوتا"""
        lies = (lambda book, known, goal: [book.write(Rule.SUM, goal)],
                lambda book, known, goal: [book.write(Rule.LAW, goal, (), Given("گنتی", "ترتیب", goal))],
                lambda book, known, goal: [book.write(Rule.LINE, goal, (), 1)],
                lambda book, known, goal: [book.equal(book.law("ترتیب", goal.left, goal.right), book.same(goal.left), goal)],
                lambda book, known, goal: [book.suppose(goal)])                   # مان کر چھوڑ دیا
        for lie in lies:
            self.assertIsNone(self.ask("ا + ب = ا", libraries=(Library("گنتی", LAWS, lie),)).proof)

    def test_two_libraries(self):
        """ایک کی دی ہوئی بات دوسری کو نظر آتی ہے"""
        one, two, law = facts("ا + ب = 5", "ا + ج = 6", "إنْ ا + ب = 5 فَ ا + ج = 6")
        first = Library("پہلی", {"ق": Given("پہلی", "ق", one)}, lambda book, known, goal: [book.law("ق")])
        second = Library("دوسری", {"ق": Given("دوسری", "ق", law)},
                         lambda book, known, goal: [book.result(book.law("ق"), known[one])] if one in known else [])
        self.assertIsNotNone(decide({}, two, calc=small_calc, libraries=(second, first)).proof)
        self.assertIsNone(decide({}, two, calc=small_calc, libraries=(second,)).proof)

    def test_not_asked_without_need(self):
        """جس پروگرام میں حرفوں والا حساب نہیں اس میں لائبریری بلائی نہیں جاتی، پڑھی بھی نہیں جاتی"""
        class Watching(Judge):
            calc, asked = staticmethod(small_calc), 0

            @property
            def libraries(self):
                type(self).asked += 1
                return (COUNTING,)

        for source, asked in (("كللُ بشرٍ جسمٌ\n'زيد' بشرٌ\nإذنْ 'زيد' جسمٌ\n2 + 3 = 5 ؟", False), ("ا + ب = ب + ا ؟", True)):
            Watching.asked = 0
            court = Watching(elaborate(source))
            court.run()
            self.assertEqual(Watching.asked > 0, asked, source)
        self.assertEqual(court.verdicts[-1].answer, YES)


class BookSteps(unittest.TestCase):
    """لائبریری کی کاپی کا ہر کام، اور جو نکلا وہ جانچنے والے سے گزرتا ہے"""

    def setUp(self):
        human, law, five, self.body, self.other, self.when, self.denied = facts(
            "'زيد' بشرٌ", "إنْ 'زيد' بشرٌ فَ 'زيد' جسمٌ", "ا = 5", "'زيد' جسمٌ", "'خالد' بشرٌ", "إنْ 'خالد' بشرٌ فَ 'زيد' بشرٌ", "'زيد' ليسَ بشرً")
        self.lines = {1: (human,), 2: (law,), 3: (five,)}
        self.search = Search(self.lines, None, 1000, small_calc, (COUNTING,))
        self.book = Book(self.search, COUNTING)
        self.at = {line: self.search.write(Rule.LINE, fact, (), line) for line, (fact,) in self.lines.items()}

    def proof(self, at):
        return check(self.lines, self.book[at], kernel.trim(self.search.steps, at), small_calc, laws_of([COUNTING]))

    def test_result_and_both(self):
        body = self.book.result(self.at[2], self.at[1], note="شرط پوری ہے")
        self.assertEqual(self.book[body], self.body)
        both = self.book.both(self.at[1], body)
        self.assertEqual(self.book[both], opposite(Nand(self.lines[1][0], self.body)))
        self.assertEqual(proof_rows(self.proof(both))[-1], ("'زيد' جسم ہے", "گنتی: شرط پوری ہے، قدم 1 اور 2"))    # بغیر note والا نہیں دکھتا

    def test_equal_and_sum(self):
        whole, = facts("ا + 3 = 5 + 3")
        at = self.book.equal(self.at[3], self.book.same(whole.left), whole, "ا کی جگہ 5")
        done = self.book.equal(self.book.sum(*facts("5 + 3 = 8")), at, *facts("ا + 3 = 8"), "حساب")
        self.assertEqual(proof_rows(self.proof(done)), [("ا = 5", "سطر 3"), ("ا + 3 = 5 + 3", "گنتی: ا کی جگہ 5، قدم 1"), ("ا + 3 = 8", "حساب، قدم 2")])

    def test_suppose(self):
        supposed = self.book.suppose(self.other)
        with self.assertRaises(Refused):                # مانی ہوئی بات کھلی رہ گئی
            self.proof(supposed)
        when = self.book.when(supposed, self.at[1])
        self.assertEqual(self.book[when], self.when)
        self.proof(when)
        denied = self.book.suppose(self.denied)
        self.assertEqual(self.book[at := self.book.absurd(denied, denied, self.at[1])], self.lines[1][0])
        self.proof(at)

    def test_plain_steps_once(self):
        """قانون، حساب اور «ہر چیز اپنے برابر ہے» بار بار نہیں لکھے جاتے"""
        three = Number("3", None)
        for write in (lambda: self.book.law("صفر", three), lambda: self.book.sum(*facts("2 + 3 = 5")), lambda: self.book.same(three)):
            self.assertEqual(write(), write())
        self.assertEqual(self.book[self.book.law("صفر", three)], *facts("3 + 0 = 3"))

    def test_bigger_is_read_from_the_letter(self):
        """«0 < ا» لائبریری کے قدم میں «ا > 0» دکھایا جاتا ہے"""
        zero, letter = Number("0", None), Constant("ا", None)
        self.assertEqual(text(self.book[self.book.write(Rule.SUM, less(zero, letter), note="کوئی وجہ")]), "ا > 0")
        self.assertEqual(text(self.book[self.book.write(Rule.SUM, less(letter, zero), note="کوئی وجہ")]), "ا < 0")


def true_at(node, world, given, stack=()):
    """Kernel کی شکل کا مطلب، kernel.py کے truth سے الگ لکھا ہوا۔ given کھلے ویری ایبل کی چیزیں ہیں۔"""
    def thing(term):
        if isinstance(term, Bound):
            return stack[term.index]
        return given[term.letter] if isinstance(term, Variable) else world["names"][
            term.letter if isinstance(term, Constant) else term.name]

    match node:
        case ForAll(_, body):
            return all(true_at(body, world, given, (one, *stack)) for one in world["things"])
        case Nand(left, right):
            return not (true_at(left, world, given, stack) and (right is None or true_at(right, world, given, stack)))
        case Holds(name, sides):
            return tuple(map(thing, sides)) in world[name.text]
        case Same(left, right):
            return thing(left) == thing(right)


def random_lines(rng, count, depth):
    """بے ترتیب سطریں، سطر نمبر سے بات"""
    return dict(enumerate(((fact,) for fact in facts(*(random_statement(rng, rng.randrange(depth + 1))
                                                       for _ in range(count)))), 1))


def random_proofs(rng, count):
    """(سطریں، بات، ثبوت) جن میں ثبوت ایک سے زیادہ قدم کا ہے"""
    while count:
        *_, goal = lines = list(random_lines(rng, rng.randrange(2, 5), 2).values())
        lines = dict(enumerate(lines[:-1], 1))
        proof = decide(lines, goal[0], kernel.LIMITS[:1]).proof
        if proof and len(proof.steps) > 1:
            count -= 1
            yield lines, goal[0], proof


class Spoiled(unittest.TestCase):
    """خراب ثبوت سیدھے جانچنے والے حصے کو"""

    def setUp(self):
        *given, self.goal, self.false = facts("كللُ بشرٍ حييٌ", "كللُ حييٍ جسمٌ", "'زيد' بشرٌ", "'زيد' جسمٌ", "'عمر' جسمٌ")
        self.lines = {line: (fact,) for line, fact in enumerate(given, 1)}
        self.proof = decide(self.lines, self.goal).proof

    def refused(self, steps, goal=None, lines=None):
        with self.assertRaises(Refused):
            check(self.lines if lines is None else lines, goal or self.goal, steps)

    def test_good_one(self):
        self.assertEqual(self.proof.lines, (1, 2, 3))
        self.assertEqual(check(self.lines, self.goal, self.proof.steps), self.proof)

    def test_missing_step(self):
        steps = self.proof.steps
        for at in range(len(steps)):
            self.refused(steps[:at] + steps[at + 1:])

    def test_missing_line(self):
        for line in self.lines:
            self.refused(self.proof.steps, lines={at: facts for at, facts in self.lines.items() if at != line})

    def test_other_goal(self):
        self.refused(self.proof.steps, goal=self.false)
        *most, final = self.proof.steps
        self.refused([*most, Step(self.false, final.rule, final.uses, final.extra)], goal=self.false)

    def test_open_supposition(self):
        self.refused([Step(self.goal, Rule.SUPPOSE)])
        self.refused([])

    def test_goal_not_last(self):
        self.refused([*self.proof.steps, Step(self.lines[3][0], Rule.LINE, (), 3)])

    def test_circle(self):
        """قدم اپنے آپ پر یا آگے والے پر کھڑا نہیں ہو سکتا"""
        self.refused([Step(self.goal, Rule.GATE, (0,))])
        self.refused([Step(self.goal, Rule.EQUAL, (0, 1)), Step(self.goal, Rule.EQUAL, (0, 0))])

    def test_broken_search(self):
        """ڈھونڈنے والا حصہ جھوٹا ثبوت لائے تب بھی کچھ غلط ثابت نہیں ہوتا"""
        for steps in ([Step(self.false, Rule.SUPPOSE)], [Step(self.false, Rule.LINE, (), 3)], []):
            with patch.object(Search, "run", lambda search: steps):
                found = decide(self.lines, self.false)
                self.assertIsNone(found.proof)
                self.assertIsNotNone(found.world)

    def test_random(self):
        """اصل ثبوتوں میں ایک ایک جگہ بگاڑ۔ جو بگڑا ہوا قدم پھر بھی مان لیا جائے وہ ہر دنیا میں سچ ہونا چاہیے"""
        rng = random.Random(1)
        count = Counter()
        for lines, goal, proof in random_proofs(rng, 500):
            steps = list(proof.steps)
            pool = [step.fact for step in steps] + [opposite(step.fact) for step in steps]
            for _ in range(10):
                at = rng.randrange(len(steps))
                old = steps[at]
                new = [Step(rng.choice(pool), old.rule, old.uses, old.extra),
                       Step(old.fact, rng.choice(list(Rule)), old.uses, old.extra),
                       Step(old.fact, old.rule, tuple(rng.randrange(at + 1) for _ in old.uses), old.extra),
                       Step(old.fact, old.rule, old.uses, rng.choice((1, 2, SEEN, HAJAR, ZAID, None)))][rng.randrange(4)]
                spoiled = [*steps[:at], new, *steps[at + 1:]]
                book = Checker(lines)
                try:
                    for step in spoiled:
                        book.add(step)
                except Refused:
                    count["رد"] += 1
                    continue
                count["درست"] += 1
                for _ in range(12):
                    self.right_everywhere(book, random_world(rng), rng, count)
        self.assertGreater(count["رد"], 2500)
        self.assertGreater(count["دیکھا"], 10000)

    def right_everywhere(self, book, world, rng, count):
        """جن باتوں پر قدم کھڑا ہے وہ سچ ہوں تو قدم بھی سچ ہو"""
        letters = {part.letter for step in book.steps for part in kernel.variables(step.fact)}
        given = {letter: rng.choice(world["things"]) for letter in letters}
        truths = [true_at(step.fact, world, given) for step in book.steps]
        for at, rest in enumerate(book.rests):
            if all(truths[one] for one in rest):
                count["دیکھا"] += 1
                self.assertTrue(truths[at], text(book.steps[at].fact))


# ================================================================ چار فیصلے


class Questions(unittest.TestCase):
    """فیصلہ 1: ہاں، نہیں، معلوم نہیں"""

    LINES = "كللُ بشرٍ جسمٌ", "كللُ حجرٍ ليسَ بشرً", "'زيد' بشرٌ"

    def test_yes(self):
        verdict = last(*self.LINES, "'زيد' جسمٌ ؟")
        self.assertEqual((verdict.answer, verdict.proof.lines), (YES, (1, 3)))

    def test_no(self):
        verdict = last(*self.LINES, "'زيد' حجرٌ ؟")
        self.assertEqual((verdict.answer, verdict.proof.lines), (NO, (2, 3)))
        self.assertEqual(text(verdict.proof.steps[-1].fact), "'زيد' حجر نہیں ہے")

    def test_unknown_is_not_no(self):
        for question in ("'عمر' جسمٌ ؟", "'عمر' ليسَ جسمً ؟", "كللُ جسمٍ بشرٌ ؟", "'زيد' علمٌ ؟"):
            verdict = last(*self.LINES, question)
            self.assertEqual((verdict.answer, verdict.proof), (UNKNOWN, None), question)
            self.assertTrue(verdict.notes)

    def test_question_adds_nothing(self):
        self.assertEqual(answers("'زيد' بشرٌ ؟", "'زيد' بشرٌ ؟"), [UNKNOWN, UNKNOWN])

    def test_not_from_a_supposition(self):
        """عارضی فرض سے جواب نہیں بنتا، پکی سطر سے بنتا ہے"""
        self.assertEqual(answers("كللُ بشرٍ جسمٌ", "فرضٌ 'زيد' بشرٌ", "إذنْ 'زيد' جسمٌ", "'زيد' جسمٌ ؟"), [PROVED, UNKNOWN])

    def test_finished_proof_is_used(self):
        """کھلے ثبوت کا نتیجہ ابھی فرض پر کھڑا ہے۔ نیا فرضٌ آئے تو وہ ثبوت بند ہے"""
        proof = "كللُ بشرٍ حييٌ", "كللُ حييٍ جسمٌ", "فرضٌ س بشرٌ", "إذنْ س جسمٌ"
        self.assertEqual(answers(*proof, "كللُ بشرٍ جسمٌ ؟"), [PROVED, YES])


class Boundaries(unittest.TestCase):
    """فیصلہ 2: ثبوت فرضٌ سے شروع، آخری إذنْ پر ختم"""

    LINES = "كللُ بشرٍ حييٌ", "كللُ حييٍ جسمٌ"

    def test_two_steps(self):
        found = judge("\n".join((*self.LINES, "فرضٌ س بشرٌ", "إذنْ س حييٌ", "إذنْ س جسمٌ")))
        *_, first, second = found.verdicts
        self.assertEqual((first.answer, first.proof.lines), (PROVED, (1, 3)))
        self.assertEqual((second.answer, second.proof.lines), (PROVED, (2, 4)))
        self.assertIsNone(first.general)
        self.assertEqual(text(second.general), "ہر س: اگر س بشر ہے تو س جسم ہے")
        self.assertEqual(found.errors, [])

    def test_result_afterwards(self):
        """بند ثبوت کا نتیجہ آگے کام آتا ہے، اور ثبوت میں اصل سطریں لکھی آتی ہیں"""
        verdict = last(*self.LINES, "فرضٌ س بشرٌ", "إذنْ س جسمٌ", "فرضٌ 'زيد' بشرٌ", "إذنْ 'زيد' جسمٌ")
        self.assertEqual(verdict.proof.lines, (4, 5))

    def test_supposition_does_not_leak(self):
        """پرانے ثبوت کا فرض نئے ثبوت میں نہیں چلتا"""
        self.assertEqual(answers(*self.LINES, "فرضٌ س بشرٌ", "إذنْ س جسمٌ", "فرضٌ س حجرٌ", "إذنْ س جسمٌ"), [PROVED, REFUSED])

    def test_together(self):
        """لگاتار فرضٌ سب ایک ہی ثبوت کے ہیں"""
        verdict = last("إنْ س (كبرٌ) ص فَ إنْ ص (كبرٌ) ع فَ س (كبرٌ) ع", "فرضٌ س (كبرٌ) ص", "فرضٌ ص (كبرٌ) ع", "إذنْ س (كبرٌ) ع")
        self.assertEqual((verdict.answer, verdict.proof.lines), (PROVED, (1, 2, 3)))
        self.assertEqual(text(verdict.general), "ہر س، ص، ع: اگر س (كبر) ص ہے تو اگر ص (كبر) ع ہے تو س (كبر) ع ہے")

    def test_unused_supposition(self):
        """جو فرض کام نہیں آیا وہ آخری بات میں شرط نہیں بنتا"""
        verdict = last(*self.LINES, "فرضٌ س بشرٌ", "فرضٌ س حجرٌ", "إذنْ س جسمٌ")
        self.assertEqual(text(verdict.general), "ہر س: اگر س بشر ہے تو س جسم ہے")

    def test_without_supposition(self):
        verdict = last(*self.LINES, "إذنْ كللُ بشرٍ جسمٌ")
        self.assertEqual((verdict.answer, verdict.proof.lines, verdict.general), (PROVED, (1, 2), None))

    def test_absurd(self):
        """خلف: نتیجے کا الٹ مان کر ٹکراؤ۔ فرض کا ٹکراؤ غلطی نہیں"""
        found = judge("كللُ بشرٍ ليسَ حجرً\n'زيد' بشرٌ\nفرضٌ 'زيد' حجرٌ\nإذنْ 'زيد' ليسَ بشرً\nإذنْ 'زيد' ليسَ حجرً")
        self.assertEqual(found.errors, [])
        self.assertIn("فرض سطر 1 اور 2 کے خلاف ہے", found.verdicts[2].notes[0])
        self.assertEqual([verdict.answer for verdict in found.verdicts[3:]], [PROVED, PROVED])

    def test_nothing_leaks_out_of_absurd(self):
        """ٹکراؤ والے فرض سے ہر بات نکل آتی ہے، مگر ثبوت بند ہونے کے بعد اس میں سے کچھ نہیں بچتا"""
        lines = "'زيد' بشرٌ", "فرضٌ 'زيد' ليسَ بشرً", "إذنْ 'عمر' حجرٌ", "فرضٌ س جسمٌ", "إذنْ 'عمر' حجرٌ", "'عمر' حجرٌ ؟"
        self.assertEqual(answers(*lines), [PROVED, REFUSED, UNKNOWN])


class Clashes(unittest.TestCase):
    """فیصلہ 3: ٹکراؤ پر ایرر، سطر نمبروں کے ساتھ"""

    def test_two_lines(self):
        self.assertEqual(errors("'زيد' بشرٌ", "'زيد' ليسَ بشرً"),
                         ["سطر 2: یہ حکم سطر 1 کے خلاف ہے، سب ایک ساتھ سچ نہیں ہو سکتے۔ ان میں سے ایک بدلیں"])

    def test_three_lines(self):
        error, = errors("كللُ بشرٍ جسمٌ", "كللُ حجرٍ حجرٌ", "'زيد' بشرٌ", "'زيد' ليسَ جسمً")
        self.assertIn("سطر 4: یہ حکم سطر 1 اور 3 کے خلاف ہے", error)

    def test_definition(self):
        error, = errors("'زيد' بشرٌ", "'زيد' ليسَ نطقً", "بشرٌ : جسمٌ + نطقٌ")
        self.assertIn("سطر 2: یہ حکم سطر 1 اور 3 کے خلاف ہے", error)

    def test_against_itself(self):
        error, = errors("ليسَ 'زيد' = 'زيد'")
        self.assertIn("سطر 1: یہ حکم خود اپنے خلاف ہے", error)

    def test_result_shown_by_its_lines(self):
        """ثابت ہوئے نتیجے سے ٹکراؤ ہو تو وہ اصل سطریں آتی ہیں جن سے نتیجہ نکلا تھا"""
        error, = errors("كللُ بشرٍ حييٌ", "كللُ حييٍ جسمٌ", "فرضٌ س بشرٌ", "إذنْ س جسمٌ", "فرضٌ س حجرٌ", "إذنْ س حجرٌ",
                        "'زيد' بشرٌ", "'زيد' ليسَ جسمً")
        self.assertIn("سطر 8: یہ حکم سطر 1، 2 اور 7 کے خلاف ہے", error)

    def test_checking_goes_on(self):
        """ٹکرانے والی سطر چھوڑ دی جاتی ہے، ورنہ دو الٹ سطروں سے ہر بات ثابت ہو جاتی"""
        found = judge("'زيد' بشرٌ\n'زيد' ليسَ بشرً\nكللُ بشرٍ جسمٌ\nإذنْ 'زيد' جسمٌ\nإذنْ 'عمر' حجرٌ")
        self.assertEqual([verdict.line for verdict in found.verdicts], [1, 3, 4, 5])
        self.assertEqual([verdict.answer for verdict in found.verdicts[2:]], [PROVED, UNKNOWN])
        self.assertIn("سطر 2 غلطی کی وجہ سے شامل نہیں ہوئی", found.verdicts[-1].notes[0])

    def test_no_clash(self):
        """کوئی بشر نہ ہو تو دونوں سطریں سچ ہیں"""
        self.assertEqual(errors("كللُ بشرٍ جسمٌ", "كللُ بشرٍ ليسَ جسمً"), [])
        self.assertEqual(len(errors("كللُ بشرٍ جسمٌ", "كللُ بشرٍ ليسَ جسمً", "ليسَ س ليسَ بشرً")), 1)

    def test_different_names_may_be_one_thing(self):
        self.assertEqual(errors("'زيد' بشرٌ", "'عمر' ليسَ بشرً"), [])
        self.assertEqual(len(errors("'زيد' بشرٌ", "'عمر' ليسَ بشرً", "'زيد' = 'عمر'")), 1)


class Order(unittest.TestCase):
    """فیصلہ 4: نتیجہ اوپر والی سطروں سے، تعریف کہیں بھی"""

    def test_claim_below(self):
        found = judge("كللُ بشرٍ جسمٌ\nإذنْ 'زيد' جسمٌ\n'زيد' بشرٌ\nإذنْ 'زيد' جسمٌ")
        self.assertEqual([v.answer for v in found.verdicts if v.answer], [REFUSED, PROVED])
        self.assertEqual([str(error) for error in found.errors],
                         ["سطر 2: یہ نتیجہ اوپر کی سطروں سے نہیں نکلتا۔ یہ سطر 3 سے نکلتا ہے، مگر وہ نیچے ہے۔ "
                          "اسے اس سطر سے اوپر لکھیں"])

    def test_definition_below(self):
        verdict = last("'زيد' بشرٌ", "إذنْ 'زيد' نطقٌ", "بشرٌ : جسمٌ + نطقٌ")
        self.assertEqual(verdict.role, Role.DEFINITION)
        self.assertEqual(answers("'زيد' بشرٌ", "إذنْ 'زيد' نطقٌ", "بشرٌ : جسمٌ + نطقٌ"), [PROVED])

    def test_question(self):
        self.assertEqual(answers("'زيد' بشرٌ ؟", "'زيد' بشرٌ", "'زيد' بشرٌ ؟"), [UNKNOWN, YES])

    def test_refused_result_is_not_used(self):
        self.assertEqual(answers("كللُ بشرٍ جسمٌ", "إذنْ 'زيد' بشرٌ", "إذنْ 'زيد' جسمٌ"), [REFUSED, REFUSED])


# ================================================================ باقی باتیں


class Meanings(unittest.TestCase):
    def test_equality(self):
        verdict = last("'زيد' = 'عمر'", "'زيد' بشرٌ", "إذنْ 'عمر' بشرٌ")
        self.assertEqual((verdict.answer, verdict.proof.lines), (PROVED, (1, 2)))
        self.assertEqual(answers("'زيد' بشرٌ", "إذنْ 'عمر' بشرٌ"), [REFUSED])

    def test_equality_chain(self):
        lines = "ا = ب", "'زيد' = ب", "'زيد' = 'عمر'"
        self.assertEqual(answers(*lines, "إذنْ 'عمر' = ا", "إذنْ ا = ا", "إذنْ 'عمر' = 'بكر'"), [PROVED, PROVED, REFUSED])

    def test_transitive(self):
        lines = "'زيد' (كبرٌ) 'عمر'", "'عمر' (كبرٌ) 'بكر'", "إنْ س (كبرٌ) ص فَ إنْ ص (كبرٌ) ع فَ س (كبرٌ) ع"
        self.assertEqual(answers(*lines, "إذنْ 'زيد' (كبرٌ) 'بكر'", "إذنْ 'بكر' (كبرٌ) 'زيد'"), [PROVED, REFUSED])

    def test_three_sides(self):
        lines = "إنْ س (وسطٌ) ص ، ع فَ س (وسطٌ) ع ، ص", "'زيد' (وسطٌ) 'عمر' ، 'بكر'"
        self.assertEqual(answers(*lines, "إذنْ 'زيد' (وسطٌ) 'بكر' ، 'عمر'", "إذنْ 'عمر' (وسطٌ) 'زيد' ، 'بكر'"), [PROVED, REFUSED])

    def test_letters_do_not_matter(self):
        """«ہر س» اور «ہر ص» والی بات ایک ہی ہے"""
        one, two = facts("إنْ س (كبرٌ) ص فَ ص (صغرٌ) س", "إنْ ع (كبرٌ) س فَ س (صغرٌ) ع")
        self.assertEqual(one, two)
        self.assertEqual(answers("إنْ س بشرٌ فَ س جسمٌ", "إذنْ إنْ ص بشرٌ فَ ص جسمٌ"), [PROVED])

    def test_existence(self):
        """«کوئی بشر جسم ہے» تب نکلتا ہے جب بشر کا ہونا لکھا ہو"""
        lines, result = ("كللُ بشرٍ جسمٌ",), "إذنْ ليسَ كللُ بشرٍ ليسَ جسمً"
        self.assertEqual(answers(*lines, result), [REFUSED])
        self.assertEqual(last(*lines, result).notes[0],
                         "اس کے لیے یہ بھی چاہیے کہ ایسی کوئی چیز موجود ہو، اوپر لکھیں: ليسَ س ليسَ بشرً")
        self.assertEqual(answers(*lines, "ليسَ س ليسَ بشرً", result), [PROVED])
        self.assertEqual(answers(*lines, "'زيد' بشرٌ", result), [PROVED])

    def test_something_exists(self):
        """کم از کم ایک چیز ہے: سب بشر ہوں تو کوئی بشر بھی ہے"""
        self.assertEqual(answers("س بشرٌ", "إذنْ ليسَ س ليسَ بشرً"), [PROVED])

    def test_opposite_follows(self):
        """نتیجے کا الٹ نکلتا ہو تو وجہ میں وہی آتا ہے، ثبوت کے ساتھ"""
        verdict = last("كللُ بشرٍ ليسَ حجرً", "'زيد' بشرٌ", "إذنْ 'زيد' حجرٌ")
        self.assertEqual((verdict.answer, verdict.notes), (REFUSED, ("اس کا الٹ نکلتا ہے: 'زيد' حجر نہیں ہے",)))
        self.assertEqual(verdict.proof.lines, (1, 2))

    def test_example(self):
        verdict = last("كللُ بشرٍ جسمٌ", "'زيد' جسمٌ", "إذنْ 'زيد' بشرٌ")
        self.assertIn("مثال: 'زيد' بشر نہیں، جسم ہے", verdict.notes[0])
        self.assertIsNone(verdict.proof)

    def test_arithmetic_is_left(self):
        for lines in (("إذنْ 2 + 2 = 4",), ("ا = 5", "إذنْ ا + 1 = 6"), ("إذنْ ليسَ 2 = 3",)):
            self.assertEqual(answers(*lines), [LATER], lines)
        self.assertEqual(answers("2 + 2 = 4 ؟"), [LATER])
        self.assertEqual(answers("إذنْ 2 = 2.0", "إذنْ 2 + 3 = 2 + 3"), [PROVED, PROVED])     # یہ حساب کے بغیر بھی سچ ہے

    def test_value_question_is_left(self):
        """قیمت کا سوال Evaluator کا ہے"""
        verdict = last("ا = 5", "ا + 3 ؟")
        self.assertEqual((verdict.role, verdict.answer, verdict.notes), (Role.ASK, LATER, ("قیمت Evaluator نکالے گا",)))

    def test_after_arithmetic(self):
        """جو نتیجہ حساب والے نتیجے پر کھڑا ہو وہ بھی ابھی طے نہیں"""
        verdict = last("ا = 5", "إنْ ا + 1 = 6 فَ 'زيد' بشرٌ", "إذنْ ا + 1 = 6", "إذنْ 'زيد' بشرٌ")
        self.assertEqual(verdict.answer, LATER)

    def test_endless(self):
        """ہر بشر سے بڑا کوئی بشر: چیزیں کبھی ختم نہیں ہوتیں، تلاش بھی نہیں۔ تب «نہیں» نہیں، «معلوم نہیں» آتا ہے"""
        lines = ("إنْ س (كبرٌ) ص فَ إنْ ص (كبرٌ) ع فَ س (كبرٌ) ع", "س ليسَ (كبرً) س", "'زيد' بشرٌ",
                 "إنْ س بشرٌ فَ ليسَ ص ليسَ (كبرً) س", "إنْ س (كبرٌ) ص فَ س بشرٌ")
        verdict = last(*lines, "إذنْ 'زيد' جسمٌ")
        self.assertEqual((verdict.answer, verdict.world), (UNKNOWN, None))
        self.assertIn("یہ بھی طے نہیں ہوا", verdict.notes[0])
        self.assertEqual(last(*lines, "ليسَ ص ليسَ (كبرً) 'زيد' ؟").answer, YES)

    def test_broken_line(self):
        """غلطی والی سطر کے نیچے کا نتیجہ رد نہیں ہوتا، معلوم نہیں رہتا"""
        found = judge("كللُ بشرٍ جسمٌ\nبشرٌ جسمٌ\nإذنْ 'زيد' جسمٌ")
        self.assertEqual(found.verdicts[-1].answer, UNKNOWN)
        self.assertEqual([error.line for error in found.errors], [2])

    def test_broken_supposition(self):
        """خراب سطر کے بعد پرانا فرض نئے ثبوت میں نہیں ملتا"""
        found = judge("فرضٌ س بشرٌ\nإذنْ س بشرٌ\nفرضٌ س س حجرٌ\nإذنْ س بشرٌ")
        self.assertEqual([v.answer for v in found.verdicts if v.answer], [PROVED, UNKNOWN])


# ================================================================ وَ اور أوْ


class AndOr(unittest.TestCase):
    def test_or_leaves_the_other(self):
        """یا بشر یا پتھر، پتھر نہیں، تو بشر: ثبوت دونوں سطروں سے بنتا ہے"""
        lines = "'زيد' بشرٌ أوْ حجرٌ", "'زيد' ليسَ حجرً"
        verdict = last(*lines, "إذنْ 'زيد' بشرٌ")
        self.assertEqual((verdict.answer, verdict.proof.lines), (PROVED, (1, 2)))
        self.assertEqual(rows_of(verdict.proof), ["1. 'زيد' بشر ہے یا 'زيد' حجر ہے (سطر 1)", "2. 'زيد' حجر نہیں ہے (سطر 2)",
                                                  "3. 'زيد' بشر ہے (قاعدہ 2، قدم 1 اور 2)"])
        self.assertEqual(last(*lines, "'زيد' حجرٌ ؟").answer, NO)
        self.assertEqual(last("'زيد' بشرٌ أوْ حجرٌ", "'زيد' ليسَ بشرً", "'زيد' حجرٌ ؟").answer, YES)

    def test_or_does_not_choose(self):
        """دونوں باتیں ممکن ہوں تو کسی ایک کو نہیں چنتا"""
        for asked in ("'زيد' بشرٌ", "'زيد' حجرٌ", "'زيد' ليسَ بشرً"):
            self.assertEqual(answers("'زيد' بشرٌ أوْ حجرٌ", asked + " ؟"), [UNKNOWN])
            self.assertEqual(answers("'زيد' بشرٌ أوْ حجرٌ", "إذنْ " + asked), [REFUSED])

    def test_or_both_may_be(self):
        """أوْ میں دونوں سچ ہو سکتے ہیں۔ ایک ہی سچ ہو سکتا ہو تو وہ الگ سطر میں لکھا جاتا ہے"""
        lines = "'زيد' بشرٌ أوْ كتبٌ", "'زيد' بشرٌ"
        self.assertEqual(answers(*lines, "'زيد' ليسَ كتبً ؟"), [UNKNOWN])
        self.assertEqual(errors(*lines, "'زيد' كتبٌ"), [])
        self.assertEqual(answers(*lines, "إنْ 'زيد' بشرٌ فَ 'زيد' ليسَ كتبً", "'زيد' ليسَ كتبً ؟"), [YES])

    def test_or_of_three(self):
        lines = "'زيد' بشرٌ أوْ حجرٌ أوْ شجرٌ", "'زيد' ليسَ حجرً"
        self.assertEqual(answers(*lines, "'زيد' بشرٌ أوْ شجرٌ ؟", "'زيد' بشرٌ ؟"), [YES, UNKNOWN])
        self.assertEqual(answers(*lines, "'زيد' ليسَ شجرً", "إذنْ 'زيد' بشرٌ"), [PROVED])

    def test_or_from_one(self):
        """ایک حصہ سچ ہو تو أوْ والی بات سچ ہے"""
        self.assertEqual(answers("'زيد' بشرٌ", "إذنْ 'زيد' حجرٌ أوْ بشرٌ"), [PROVED])
        self.assertEqual(answers("'زيد' ليسَ بشرً", "'زيد' ليسَ حجرً", "'زيد' بشرٌ أوْ حجرٌ ؟"), [NO])

    def test_or_by_cases(self):
        """دونوں راستے ایک ہی جگہ پہنچیں تو بات ثابت ہے"""
        lines = "كللُ عددٍ زوجٌ أوْ فردٌ", "كللُ زوجٍ قسمٌ"
        self.assertEqual(answers(*lines, "كللُ فردٍ قسمٌ", "إذنْ كللُ عددٍ قسمٌ"), [PROVED])
        self.assertEqual(answers(*lines, "إذنْ كللُ عددٍ قسمٌ"), [REFUSED])

    def test_every_with_or(self):
        """«ہر عدد جفت ہے یا طاق» سے «ہر عدد جفت ہے یا ہر عدد طاق ہے» نہیں نکلتا، الٹ نکلتا ہے"""
        one, two = "كللُ عددٍ زوجٌ أوْ فردٌ", "كللُ عددٍ زوجٌ أوْ كللُ عددٍ فردٌ"
        self.assertEqual((answers(one, f"{two} ؟"), answers(two, f"{one} ؟")), ([UNKNOWN], [YES]))

    def test_and_gives_each_side(self):
        """وَ والی سطر کا ہر حصہ الگ سے کام آتا ہے"""
        line = "'زيد' بشرٌ وَ كتبٌ"
        self.assertEqual(answers(line, "إذنْ 'زيد' بشرٌ", "إذنْ 'زيد' كتبٌ"), [PROVED, PROVED])
        self.assertEqual(rows_of(last(line, "إذنْ 'زيد' كتبٌ").proof),
                         ["1. 'زيد' بشر ہے اور 'زيد' كتب ہے (سطر 1)", "2. 'زيد' كتب ہے (گیٹ، قدم 1)"])
        self.assertEqual(answers("كللُ بشرٍ جسمٌ وَ 'زيد' بشرٌ", "إذنْ 'زيد' جسمٌ"), [PROVED])

    def test_and_needs_each_side(self):
        self.assertEqual(answers("'زيد' بشرٌ", "'زيد' كتبٌ", "إذنْ 'زيد' كتبٌ وَ بشرٌ"), [PROVED])
        self.assertEqual(answers("'زيد' بشرٌ", "إذنْ 'زيد' كتبٌ وَ بشرٌ"), [REFUSED])
        self.assertEqual(answers("'زيد' ليسَ بشرً", "'زيد' كتبٌ وَ بشرٌ ؟"), [NO])

    def test_and_line_is_two_lines(self):
        """وَ والی سطر وہی کہتی ہے جو دو سطریں، وجود کی سطریں ہوں تو بھی"""
        line = "ليسَ س ليسَ بشرً وَ ليسَ س ليسَ حجرً"
        self.assertEqual(answers(line, "ليسَ س ليسَ حجرً ؟", "س بشرٌ وَ حجرٌ ؟"), [YES, UNKNOWN])

    def test_inside_condition(self):
        rule = "إنْ س بشرٌ وَ س كتبٌ فَ س قرءٌ أوْ س شعرٌ"
        self.assertEqual(answers(rule, "'زيد' بشرٌ وَ كتبٌ", "'زيد' ليسَ شعرً", "'زيد' قرءٌ ؟"), [YES])
        self.assertEqual(answers(rule, "'زيد' بشرٌ", "'زيد' ليسَ شعرً", "'زيد' قرءٌ ؟"), [UNKNOWN])
        self.assertEqual(answers("إنْ 'زيد' بشرٌ أوْ حجرٌ فَ 'زيد' جسمٌ", "'زيد' حجرٌ", "'زيد' جسمٌ ؟"), [YES])

    def test_supposed(self):
        self.assertEqual(answers("فرضٌ س بشرٌ أوْ حجرٌ", "فرضٌ س ليسَ حجرً", "إذنْ س بشرٌ"), [PROVED])
        self.assertEqual(answers("فرضٌ س بشرٌ وَ كتبٌ", "إذنْ س كتبٌ وَ بشرٌ"), [PROVED])
        self.assertEqual(answers("فرضٌ س بشرٌ أوْ حجرٌ", "إذنْ س بشرٌ"), [REFUSED])

    def test_against_each_other(self):
        """دونوں حصوں کی نفی ہو تو أوْ والی سطر ٹکراتی ہے"""
        lines = "'زيد' بشرٌ أوْ حجرٌ", "'زيد' ليسَ حجرً"
        self.assertEqual(errors(*lines), [])
        self.assertIn("سطر 3: یہ حکم سطر 1 اور 2 کے خلاف ہے", errors(*lines, "'زيد' ليسَ بشرً")[0])
        self.assertIn("سطر 2: یہ حکم سطر 1 کے خلاف ہے", errors("'زيد' بشرٌ وَ كتبٌ", "'زيد' ليسَ كتبً")[0])

    def test_example(self):
        """رد کے ساتھ مثال میں أوْ والی سطر سچ رہتی ہے"""
        world = last("'زيد' بشرٌ أوْ حجرٌ", "إذنْ 'زيد' حجرٌ").world
        self.assertEqual({name.text for name, _ in world.facts}, {"بشر"})

    def test_definition(self):
        lines = "س (رأسٌ) ص : س (حببٌ) ص أوْ ص (حببٌ) س", "'زيد' (حببٌ) 'عمر'"
        self.assertEqual(answers(*lines, "'عمر' (رأسٌ) 'زيد' ؟", "'زيد' (رأسٌ) 'زيد' ؟"), [YES, UNKNOWN])

    def test_checker_is_the_same(self):
        """«یا» صرف لکھنے کا نشان ہے: جانچ والا حصہ اسی گیٹ کو إنْ سے بنا دیکھ کر بھی وہی ثبوت مانتا ہے"""
        either, condition, no, goal = facts("'زيد' بشرٌ أوْ حجرٌ", "إنْ ليسَ 'زيد' بشرً فَ 'زيد' حجرٌ",
                                            "'زيد' ليسَ حجرً", "'زيد' بشرٌ")
        self.assertNotEqual(text(either), text(condition))
        steps = decide({1: (either,), 2: (no,)}, goal).proof.steps
        self.assertEqual(check({1: (condition,), 2: (no,)}, goal, steps).steps, steps)
        with self.assertRaises(Refused):
            check({1: (either,), 2: (goal,)}, goal, steps)


class Shown(unittest.TestCase):
    def test_proof(self):
        verdict = last("كللُ بشرٍ حييٌ", "كللُ حييٍ جسمٌ", "فرضٌ س بشرٌ", "إذنْ س جسمٌ")
        self.assertEqual(rows_of(verdict.proof), [
            "1. س بشر ہے (سطر 3)",
            "2. اگر س بشر ہے تو س حيي ہے (سطر 1، قاعدہ 1)",
            "3. س حيي ہے (قاعدہ 2، قدم 1 اور 2)",
            "4. اگر س حيي ہے تو س جسم ہے (سطر 2، قاعدہ 1)",
            "5. س جسم ہے (قاعدہ 2، قدم 3 اور 4)"])

    def test_show(self):
        out = io.StringIO()
        with redirect_stdout(out):
            show("'زيد' بشرٌ\n'زيد' ليسَ بشرً\nإذنْ 'زيد' بشرٌ\n'عمر' بشرٌ ؟\nبشرٌ")
        shown = out.getvalue()
        for part in ("سطر 3، نتیجہ: ثابت", "سطر 4، سوال: معلوم نہیں", "غلطی: سطر 2", "سطر 5"):
            self.assertIn(part, shown)
        self.assertNotIn("Traceback", shown)

    def test_empty(self):
        self.assertEqual((judge("").verdicts, judge("\n\n").errors), ([], []))


# ================================================================ چار شکلیں


class FourFigures(unittest.TestCase):
    """شرح تہذیب کی 64 ضربیں، Kernel سے گزار کر"""

    ALL, NONE, SOME, NOT_ALL = FORMS = ("كللُ {}ٍ {}ٌ", "كللُ {}ٍ ليسَ {}ً", "ليسَ كللُ {}ٍ ليسَ {}ً", "ليسَ كللُ {}ٍ {}ً")
    SMALL, MIDDLE, LARGE = "بشر", "جسم", "حجر"
    FIGURES = (((SMALL, MIDDLE), (MIDDLE, LARGE)), ((SMALL, MIDDLE), (LARGE, MIDDLE)),
               ((MIDDLE, SMALL), (MIDDLE, LARGE)), ((MIDDLE, SMALL), (LARGE, MIDDLE)))
    PRODUCTIVE = (                                              # (صغریٰ، کبریٰ) سے سب سے مضبوط نتیجہ
        {(ALL, ALL): ALL, (ALL, NONE): NONE, (SOME, ALL): SOME, (SOME, NONE): NOT_ALL},
        {(ALL, NONE): NONE, (NONE, ALL): NONE, (SOME, NONE): NOT_ALL, (NOT_ALL, ALL): NOT_ALL},
        {(ALL, ALL): SOME, (ALL, NONE): NOT_ALL, (SOME, ALL): SOME, (SOME, NONE): NOT_ALL,
         (ALL, SOME): SOME, (ALL, NOT_ALL): NOT_ALL},
        {(ALL, ALL): SOME, (ALL, SOME): SOME, (NONE, ALL): NONE, (ALL, NONE): NOT_ALL, (SOME, NONE): NOT_ALL})
    THERE = tuple(f"ليسَ س ليسَ {kind}ً" for kind in (SMALL, MIDDLE, LARGE))

    def moods(self, *extra):
        """(شکل، صغریٰ، کبریٰ) سے چاروں ممکن نتیجوں کے فیصلے"""
        for figure, (minor, major) in enumerate(self.FIGURES):
            for one, two in product(self.FORMS, repeat=2):
                results = [f"إذنْ {form.format(self.SMALL, self.LARGE)}" for form in self.FORMS]
                found = judge("\n".join((*extra, one.format(*minor), two.format(*major), *results)))
                yield figure, one, two, dict(zip(self.FORMS, found.verdicts[-4:]))

    def test_nineteen(self):
        """19 منتج ضربیں ثابت اپنے پورے نتیجے کے ساتھ، باقی 45 رد، ہر ایک کے ساتھ مثال"""
        count, refused = [0] * 4, 0
        for figure, one, two, found in self.moods(*self.THERE):
            strongest = self.PRODUCTIVE[figure].get((one, two))
            self.assertFalse(any(verdict.turned for verdict in found.values()))
            if strongest is None:
                refused += 1
                for verdict in found.values():
                    self.assertEqual(verdict.answer, REFUSED)
                    self.assertIsNotNone(verdict.world)
                continue
            count[figure] += 1
            weaker = {self.ALL: self.SOME, self.NONE: self.NOT_ALL}.get(strongest)
            for form, verdict in found.items():
                self.assertEqual(verdict.answer, PROVED if form in (strongest, weaker) else REFUSED, (figure, one, two, form))
        self.assertEqual((count, refused), ([4, 4, 6, 5], 45))

    def test_without_existence(self):
        """نوع کا ہونا نہ لکھا ہو تو چار ضربیں رد، اور وجہ میں یہی آتا ہے"""
        count, hints = [0] * 4, 0
        for figure, one, two, found in self.moods():
            proved = any(verdict.answer is PROVED for verdict in found.values())
            count[figure] += proved
            if (one, two) in self.PRODUCTIVE[figure] and not proved:
                hints += any("موجود ہو" in verdict.notes[0] for verdict in found.values())
        self.assertEqual((count, hints), ([4, 4, 4, 3], 4))

    def test_names(self):
        """ہر ثابت ضرب کے ساتھ اپنی شکل اور ضرب کا نام، نتیجہ کمزور کر دیں تو بھی، اور باقی 45 کے ساتھ کوئی نام نہیں"""
        first, seen = len(self.THERE) + 1, Counter()
        for figure, one, two, found in self.moods(*self.THERE):
            strongest = self.PRODUCTIVE[figure].get((one, two))
            if strongest is None:
                self.assertFalse(any(verdict.figure for verdict in found.values()))
                continue
            named = [found[strongest].figure]
            if weaker := {self.ALL: self.SOME, self.NONE: self.NOT_ALL}.get(strongest):
                (minor, major), result = self.FIGURES[figure], weaker.format(self.SMALL, self.LARGE)
                named.append(last(*self.THERE, one.format(*minor), two.format(*major), f"إذنْ {result}").figure)
            mood = kernel.ORDER[figure], kernel.ORDER[list(self.PRODUCTIVE[figure]).index((one, two))]
            for name in named:
                self.assertEqual((name.figure, name.mood, name.first, name.second), (*mood, (first,), (first + 1,)))
                seen[mood] += 1
        self.assertEqual((len(seen), sum(seen.values())), (19, 24))

    def test_last_three_of_the_fourth(self):
        """چوتھی شکل کی چھٹی، ساتویں اور آٹھویں ضرب رد ہیں، اور صرف انہی کی وجہ میں ضرب کا نام اور شرط آتی ہے"""
        named = {(3, self.NOT_ALL, self.ALL): "چھٹی", (3, self.ALL, self.NOT_ALL): "ساتویں", (3, self.NONE, self.SOME): "آٹھویں"}
        for *mood, found in self.moods(*self.THERE):
            for form, verdict in found.items():
                name = named.get(tuple(mood)) if form == self.NOT_ALL else None
                self.assertEqual([note for note in verdict.notes if "ضرب" in note and f"کی {name} ضرب" not in note], [])
                self.assertEqual(len(verdict.notes) > 1, name is not None, (mood, form))


# ================================================================ چوتھی شکل کی تین ضربیں جو بدل کر چلتی ہیں


class FigureNames(unittest.TestCase):
    """شکل اور ضرب کا نام کب آتا ہے اور کب نہیں"""

    def name(self, *lines):
        verdict = last(*lines)
        self.assertIsNotNone(verdict.proof, lines)
        return verdict.figure and str(verdict.figure)

    def test_plan_example(self):
        self.assertEqual(self.name("كللُ بشرٍ فنيٌ", "'سقراط' بشرٌ", "إذنْ 'سقراط' فنيٌ"),
                         "پہلی شکل، پہلی ضرب (صغریٰ سطر 2، کبریٰ سطر 1)")

    def test_one_thing(self):
        """ایک خاص چیز کا حکم کلیہ گنا جاتا ہے، جیسے «سقراط بشر ہے»"""
        self.assertIn("پہلی شکل، دوسری ضرب", self.name("كللُ بشرٍ ليسَ حجرً", "فرضٌ س بشرٌ", "إذنْ س ليسَ حجرً"))
        self.assertIn("دوسری شکل، پہلی ضرب", self.name("كللُ حجرٍ ليسَ حسسً", "'زيد' حسسٌ", "إذنْ 'زيد' ليسَ حجرً"))
        self.assertIn("دوسری شکل، دوسری ضرب", self.name("كللُ حجرٍ جسمٌ", "'زيد' ليسَ جسمً", "إذنْ 'زيد' ليسَ حجرً"))
        self.assertIn("تیسری شکل، پہلی ضرب", self.name("'زيد' بشرٌ", "'زيد' كتبٌ", "إذنْ ليسَ كللُ بشرٍ ليسَ كتبً"))

    def test_order_of_lines(self):
        """کون سی سطر پہلے لکھی ہے، اس سے نام نہیں بدلتا۔ نتیجے کا موضوع جس میں ہو وہ صغریٰ ہے"""
        self.assertEqual(self.name("كللُ بشرٍ حييٌ", "كللُ حييٍ جسمٌ", "إذنْ كللُ بشرٍ جسمٌ"),
                         "پہلی شکل، پہلی ضرب (صغریٰ سطر 1، کبریٰ سطر 2)")
        self.assertEqual(self.name("كللُ حييٍ جسمٌ", "كللُ بشرٍ حييٌ", "إذنْ كللُ بشرٍ جسمٌ"),
                         "پہلی شکل، پہلی ضرب (صغریٰ سطر 2، کبریٰ سطر 1)")

    def test_from_and_line(self):
        """وَ والی سطر کا ایک حصہ بھی مقدمہ ہو سکتا ہے، اور دونوں مقدمے ایک سطر میں بھی"""
        self.assertIn("پہلی شکل، پہلی ضرب (صغریٰ سطر 1، کبریٰ سطر 2)",
                      self.name("'زيد' بشرٌ وَ كتبٌ", "كللُ بشرٍ جسمٌ", "إذنْ 'زيد' جسمٌ"))
        self.assertIn("(صغریٰ سطر 1، کبریٰ سطر 1)", self.name("كللُ بشرٍ جسمٌ وَ 'زيد' بشرٌ", "إذنْ 'زيد' جسمٌ"))

    def test_question(self):
        """سوال کے جواب کے ساتھ بھی، ہاں ہو یا نہیں"""
        lines = "كللُ بشرٍ ليسَ حجرً", "'زيد' بشرٌ"
        for asked in ("'زيد' ليسَ حجرً ؟", "'زيد' حجرٌ ؟"):
            self.assertIn("پہلی شکل، دوسری ضرب", self.name(*lines, asked))

    def test_no_name(self):
        """جو دلیل چار شکلوں میں سے نہیں اس کے ساتھ کوئی نام نہیں"""
        for lines in (("كللُ بشرٍ جسمٌ", "إذنْ كللُ بشرٍ جسمٌ"),                                        # ایک ہی بات
                      ("كللُ بشرٍ ليسَ حجرً", "إذنْ كللُ حجرٍ ليسَ بشرً"),                              # عکس
                      ("كللُ بشرٍ حييٌ", "كللُ حييٍ جسمٌ", "'زيد' بشرٌ", "إذنْ 'زيد' جسمٌ"),            # تین مقدمے
                      ("'زيد' بشرٌ أوْ حجرٌ", "'زيد' ليسَ حجرً", "إذنْ 'زيد' بشرٌ"),                    # استثنائی
                      ("إنْ 'زيد' بشرٌ فَ 'زيد' جسمٌ", "'زيد' بشرٌ", "إذنْ 'زيد' جسمٌ"),
                      ("'زيد' (كبرٌ) كللُ بشرٍ", "'عمر' بشرٌ", "إذنْ 'زيد' (كبرٌ) 'عمر'")):             # نسبت
            self.assertIsNone(self.name(*lines), lines)
        self.assertIsNone(last("كللُ بشرٍ جسمٌ", "'زيد' جسمٌ", "إذنْ 'زيد' بشرٌ").figure)               # رد

    def test_existence_beside(self):
        """وجود کی سطر دو مقدموں کے ساتھ آ سکتی ہے، وہ مقدمہ نہیں گنی جاتی"""
        lines = "كللُ بشرٍ حييٌ", "كللُ بشرٍ نطقٌ", "إذنْ ليسَ كللُ حييٍ ليسَ نطقً"
        for there in ("ليسَ س ليسَ بشرً", "'زيد' بشرٌ"):
            self.assertIn("تیسری شکل، پہلی ضرب (صغریٰ سطر 2، کبریٰ سطر 3)", self.name(there, *lines))

    def test_only_a_name(self):
        """نام کی فہرست خالی کر دیں تو بھی ہر جواب اور ہر ثبوت وہی رہتا ہے"""
        source = "\n".join((*FourFigures.THERE, "كللُ بشرٍ جسمٌ", "كللُ جسمٍ ليسَ حجرً", "إذنْ كللُ بشرٍ ليسَ حجرً",
                            "'زيد' بشرٌ", "'زيد' حجرٌ ؟", "إذنْ كللُ جسمٍ حجرٌ"))
        before = judge(source)
        with patch.object(kernel, "MOODS", dict.fromkeys(kernel.MOODS, ())):
            after = judge(source)
            self.assertFalse(any(verdict.figure for verdict in after.verdicts))
        same = lambda found: [(v.answer, v.notes, v.proof and rows_of(v.proof)) for v in found.verdicts]
        self.assertEqual(same(before), same(after))
        self.assertEqual(sum(verdict.figure is not None for verdict in before.verdicts), 2)

    def test_shown(self):
        shown = describe(last("كللُ بشرٍ فنيٌ", "'سقراط' بشرٌ", "إذنْ 'سقراط' فنيٌ")).split("\n")
        self.assertIn("  پہلی شکل، پہلی ضرب (صغریٰ سطر 2، کبریٰ سطر 1)", shown)


class LeftOut(unittest.TestCase):
    """وقت کے ساتھ لکھی ہوئی سطریں۔ حدِ اوسط كتب ہے، نتیجے کا موضوع سكن اور محمول خطط"""

    SMALL, MIDDLE, LARGE = "سكن", "كتب", "خطط"
    ALL, SOME = "إنْ س ({0}ٌ) ص فَ س ({1}ٌ) ص", "ليسَ إنْ س ({0}ٌ) ص فَ س ليسَ ({1}ً) ص"
    NONE, NOT_ALL = "إنْ س ({0}ٌ) ص فَ س ليسَ ({1}ً) ص", "ليسَ إنْ س ({0}ٌ) ص فَ س ({1}ٌ) ص"
    WHILE = "ليسَ إنْ س ({0}ٌ) ص فَ ليسَ إنْ س ({0}ٌ) ع فَ س ({1}ٌ) ع"                        # بعض، جب تک
    PROPER = "ليسَ إنْ س ({0}ٌ) ص فَ إنْ س ({1}ٌ) ع فَ ليسَ إنْ س ({0}ٌ) ش فَ س ليسَ ({1}ً) ش"  # بعض نہیں، جب تک، ہمیشہ نہیں
    NONE_PROPER = f"{NONE}\nإنْ س ({{0}}ٌ) ص فَ ليسَ س ليسَ ({{1}}ً) ع"                         # کوئی نہیں، جب تک، ہمیشہ نہیں
    MOODS = {"چھٹی": (PROPER, ALL, "دوسری"), "ساتویں": (ALL, PROPER, "تیسری"), "آٹھویں": (NONE_PROPER, WHILE, "پہلی")}
    KINDS = {"چھٹی": ("ليسَ كللُ جسمٍ بشرً", "كللُ حجرٍ جسمٌ"), "ساتویں": ("كللُ جسمٍ بشرٌ", "ليسَ كللُ حجرٍ جسمً"),
             "آٹھویں": ("كللُ جسمٍ ليسَ بشرً", "ليسَ كللُ حجرٍ ليسَ جسمً")}
    RESULT = NOT_ALL.format(SMALL, LARGE)

    def lines(self, one, two):
        return f"{one.format(self.MIDDLE, self.SMALL)}\n{two.format(self.LARGE, self.MIDDLE)}"

    def test_turned(self):
        """شرط ہو تو جواب ہاں، اور ساتھ یہ کہ کون سی سطر بدلی گئی، کیا سے کیا، اور کون سی شکل بنی"""
        said = {"چھٹی": ("سطر 1 بدلی گئی", "پہلے: بعض كتب سكن نہیں", "بدل کر: بعض سكن كتب نہیں", "اب یہ دوسری شکل ہے"),
                "ساتویں": ("سطر 2 بدلی گئی", "پہلے: بعض خطط كتب نہیں", "بدل کر: بعض كتب خطط نہیں", "اب یہ تیسری شکل ہے"),
                "آٹھویں": ("سطروں کی ترتیب بدل کر اسے پہلی شکل", "پہلی شکل کا نتیجہ: بعض خطط سكن نہیں",
                           "بدل کر: بعض سكن خطط نہیں", "بدلی ہوئی بات سے نکلا")}
        for name, (one, two, figure) in self.MOODS.items():
            *above, verdict = judge(self.lines(one, two) + f"\n{self.RESULT} ؟").verdicts
            self.assertEqual((verdict.answer, verdict.turned.mood.name, verdict.turned.figure), (YES, name, figure))
            self.assertEqual((verdict.figure.figure, verdict.figure.mood), ("چوتھی", name))
            for part, note in zip(said[name], verdict.notes, strict=True):
                self.assertIn(part, note)
            given = {line.line: line.facts for line in above}
            self.assertEqual(check(given, verdict.facts[0], verdict.proof.steps), verdict.proof)
            self.assertEqual(verdict.proof.lines, tuple(given))
            self.assertEqual(sum(step.fact == verdict.turned.fact for step in verdict.proof.steps), 1)
            self.assertEqual(describe(verdict).count("یہ بدلی ہوئی بات ہے"), 1)

    def test_opposite_question(self):
        """سوال الٹا ہو تو جواب «نہیں»، بدلنے کی خبر کے ساتھ"""
        for name, (one, two, _) in self.MOODS.items():
            verdict = last(self.lines(one, two), self.ALL.format(self.SMALL, self.LARGE) + " ؟")
            self.assertEqual((verdict.answer, verdict.turned.mood.name), (NO, name))

    def test_place_does_not_matter(self):
        """کبریٰ پہلے ہو، یا بیچ میں کوئی اور سطر ہو"""
        for name, (one, two, _) in self.MOODS.items():
            first, second = self.lines(one, "").strip(), two.format(self.LARGE, self.MIDDLE)
            found = judge("\n".join((second, "كللُ بشرٍ جسمٌ", self.ALL.format("نظر", self.MIDDLE), first, self.RESULT + " ؟")))
            self.assertEqual((found.errors, found.verdicts[-1].turned.mood.name), ([], name))
            self.assertEqual(found.verdicts[-1].turned.lines, {"چھٹی": (4,), "ساتویں": (1,), "آٹھویں": (1, 4, 5)}[name])

    def test_without_condition(self):
        """شرط نہ ہو تو رد، مثال کے ساتھ۔ وجہ میں لکھی ہوئی سطریں چلائیں تو وہی ضرب بدل کر ثابت ہوتی ہے"""
        for name, lines in self.KINDS.items():
            verdict = last(*lines, "إذنْ ليسَ كللُ بشرٍ حجرً")
            self.assertEqual((verdict.answer, verdict.turned), (REFUSED, None))
            self.assertIsNotNone(verdict.world)
            example, reason, how, *advice = verdict.notes
            self.assertIn("مثال", example)
            self.assertIn(f"چوتھی شکل کی {name} ضرب ہے۔ یہ تب چلتی ہے جب", reason)
            self.assertIn("وقت کے ساتھ", how)
            self.assertEqual(errors(*advice), [])
            self.assertEqual((last(*advice).answer, last(*advice).turned.mood.name), (YES, name))
            for question in ("ليسَ كللُ بشرٍ حجرً ؟", "كللُ بشرٍ حجرٌ ؟"):
                asked = last(*lines, question)
                self.assertEqual((asked.answer, asked.notes[1:]), (UNKNOWN, verdict.notes[1:]))

    def test_part_of_condition(self):
        """وقت لکھا ہو مگر شرط پوری نہ ہو"""
        for name, one, two in (("چھٹی", self.NOT_ALL, self.ALL), ("ساتویں", self.ALL, self.NOT_ALL),
                               ("آٹھویں", self.NONE, self.WHILE), ("آٹھویں", self.NONE_PROPER, self.SOME)):
            verdict = last(self.lines(one, two), self.RESULT + " ؟")
            self.assertEqual((verdict.answer, verdict.turned), (UNKNOWN, None))
            self.assertIn(f"چوتھی شکل کی {name} ضرب", verdict.notes[1])

    def test_letters_of_therefore(self):
        """إذنْ میں س اور ص ایک مقرر چیز ہیں، اس لیے «بعض» والا نتیجہ سوال بن کر پوچھا جاتا ہے"""
        for name, (one, two, _) in self.MOODS.items():
            verdict = last(self.lines(one, two), f"إذنْ {self.RESULT}")
            self.assertEqual(verdict.answer, REFUSED)
            self.assertIn(f"چوتھی شکل کی {name} ضرب ہے اور اس کی شرط بھی لکھی ہے", verdict.notes[1])
            self.assertEqual(last(self.lines(one, two), verdict.notes[2]).turned.mood.name, name)
        verdict = last(self.lines(self.PROPER, self.ALL), f"فرضٌ س ({self.SMALL}ٌ) ص", f"إذنْ س ليسَ ({self.LARGE}ً) ص")
        self.assertEqual((verdict.answer, len(verdict.notes)), (REFUSED, 1))        # یہاں س وہی ہے جو فرض ہوا

    def test_nothing_else_is_turned(self):
        """وقت والی 7 شکلوں کی سب جوڑیاں، چاروں شکلوں میں: بدلنا صرف انہی تین ضربوں میں ہوتا ہے"""
        forms = (self.ALL, self.NONE, self.SOME, self.NOT_ALL, self.WHILE, self.PROPER, self.NONE_PROPER)
        turned, straight = {}, 0
        for first, second in product((True, False), repeat=2):
            for one, two in product(forms, repeat=2):
                minor = one.format(*(self.SMALL, self.MIDDLE)[::1 if first else -1])
                major = two.format(*(self.MIDDLE, self.LARGE)[::1 if second else -1])
                verdict = last(minor, major, self.RESULT + " ؟")
                if verdict.turned:
                    turned[first, second, one, two] = verdict.turned.mood.name
                straight += verdict.answer is YES and not verdict.turned
        self.assertEqual(turned, {(False, False, one, two): name for name, (one, two, _) in self.MOODS.items()})
        self.assertGreater(straight, 10)

    def test_already_there(self):
        """نتیجہ خود اوپر لکھا ہو تو بدلنے کی بات نہیں آتی"""
        one, two, _ = self.MOODS["چھٹی"]
        verdict = last(self.RESULT, self.lines(one, two), self.RESULT + " ؟")
        self.assertEqual((verdict.answer, verdict.turned, verdict.notes, verdict.proof.lines), (YES, None, (), (1,)))

    def test_shapes(self):
        """زبان میں لکھی ہوئی سطر اور Kernel کی اپنی شکل ایک ہی بات ہے"""
        lines = facts(*(line.format(self.SMALL, self.LARGE) for line in (self.ALL, self.NONE, self.SOME, self.NOT_ALL, self.PROPER)))
        names = kernel.order(lines[0])
        self.assertEqual([name.text for name in names], [self.SMALL, self.LARGE])
        self.assertEqual([*(plain(form, *names) for form in Form), proper(*names)], lines)

    def test_wrong_turning(self):
        """بدلی ہوئی بات غلط ہو تو جانچنے والا نہیں مانتا، اور جواب سیدھے ثبوت سے آتا ہے"""
        one, two, _ = self.MOODS["چھٹی"]
        for wrong in (lambda one, two: plain(Form.ALL, one, two), lambda one, two: plain(Form.NONE, two, one)):
            with patch.object(kernel, "proper", wrong):
                verdict = last(self.lines(one, two), self.RESULT + " ؟")
                self.assertEqual((verdict.answer, verdict.turned, verdict.notes), (YES, None, ()))
        *above, verdict = judge(self.lines(one, two) + f"\n{self.RESULT} ؟").verdicts
        given, (goal,), steps = {line.line: line.facts for line in above}, verdict.facts, list(verdict.proof.steps)
        self.assertEqual(check(given, goal, steps), verdict.proof)
        at = next(at for at, step in enumerate(steps) if step.fact == verdict.turned.fact)
        for fact in (opposite(verdict.turned.fact), goal):
            steps[at] = Step(fact, steps[at].rule, steps[at].uses, steps[at].extra)
            with self.assertRaises(Refused):
                check(given, goal, steps)

    def test_true_in_worlds(self):
        """سطریں سچ ہوں تو بدلی ہوئی بات اور نتیجہ بھی سچ، اور بدلی ہوئی بات کا مطلب وہی جو لکھا ہے"""
        rng, seen = random.Random(4), Counter()
        judged = {name: judge(self.lines(one, two) + f"\n{self.RESULT} ؟").verdicts for name, (one, two, _) in self.MOODS.items()}
        for _ in range(4000):
            things, density = range(rng.choice((2, 3))), rng.random()
            world = {"things": things, "names": {}}
            for word in (self.SMALL, self.MIDDLE, self.LARGE):
                world[word] = {(a, b) for a in things for b in things if rng.random() < density}
            times = lambda word, thing: {time for one, time in world[word] if one == thing}
            for name, (*above, verdict) in judged.items():
                turned = verdict.turned
                one, two = (word.text for word in reversed(turned.before))
                meant = any(times(one, a) and times(two, a) and not times(one, a) & times(two, a) for a in things)
                self.assertEqual(true_at(turned.fact, world, {}), meant)
                if all(true_at(fact, world, {}) for line in above for fact in line.facts):
                    seen[name] += 1
                    self.assertTrue(meant and true_at(verdict.facts[0], world, {}))
        self.assertGreater(min(seen[name] for name in self.MOODS), 30)


# ================================================================ اصل مطلب سے موازنہ


def as_random_world(world):
    """Kernel کی دی ہوئی مثال، test_elaborator والی دنیا کی شکل میں، تاکہ اسے الگ کوڈ پرکھے"""
    names = {n: world.names.get(Individual(n, None), world.names.get(Constant(n, None))) for n in ("زيد", "عمر", "ا", "ب")}
    for thing in world.things:
        name = getattr(thing, "name", getattr(thing, "letter", None))
        if name in names and names[name] is None and not isinstance(thing, Variable):
            names[name] = thing
    names = {n: thing or world.things[0] for n, thing in names.items()}
    found = {"things": world.things, "names": names}
    for word in ("بشر", "حجر", "جسم", "حبب", "كبر", "وسط"):
        found[word] = {sides for (name, sides) in world.facts if name.text == word}
    return found


class TrueMeaning(unittest.TestCase):
    """ثبوت ملے تو بات ہر دنیا میں سچ ہو، مثال ملے تو اس میں سطریں سچ اور بات جھوٹی ہو"""

    def compare(self, seed, count, depth, joined=False):
        rng, found = random.Random(seed), Counter()
        for _ in range(count):
            source = [random_statement(rng, rng.randrange(depth + 1), joined=joined) for _ in range(rng.randrange(2, 6))]
            lines = elaborate("\n".join(source)).lines
            given = {line.line: (nameless(line.gates[0]),) for line in lines[:-1]}
            goal = nameless(lines[-1].gates[0])
            answer = decide(given, goal)
            if answer.proof:
                found["ثابت"] += 1
                for _ in range(60):
                    world = random_world(rng)
                    if all(true(line.facts[0], world, {}) for line in lines[:-1]):
                        found["دنیائیں"] += 1
                        self.assertTrue(true(lines[-1].facts[0], world, {}), source)
            elif answer.world:
                found["مثال"] += 1
                world = as_random_world(answer.world)
                self.assertTrue(all(true(line.facts[0], world, {}) for line in lines[:-1]
                                    if line.line in kernel.related(given, goal)), source)
                self.assertFalse(true(lines[-1].facts[0], world, {}), source)
            else:
                found["طے نہیں"] += 1
        return found

    def test_short(self):
        found = self.compare(1, 2500, 1)
        self.assertGreater(min(found["ثابت"], found["مثال"]), 300)
        self.assertEqual(found["طے نہیں"], 0)

    def test_long(self):
        found = self.compare(2, 2500, 3)
        self.assertGreater(min(found["ثابت"], found["مثال"]), 100)
        self.assertLessEqual(found["طے نہیں"], 2)

    def test_and_or(self):
        """وَ اور أوْ والے جملے"""
        found = self.compare(7, 2000, 1, joined=True)
        self.assertGreater(min(found["ثابت"], found["مثال"]), 200)
        self.assertLessEqual(found["طے نہیں"], 2)

    def test_whole_programs_with_and_or(self):
        self.test_whole_programs(8, joined=True)

    def test_whole_programs(self, seed=3, joined=False):
        """پوری عبارتیں: حکم، فرض، نتیجہ، سوال اور تعریف ملا کر۔ ہر فیصلہ دنیاؤں میں پرکھا جاتا ہے"""
        rng, count = random.Random(seed), Counter()
        for _ in range(900):
            source = [rng.choice(("", "", "فرضٌ ", "فرضٌ ", "إذنْ ", "إذنْ "))
                      + random_statement(rng, rng.randrange(2), joined=joined)
                      for _ in range(rng.randrange(4, 9))]
            source = [line + " ؟" if line[0] not in "فإ" and rng.random() < 0.3 else line for line in source]
            if rng.random() < 0.3:
                source.insert(rng.randrange(len(source)), "بشرٌ : جسمٌ + حجرٌ")
            found = judge("\n".join(source))
            if found.errors and any(not isinstance(error, kernel.KernelError) for error in found.errors):
                count["دوسرے مرحلے کی غلطی"] += 1
                continue
            worlds = [random_world(rng) for _ in range(50)]
            for world in worlds[::2]:
                world["بشر"] = world["جسم"] & world["حجر"]
            self.look(source, found, worlds, rng, count)
        for answer in (PROVED, REFUSED, YES, NO, UNKNOWN, "ٹکراؤ", "بند ثبوت"):
            self.assertGreater(count[answer], 20, answer)

    def look(self, source, found, worlds, rng, count):
        """ہر دنیا میں: اوپر کی پکی سطریں اور اسی ثبوت کے فرض سچ ہوں تو ثابت نتیجہ بھی سچ ہو"""
        meanings = {line.line: line for line in elaborate("\n".join(source)).lines}
        verdicts = {verdict.line: verdict for verdict in found.verdicts}
        for world in worlds:
            fixed = {letter: rng.choice(world["things"]) for letter in "سصع"}
            holds = {n: all(true(fact, world, fixed) for fact in line.facts) for n, line in meanings.items()}
            closed = all(holds[n] for n, line in meanings.items() if line.role is Role.DEFINITION)
            assumed, concluded = True, False
            for n, line in meanings.items():
                verdict = verdicts.get(n)
                if verdict is None:                             # ٹکراؤ والا حکم: اوپر والوں کے ساتھ کبھی سچ نہیں
                    count["ٹکراؤ"] += 1
                    self.assertFalse(closed and holds[n], source)
                elif line.role is Role.CLAIM:
                    closed = closed and holds[n]
                elif line.role is Role.ASSUME:
                    assumed, concluded = holds[n] and (concluded or assumed), False
                elif line.role is Role.THEREFORE:
                    concluded = True
                    if verdict.answer is PROVED:
                        self.assertTrue(holds[n] or not (closed and assumed), source)
                    if verdict.general:
                        count["بند ثبوت"] += 1
                        self.assertTrue(true_at(verdict.general, world, {}) or not closed, source)
                elif verdict.answer in (YES, NO):
                    self.assertTrue(holds[n] == (verdict.answer is YES) or not closed, source)
                if verdict and verdict.answer:
                    count[verdict.answer] += 1


# ================================================================ بڑی عبارتیں


class Big(unittest.TestCase):
    WORDS = ["".join(word) for word in product("بتثجحخدذرز", "كلم", "رسط")]

    def test_long_chain(self):
        words = self.WORDS[:81]
        lines = [f"كللُ {one}ٍ {two}ٌ" for one, two in zip(words, words[1:])]
        self.assertEqual(answers(*lines, f"إذنْ كللُ {words[0]}ٍ {words[-1]}ٌ", f"إذنْ كللُ {words[-1]}ٍ {words[0]}ٌ"),
                         [PROVED, REFUSED])

    def test_long_proof(self):
        words = self.WORDS[:41]
        lines = [f"كللُ {one}ٍ {two}ٌ" for one, two in zip(words, words[1:])]
        found = answers(*lines, f"فرضٌ س {words[0]}ٌ", *(f"إذنْ س {word}ٌ" for word in words[1:]))
        self.assertEqual(found, [PROVED] * 40)

    def test_many_lines(self):
        words = self.WORDS
        lines = [f"'{word}' {words[at % 7]}ٌ" for at, word in enumerate(words)] + [f"كللُ {words[0]}ٍ {words[8]}ٌ"]
        self.assertEqual(answers(*lines, f"إذنْ '{words[7]}' {words[8]}ٌ", f"إذنْ '{words[6]}' {words[8]}ٌ"), [PROVED, REFUSED])

    def test_long_condition(self):
        source = " ".join(["إنْ 'زيد' بشرٌ فَ"] * 100)
        self.assertEqual(answers(f"{source} 'زيد' جسمٌ", "'زيد' بشرٌ", "إذنْ 'زيد' جسمٌ"), [PROVED])

    def test_too_deep(self):
        """حد سے گہری سطر پر غلطی آتی ہے، پروگرام نہیں رکتا"""
        for depth in (200, 400, 900, 3000):
            source = " ".join(["إنْ 'زيد' بشرٌ فَ"] * depth) + " 'زيد' جسمٌ"
            found = judge(f"{source}\n'زيد' بشرٌ\nإذنْ 'زيد' بشرٌ")
            self.assertEqual(found.verdicts[-1].answer, PROVED)
            self.assertEqual({error.line for error in found.errors} | {v.line for v in found.verdicts}, {1, 2, 3})
            for verdict in found.verdicts:
                describe(verdict)


if __name__ == "__main__":
    unittest.main()
