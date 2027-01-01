"""Evaluator کے ٹیسٹ

    python3 -m unittest discover -s tests -p test_evaluator.py
"""

import io
import random
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from fractions import Fraction
from pathlib import Path
from unittest.mock import patch

import evaluator
from evaluator import (LONGEST, NO_NUMBER, LibraryError, Value, attach, calc, evaluate, exact, library_files, load, main, near,
                       tidy, with_near, written)
from kernel import Answer, Role, Rule, describe, judge, rows_of, show
from parser import Arithmetic, Constant, Listed, Negative, Number, Pi, Root

PROVED, REFUSED, YES, NO, UNKNOWN, LATER, FOUND = Answer
needs_algebra = unittest.skipUnless("algebra.py" in [path.name for path in library_files()],
                                    "needs the algebra library, which is not part of Fiker 1.0")


def number(text):
    return Number(text, None)


def fraction(answer):
    """Fraction سے زبان کا عدد، جیسے 10/3"""
    return number(written(Fraction(answer)))


def last(*lines):
    """آخری سطر کا فیصلہ"""
    return evaluate("\n".join(lines)).verdicts[-1]


def answers(*lines):
    return [verdict.answer for verdict in evaluate("\n".join(lines)).verdicts if verdict.answer]


def errors(*lines):
    return [str(error) for error in evaluate("\n".join(lines)).errors]


def values(*lines):
    """قیمت کے سوالوں کے جواب، جیسے 10/3"""
    return [value.text for value in evaluate("\n".join(lines)).values]


class Numbers(unittest.TestCase):
    """پورا عدد اور تقریبی عدد"""

    def test_four_operations(self):
        self.assertEqual(values("2 + 3 ؟", "2 − 3 ؟", "2 × 3 ؟", "6 ÷ 3 ؟", "−3 ؟", "−(2 + 3) ؟"),
                         ["5", "−1", "6", "2", "−3", "−5"])

    def test_order(self):
        """پہلے بریکٹ، پھر × ÷، پھر + −، برابر والے پہلے سے آخر تک"""
        self.assertEqual(values("2 + 3 × 4 ؟", "(2 + 3) × 4 ؟", "10 − 3 − 2 ؟", "12 ÷ 3 ÷ 2 ؟", "2 − (3 − 4) ؟"),
                         ["14", "20", "5", "2", "3"])

    def test_exact_not_cut(self):
        """10 ÷ 3 پورا رہتا ہے، 3.33 نہیں بنتا"""
        self.assertEqual(evaluate("10 ÷ 3 ؟").values, [Value(1, "10 ÷ 3", Fraction(10, 3), "10/3", "3.3333")])
        self.assertEqual(answers("10 ÷ 3 = 3.33 ؟", "10 ÷ 3 = 3.3333 ؟", "10 ÷ 3 = 10 ÷ 3 ؟", "10 ÷ 3 = 20 ÷ 6 ؟",
                                 "10 ÷ 3 × 3 = 10 ؟", "1 ÷ 3 + 1 ÷ 3 + 1 ÷ 3 = 1 ؟"), [NO, NO, YES, YES, YES, YES])

    def test_decimal_is_exact(self):
        self.assertEqual(values("0.1 + 0.2 ؟", "7 ÷ 2 ؟", "2.50 ؟", "1 ÷ 8 ؟", "3.0 ؟"), ["0.3", "3.5", "2.5", "0.125", "3"])
        self.assertEqual(answers("0.1 + 0.2 = 0.3 ؟", "0.1 + 0.2 = 0.30001 ؟"), [YES, NO])

    def test_written(self):
        for answer, text in ((Fraction(8), "8"), (Fraction(-3), "−3"), (Fraction(0), "0"), (Fraction(7, 2), "3.5"),
                             (Fraction(-1, 20), "−0.05"), (Fraction(10, 3), "10/3"), (Fraction(-2, 6), "−1/3"),
                             (Fraction(1, 1024), "0.0009765625"), (Fraction(100), "100")):
            self.assertEqual(written(answer), text)

    def test_near(self):
        for answer, text in ((Fraction(10, 3), "3.3333"), (Fraction(2, 3), "0.6667"), (Fraction(-2, 3), "−0.6667"),
                             (Fraction(1, 3000), "0.0003333"), (Fraction(29999999, 30000000), "1"),
                             (Fraction(1, 2 ** 11), "0.0004883"), (Fraction(10 ** 6, 7), "142857.1429")):
            self.assertEqual(near(fraction(answer)), text)

    def test_near_only_when_needed(self):
        for answer in (5, Fraction(7, 2), Fraction(1, 1024), 0, 10 ** 40):
            self.assertIsNone(near(fraction(answer)))
        self.assertEqual(with_near(number("10/3")), "10/3 (تقریباً 3.3333)")
        self.assertEqual(with_near(number("3.5")), "3.5")

    def test_calc(self):
        three, zero = number("3"), number("0")
        self.assertEqual(calc(Arithmetic("+", number("2"), three)), number("5"))
        self.assertEqual(calc(Negative(three)), number("−3"))
        self.assertEqual(calc(number("−3")), number("−3"))
        self.assertEqual(calc(number("6/4")), number("1.5"))
        self.assertIsNone(calc(Arithmetic("÷", three, zero)))
        self.assertIsNone(calc(Arithmetic("÷", three, Arithmetic("−", three, three))))
        self.assertIsNone(calc(Arithmetic("+", three, Constant("ا", None))))
        self.assertIsNone(calc(Constant("ا", None)))

    def test_tidy(self):
        """منفی عدد ایک ہی عدد ہے، اور ایک عدد کی ایک ہی تحریر"""
        self.assertEqual(tidy(Negative(number("3.0"))), number("−3"))
        self.assertEqual(tidy(Negative(Negative(number("3")))), number("3"))
        self.assertEqual(tidy(Negative(number("0"))), number("0"))
        self.assertEqual(tidy(Arithmetic("+", number("02"), Negative(number("5")))),
                         Arithmetic("+", number("2"), number("−5")))
        self.assertEqual(answers("−0 = 0 ؟", "−(−3) = 3 ؟", "−3 + 5 = 2 ؟", "−3 = 3 ؟"), [YES, YES, YES, NO])

    def test_random_sums(self):
        """500 اتفاقی حساب، جواب Python کے Fraction سے ملایا جاتا ہے"""
        chance = random.Random(6)
        lines, right = [], []
        while len(lines) < 500:
            text, answer = random_sum(chance, 3, {})
            if answer is not None:
                lines.append(f"{text} ؟")
                right.append(answer)
        found = evaluate("\n".join(lines))
        self.assertEqual(found.errors, [])
        self.assertEqual([value.exact for value in found.values], right)
        for value in found.values:
            self.assertEqual(Fraction(value.text.replace("−", "-")), value.exact)
            if value.approx:
                gap = abs(Fraction(value.approx.replace("−", "-")) - value.exact)
                self.assertLessEqual(gap, Fraction(1, 20000))


class ValueQuestions(unittest.TestCase):
    """قیمت کا سوال: 2 + 3 ؟"""

    def test_verdict(self):
        found = last("10 ÷ 3 ؟")
        self.assertEqual((found.role, found.answer, found.notes), (Role.ASK, FOUND, ("تقریباً 3.3333",)))
        self.assertEqual(describe(found).splitlines(), ["سطر 1، قیمت کا سوال: قیمت", "  10 ÷ 3 = 10/3", "  تقریباً 3.3333",
                                                        "  1. 10 ÷ 3 = 10/3 (حساب)"])

    def test_constants(self):
        self.assertEqual(values("ا = 5", "ب = ا + 3", "ب ؟", "ا × ب ؟", "ا ÷ ب ؟"), ["8", "40", "0.625"])
        self.assertEqual(values("ا : 10 ÷ 3", "ا ؟", "ا × 3 ؟"), ["10/3", "10"])
        self.assertEqual(values("8 = ا", "ا ؟"), ["8"])

    def test_definition_below(self):
        """تعریف کہیں بھی ہو چلتی ہے، حکم اوپر ہونا چاہیے"""
        self.assertEqual(values("ا ؟", "ا : 5"), ["5"])
        found = evaluate("ا ؟\nب = 1\nا = ب + 4").verdicts[0]
        self.assertEqual((found.answer, found.notes), (UNKNOWN, (
            "یہ قیمت سطر 2 اور 3 سے نکلتی ہے، مگر وہ نیچے ہے۔ اسے اس سطر سے اوپر لکھیں",)))

    def test_value_missing(self):
        for lines, letter in ((("ا ؟",), "ا"), (("ا + 1 ؟",), "ا"), (("ا = ب + 1", "ا ؟"), "ب"), (("ا = 7 ÷ د", "ا ؟"), "د"),
                              (("س + ص = ص + س", "ا ؟"), "ا")):
            found = last(*lines)
            self.assertEqual((found.answer, found.notes), (UNKNOWN, (f"{letter} کی قیمت معلوم نہیں۔ اوپر لکھیں، جیسے {letter} = 5",)))
        self.assertEqual(evaluate("ا ؟").values, [])

    def test_two_missing(self):
        self.assertEqual(last("ا + ب ؟").notes, ("ا کی قیمت معلوم نہیں۔ اوپر لکھیں، جیسے ا = 5",
                                                "ب کی قیمت معلوم نہیں۔ اوپر لکھیں، جیسے ب = 5"))

    def test_not_from_assumption(self):
        found = last("فرضٌ ا = 5", "إذنْ ا + 1 = 6", "ا ؟")
        self.assertEqual((found.answer, found.notes), (UNKNOWN, ("ا کی قیمت صرف فرضٌ میں ہے، سوال کا جواب فرض سے نہیں دیا جاتا",)))

    def test_person(self):
        found = last("ا = 'زيد'", "ا ؟")
        self.assertEqual((found.answer, found.notes), (UNKNOWN, ("ا عدد نہیں، 'زيد' ہے",)))

    def test_same_sum_known(self):
        """جو حساب خود اوپر لکھا ہے اس کی قیمت وہیں سے ملتی ہے"""
        self.assertEqual(values("ا + 3 = 8", "ا + 3 ؟"), ["8"])

    @needs_algebra
    def test_equation(self):
        """نامعلوم الجبرا کی لائبریری نکالتی ہے"""
        self.assertEqual(values("ا + 3 = 8", "ا ؟", "ا × 2 ؟"), ["5", "10"])
        for lines, why in ((("ا + ب = 10", "ا − ب = 2", "ا ؟"), "ایک سے زیادہ نامعلوم"), (("ا ÷ ا ؟",), "ا صفر نہیں ہو سکتا")):
            found = last(*lines)
            self.assertEqual(found.answer, LATER)
            self.assertIn(why, found.notes[0])

    def test_equation_without_library(self):
        """لائبریری نہ ہو تو جواب «ابھی طے نہیں» ہے، اور یہ بھی لکھا آتا ہے کہ کون سی لائبریری چاہیے"""
        for lines in (("ا + 3 = 8", "ا ؟"), ("ا + 3 = 8", "ا = 5 ؟"), ("فرضٌ س + 3 = 7", "إذنْ س = 4"), ("س + ص = ص + س ؟",)):
            found = evaluate("\n".join(lines), libraries=()).verdicts[-1]
            self.assertEqual(found.answer, LATER)
            self.assertIn("اس کے لیے الجبرا کی لائبریری چاہیے: algebra.py", found.notes[0])
        self.assertEqual([value.text for value in evaluate("2 + 3 ؟\n√16 ؟", libraries=()).values], ["5", "4"])

    def test_too_big(self):
        big = "9" * 600
        found = last(f"{big} × {big} ؟")
        self.assertEqual((found.answer, found.notes), (LATER, (
            f"یہ حساب بہت بڑے عدد تک جاتا ہے۔ {LONGEST} سے زیادہ ہندسوں کا حساب نہیں ہوتا",)))
        self.assertEqual(values(f"{'9' * 400} × 10 ؟"), ["9" * 400 + "0"])

    def test_parser_and_resolver_errors(self):
        self.assertIn("'زيد' کا ناپ یا جگہ معلوم نہیں", errors("'زيد' ؟")[0])


class Unknown(unittest.TestCase):
    """نامعلوم کا سوال: فرضٌ کے نیچے «س ؟»"""

    def test_one_value(self):
        self.assertEqual(values("فرضٌ س = 4", "س ؟", "س + 1 ؟", "س² ؟"), ["4", "5", "16"])

    def test_two_values(self):
        """أوْ سے دو قیمتیں ہوں تو دونوں دکھتی ہیں، لائبریری کے بغیر بھی"""
        found = evaluate("فرضٌ س = 3 أوْ س = −3\nس ؟\nس + 1 ؟\nس² ؟", libraries=())
        self.assertEqual([value.text for value in found.values], ["3 یا −3", "4 یا −2", "9"])
        self.assertEqual([value.exact for value in found.values], [None, None, 9])
        self.assertEqual([verdict.answer for verdict in found.verdicts if verdict.answer], [FOUND] * 3)
        self.assertEqual(values("فرضٌ س = 1 أوْ س = 2 أوْ س = 3", "س ؟"), ["1 یا 2 یا 3"])

    def test_one_of_two_is_refused(self):
        self.assertEqual(values("فرضٌ س = 3 أوْ س = −3", "فرضٌ س > 0", "س ؟"), ["3"])
        self.assertEqual(values("فرضٌ س = 3 أوْ س = −3", "فرضٌ ليسَ س = 3", "س ؟"), ["−3"])

    def test_no_value(self):
        found = evaluate("فرضٌ س = 4\nفرضٌ س = 5\nس ؟")
        self.assertEqual((found.verdicts[-1].answer, found.verdicts[-1].notes), (FOUND, ("جو فرض کیا وہ کسی عدد پر سچ نہیں",)))
        self.assertEqual(found.values, [Value(3, "س", None, NO_NUMBER, None)])
        self.assertIsNotNone(found.verdicts[-1].proof)

    def test_nothing_supposed(self):
        for lines, letter in ((["س ؟"], "س"), (["س + 1 ؟"], "س"), (["فرضٌ س = 4", "ص ؟"], "ص")):
            found = last(*lines)
            self.assertEqual((found.answer, found.notes), (UNKNOWN, (
                f"{letter} کے بارے میں اوپر کوئی فرضٌ نہیں۔ پہلے لکھیں، جیسے فرضٌ {letter} + 3 = 7",)))

    def test_not_one_value(self):
        found = last("فرضٌ س > 5", "س ؟")
        self.assertEqual((found.answer, found.notes), (UNKNOWN, (
            "س کی ایک قیمت طے نہیں ہوتی، 6 بھی ہو سکتی ہے اور 7 بھی",)))

    def test_next_assumption_starts_again(self):
        """«س ؟» کے بعد والا فرضٌ نیا ثبوت ہے، پہلا س اس میں نہیں آتا"""
        self.assertEqual(values("فرضٌ س = 4", "س ؟", "فرضٌ س = 9", "س ؟"), ["4", "9"])

    def test_constant_is_not_from_assumption(self):
        self.assertEqual(last("فرضٌ ا = 5", "ا ؟").answer, UNKNOWN)

    def test_every_answer_is_proved(self):
        """جواب والی بات ثبوت کی آخری سطر ہے"""
        found = last("فرضٌ س = 3 أوْ س = −3", "س + 1 ؟")
        self.assertEqual(rows_of(found.proof)[-1].split(". ")[1].split(" (")[0], "س + 1 = 4 یا س + 1 = −2")


class Powers(unittest.TestCase):
    """قوت اور جذر"""

    def test_right(self):
        self.assertEqual(values("5² ؟", "5^2 ؟", "2¹⁰ ؟", "√25 ؟", "√0 ؟", "√2.25 ؟", "2 × 3² ؟", "√(9 + 16) ؟", "−3² ؟", "(−3)² ؟"),
                         ["25", "25", "1024", "5", "0", "1.5", "18", "5", "−9", "9"])
        self.assertEqual(answers("5² = 25 ؟", "√25 = 5 ؟", "√25 = −5 ؟"), [YES, YES, NO])

    def test_root_stays_exact(self):
        """جو جذر پورا نہیں نکلتا وہ جذر ہی رہتا ہے، ساتھ تقریبی عدد"""
        self.assertEqual(evaluate("√2 ؟").values, [Value(1, "√2", None, "√2", "1.4142")])
        self.assertEqual(values("√8 ؟", "√12 + √3 ؟", "√2 × √2 ؟", "√6 × √10 ؟", "√(1 ÷ 2) ؟", "1 ÷ √2 ؟", "(1 + √5) ÷ 2 ؟",
                                "1 ÷ (√3 − √2) ؟", "√2 − √2 ؟", "−√2 ؟"),
                         ["2 × √2", "3 × √3", "2", "2 × √15", "√2 ÷ 2", "√2 ÷ 2", "(1 + √5) ÷ 2", "√2 + √3", "0", "−√2"])

    def test_one_form(self):
        """ایک عدد دو طرح لکھا ہو تو بھی برابر نکلتا ہے، اور جو برابر نہیں وہ نہیں نکلتا"""
        self.assertEqual(answers("√8 = 2 × √2 ؟", "(√2 + 1) × (√2 − 1) = 1 ؟", "√2 = 1.4142 ؟", "√2 + √3 = √5 ؟"), [YES, YES, NO, NO])

    def test_wrong(self):
        self.assertEqual(errors("√(0 − 4) ؟"), [
            "سطر 1: √(0 − 4) کا کوئی جواب نہیں، کیونکہ 0 − 4 = −4 ہے۔ منفی عدد کا جذر نہیں ہوتا"])
        self.assertEqual(errors("ا = −4", "√ا ؟"), [
            "سطر 2: √ا کا کوئی جواب نہیں، کیونکہ سطر 1 سے ا = −4 ہے۔ منفی عدد کا جذر نہیں ہوتا"])
        self.assertIn("5² کا جواب 25 ہے، 10 نہیں", errors("5² = 10")[0])
        self.assertIn("'زيد' کا ناپ یا جگہ معلوم نہیں", errors("'زيد'² = 4")[0])

    def test_left_for_later(self):
        self.assertEqual((last("√(1 + √2) ؟").answer, last("√(1 + √2) ؟").notes), (LATER, (
            "یہ حساب جذر کے اندر جذر کا ہے، یہ ابھی نہیں نکلتا",)))
        self.assertEqual(last("9^9999 ؟").answer, LATER)

    def test_root_in_a_relation(self):
        """√3 ÷ 2 نسبت کا فریق ہو تو ایک ہی چیز ہے: نہ اس کے ٹکڑے الگ چیزیں ہیں، نہ وہ کسی اور عدد کے برابر"""
        one = "إنْ س (رتبٌ) ص وَ س (رتبٌ) ع فَ ص = ع"
        for number in "√3", "√3 ÷ 2", "2 × √3", "1 + √3":
            self.assertEqual(errors(f"60 (رتبٌ) {number}", one), [], number)
            self.assertEqual(answers(f"60 (رتبٌ) {number}", one, f"60 (رتبٌ) {number} ؟", "60 (رتبٌ) 7 ؟"), [YES, NO], number)
            self.assertEqual(len(errors(f"60 (رتبٌ) {number}", one, "60 (رتبٌ) 7")), 1, number)
            self.assertEqual(answers(f"60 (رتبٌ) {number}", "60 (رتبٌ) 7 ؟"), [UNKNOWN], number)
        found = evaluate("√3 ÷ 2 (رتبٌ) 1\nفرضٌ س (رتبٌ) 1\nإذنْ س = √3 ÷ 2")
        self.assertTrue(str(found.errors[0]).endswith("س اور √3 ÷ 2 الگ چیزیں ہیں"), found.errors)

    def test_nested_root_in_a_relation(self):
        """√(3 + 2 × √2) اصل میں 1 + √2 ہے مگر زبان ابھی نہیں جانتی، اس لیے اسے الگ چیز بھی نہیں کہتی"""
        found = last("1 (رتبٌ) √(3 + 2 × √2)", "1 (رتبٌ) 1 + √2 ؟")
        self.assertEqual((found.answer, found.notes), (LATER, ("سطر 1 کا حساب جذر کے اندر جذر کا ہے، یہ ابھی نہیں نکلتا",)))

    def test_random_roots(self):
        """اتفاقی جذر والے حساب، جواب Python کے اعشاری حساب سے ملایا جاتا ہے"""
        chance = random.Random(3)

        def made(depth):
            if not depth or chance.random() < .2:
                size = chance.randint(1, 12)
                return (f"√{size}", size ** .5) if chance.random() < .5 else (str(size), size)
            (left, one), (right, two) = made(depth - 1), made(depth - 1)
            sign = chance.choice("+−×÷" if abs(two) > .01 else "+−×")
            return f"({left} {sign} {right})", {"+": one + two, "−": one - two, "×": one * two, "÷": two and one / two}[sign]
        sums = [made(3) for _ in range(200)]
        for value, (text, answer) in zip(evaluate("\n".join(f"{text} ؟" for text, _ in sums)).values, sums, strict=True):
            shown = float((value.approx or value.text).replace("−", "-"))
            self.assertAlmostEqual(shown, answer, delta=1e-4 * max(1, abs(answer)), msg=text)


class WithPi(unittest.TestCase):
    """π"""

    def test_stays_exact(self):
        """جواب میں π لکھا رہتا ہے، ساتھ تقریبی عدد"""
        self.assertEqual(evaluate("2 × π × 5 ؟").values, [Value(1, "2 × π × 5", None, "10 × π", "31.4159")])
        self.assertEqual(values("π ؟", "π ÷ 4 ؟", "π × 165² ÷ 4 × 20 ؟", "1800000 − 9680 × π ؟", "π × π ؟", "π − π ؟", "−π ؟",
                                "π ÷ π ؟", "3 ÷ π ؟", "1 ÷ (2 × π) ؟", "√2 × π ؟", "2 × π + 3 × π ؟", "1 + π ؟"),
                         ["π", "π ÷ 4", "136125 × π", "1800000 − 9680 × π", "π²", "0", "−π", "1", "3 ÷ π", "1 ÷ (2 × π)", "√2 × π",
                          "5 × π", "1 + π"])

    def test_root(self):
        self.assertEqual(values("√π ؟", "√(4 × π) ؟", "√π × √π ؟", "√(9 × π²) ؟", "√(100 ÷ π) ؟"),
                         ["√π", "2 × √π", "π", "3 × π", "10 × √π ÷ π"])

    def test_compared(self):
        self.assertEqual(answers("π > 3 ؟", "π < 3.15 ؟", "π = 3.14 ؟", "π = 22 ÷ 7 ؟", "π² > 9.8 ؟", "√2 × π < 4.44 ؟", "π × 2 = 2 × π ؟"),
                         [YES, YES, NO, NO, YES, NO, YES])
        first = "3.14159265358979323846264338327950288"           # π کے پہلے 35 ہندسے، پھر آخری ایک بڑھا کر
        self.assertEqual(answers(f"π > {first} ؟", f"π < {first[:-1]}9 ؟"), [YES, YES])

    def test_wrong(self):
        self.assertEqual(errors("2 × π = 6.28"), ["سطر 1: حساب غلط ہے: 2 × π اور 6.28 ایک عدد نہیں"])
        self.assertEqual(errors("5 ÷ (π − π) ؟"), ["سطر 1: 5 ÷ (π − π) کا کوئی جواب نہیں، کیونکہ π − π = 0 ہے۔ صفر سے تقسیم نہیں ہوتی"])
        self.assertEqual(errors("√(3 − π) ؟"), ["سطر 1: √(3 − π) کا کوئی جواب نہیں۔ منفی عدد کا جذر نہیں ہوتا"])

    def test_not_yet(self):
        """یہ شکل ابھی نہیں نکلتی، اور وجہ آتی ہے"""
        found = last("1 ÷ (1 + π) ؟")
        self.assertEqual(found.answer, LATER)
        self.assertIn("π والے جوڑ سے تقسیم", found.notes[0])

    @needs_algebra
    def test_unknown(self):
        self.assertEqual(values("فرضٌ س × π = 6 × π", "س ؟"), ["6"])
        self.assertEqual(values("ا = 5", "π × ا² ؟"), ["25 × π"])

    def test_one_form(self):
        """ایک ہی عدد دو طرح لکھا ہو تو شکل ایک بنتی ہے، اور تقریبی عدد Python والے سے ملتا ہے"""
        from math import pi, sqrt
        rng = random.Random(8)
        for _ in range(300):
            a, b, c, k = (rng.randint(1, 9) for _ in range(4))
            one = values(f"({a} × π + {b} × √{c}) × {k} ؟")
            self.assertEqual(one, values(f"{k * b} × √{c} + {k} × π × {a} ؟"))
            term = tidy(evaluate(f"({a} × π + {b} × √{c}) ÷ {k} = 0 ؟").verdicts[0].facts[0].left)
            low, high = evaluator.between(evaluator.count(term), 9)
            self.assertTrue(float(low) - 1e-7 <= (a * pi + b * sqrt(c)) / k <= float(high) + 1e-7)


class Places(unittest.TestCase):
    """(3، 4) والا حساب"""

    def test_right(self):
        self.assertEqual(values("(3، 4) + (1، 2) ؟", "(3، 4) − (1، 2) ؟", "2 × (3، 4) ؟", "(3، 4) × 2 ؟", "(3، 4) ÷ 2 ؟", "−(3، 4) ؟",
                                "(1 + 1، 3، 5) + (1، 1، 1) ؟", "(π، √8) ؟"),
                         ["(4، 6)", "(2، 2)", "(6، 8)", "(6، 8)", "(1.5، 2)", "(−3، −4)", "(3، 4، 6)", "(π، 2 × √2)"])
        self.assertEqual(evaluate("(1، 10 ÷ 3) ؟").values, [Value(1, "(1، 10 ÷ 3)", None, "(1، 10/3)", "(1، 3.3333)")])

    def test_named(self):
        """نقطے کا نام، اور ایک نقطے سے دوسرا"""
        lines = "'ا' = (0، 0)", "'ب' = 'ا' + (2، 1)", "'ج' = 2 × 'ب' − (1، 1)"
        self.assertEqual(values(*lines, "'ب' ؟", "'ج' ؟", "'ج' − 'ب' ؟"), ["(2، 1)", "(3، 1)", "(1، 0)"])
        self.assertEqual(answers(*lines, "'ب' = (2، 1) ؟", "'ب' = (1، 2) ؟", "'ج' = 'ب' + (1، 0) ؟"), [YES, NO, YES])
        self.assertEqual(values("ا : (3، 4)", "ا + (1، 1) ؟"), ["(4، 5)"])
        self.assertEqual(values("ا = 5", "'ب' = (ا، 2 × ا)", "'ب' ؟"), ["(5، 10)"])

    def test_two_places(self):
        self.assertEqual(errors("'ا' = (0، 0)", "'ا' = (1، 1)"), [
            "سطر 2: حساب غلط ہے: سطر 1 سے 'ا' کی جگہ (0، 0) ہے، (1، 1) نہیں"])
        self.assertEqual(errors("(3، 4) = (4، 3)"), ["سطر 1: حساب غلط ہے: (3، 4) اور (4، 3) ایک جگہ نہیں"])

    @needs_algebra
    def test_mixed(self):
        """عدد اور جگہ، یا دو اور تین عددوں والی جگہیں، آپس میں نہیں ملتیں"""
        for source, reason in {
            "(3، 4) + (1، 2، 3) ؟": "(3، 4) میں دو عدد ہیں اور (1، 2، 3) میں تین، یہ جمع یا تفریق نہیں ہوتے",
            "(3، 4) + 5 ؟": "(3، 4) جگہ ہے اور 5 عدد، یہ جمع یا تفریق نہیں ہوتے",
            "(3، 4) × (1، 2) ؟": "دو جگہیں × سے ضرب نہیں ہوتیں، × میں ایک طرف عدد ہوتا ہے",
            "(3، 4) = 5": "(3، 4) جگہ ہے اور 5 عدد، یہ برابر نہیں ہو سکتے",
            "(0، 0) = 0 ؟": "(0، 0) جگہ ہے اور 0 عدد، یہ برابر نہیں ہو سکتے",
            "((0، 0)، (1، 2)) + (1، 2) ؟": "((0، 0)، (1، 2)) کئی چیزوں کی فہرست ہے، اس کا حساب نہیں ہوتا",
        }.items():
            self.assertEqual(errors(source), [f"سطر 1: {reason}"])
        for sign, reason in {"ا + 2 ؟": "ا جگہ ہے اور 2 عدد، یہ جمع یا تفریق نہیں ہوتے", "√ا ؟": "ا جگہ ہے، اور جذر صرف عدد کا ہوتا ہے",
                             "ا² ؟": "ا جگہ ہے، اور قوت صرف عدد کی ہوتی ہے", "5 ÷ ا ؟": "ا جگہ ہے، اور تقسیم صرف عدد سے ہوتی ہے",
                             "ا < 3 ؟": "ا جگہ ہے، اور چھوٹا بڑا صرف عدد ہوتے ہیں"}.items():
            self.assertEqual(errors("ا = (3، 4)", sign), [f"سطر 2: {reason}"])
        self.assertEqual(errors("ا + 2 = 5", "ا = (1، 2)"), ["سطر 2: ا عدد ہے اور (1، 2) جگہ، یہ برابر نہیں ہو سکتے"])

    def test_no_worth(self):
        """نام کا نہ ناپ لکھا ہو نہ جگہ تو نہ حساب ہوتا ہے نہ قیمت"""
        why = "{} کا ناپ یا جگہ معلوم نہیں۔ پہلے لکھیں، جیسے {} = 20 یا {} = (3، 4)"
        for lines, name in ((("'ب' = 'ا' + (2، 1)",), "'ا'"), (("'زيد' + 2 = 4",), "'زيد'"), (("'زيد' ؟",), "'زيد'"),
                            (("5 ÷ 'زيد' ؟",), "'زيد'"), (("√'زيد' ؟",), "'زيد'"), (("'زيد' < 5",), "'زيد'"),
                            (("'ا' = (0، 0)", "'ب' ؟"), "'ب'"), (("'م' = 'ل' ÷ 2", "'ل' = 40"), "'ل'"),
                            (("ا : 'ل' + 5", "'ل' = 40"), "'ل'"), (("'م' = 20", "'م' + 'ل' ؟"), "'ل'")):
            line = len(lines) if lines[-1] != "'ل' = 40" else 1
            self.assertEqual(errors(*lines), [f"سطر {line}: {why.format(name, name, name)}"])

    def test_named_size(self):
        """'م' = 20 لکھا ہو تو 'م' ہر حساب میں 20 ہے"""
        self.assertEqual(values("'م' = 20", "'ل' = 'م' × 3 + 1", "'م' ؟", "'ل' ؟", "'م'² ؟", "√'م' ؟", "100 ÷ 'م' ؟", "−'م' ؟"),
                         ["20", "61", "400", "2 × √5", "5", "−20"])
        self.assertEqual(values("'م' = 20", "ا : 'م' + 5", "ا ؟"), ["25"])
        self.assertEqual(values("'م' = 20 + π", "'م' × 2 ؟"), ["40 + 2 × π"])
        self.assertEqual(last("'م' = 20", "'م' < 30 ؟").answer, YES)
        self.assertEqual(last("'م' = 20", "'م' > 'م' + 1 ؟").answer, NO)
        self.assertEqual(errors("'م' = 20", "'م' + 5 = 25"), [])
        self.assertEqual(values("'م' = 20", "'ا' = ('م'، 4)", "'ا' × 2 ؟"), ["(40، 8)"])

    def test_wrong_named_size(self):
        self.assertEqual(errors("'م' = 20", "'م' = 25"), ["سطر 2: حساب غلط ہے: سطر 1 سے 'م' کی قیمت 20 ہے، 25 نہیں"])
        self.assertEqual(errors("'م' = 20", "'م' > 30"), [
            "سطر 2: حساب غلط ہے: سطر 1 سے 'م' کی قیمت 20 ہے اور 20، 30 سے چھوٹا ہے"])
        self.assertEqual(errors("'م' = 0", "5 ÷ 'م' ؟"), [
            "سطر 2: 5 ÷ 'م' کا کوئی جواب نہیں، کیونکہ سطر 1 سے 'م' = 0 ہے۔ صفر سے تقسیم نہیں ہوتی"])
        self.assertEqual(errors("'م' = −4", "√'م' ؟"), [
            "سطر 2: √'م' کا کوئی جواب نہیں، کیونکہ سطر 1 سے 'م' = −4 ہے۔ منفی عدد کا جذر نہیں ہوتا"])
        self.assertEqual(errors("'ا' = (3، 4)", "'م' = 20", "'ا' + 'م' ؟"), [
            "سطر 3: 'ا' جگہ ہے اور 'م' عدد، یہ جمع یا تفریق نہیں ہوتے"])
        self.assertIn("ا عدد نہیں رہتا، 'زيد' بن جاتا ہے، مگر سطر 1 میں ا < 5 ہے", errors("ا < 5", "ا = 'زيد'")[0])
        self.assertEqual(errors("(3 ÷ 0، 1) ؟"), ["سطر 1: 3 ÷ 0 کا کوئی جواب نہیں۔ صفر سے تقسیم نہیں ہوتی"])

    def test_form(self):
        """فہرست کی بھی ایک ہی شکل بنتی ہے"""
        self.assertEqual(calc(Listed((number("1.0"), Arithmetic("+", Pi(None), Pi(None))), None)),
                         Listed((number("1"), Arithmetic("×", number("2"), Pi(None))), None))
        self.assertIsNone(calc(Listed((number("1"), Constant("ا", None)), None)))


class Compared(unittest.TestCase):
    """چھوٹا بڑا"""

    def test_right(self):
        self.assertEqual(answers("5 > 3 ؟", "3 < 5 ؟", "−3 > −5 ؟", "10 ÷ 3 > 3.3333 ؟", "√2 < 1.5 ؟", "2 + 3 < 2 × 3 ؟"), [YES] * 6)
        self.assertEqual(answers("ا = 3", "ا > 2 ؟", "ا < 2 ؟", "ليسَ ا > 5 ؟"), [YES, NO, YES])
        self.assertEqual(errors("5 > 3", "ا = 3", "ا < 4"), [])

    def test_very_close(self):
        """√2 کے بہت قریب کے عدد بھی ٹھیک ملتے ہیں"""
        self.assertEqual(answers("√2 > 1.41421356237309504880168872420969 ؟", "√2 > 1.41421356237309504880168872420970 ؟"), [YES, NO])

    def test_wrong(self):
        self.assertEqual(errors("3 > 5"), ["سطر 1: حساب غلط ہے: 3، 5 سے چھوٹا ہے"])
        self.assertEqual(errors("2 + 3 < 4"), ["سطر 1: حساب غلط ہے: 2 + 3 کا جواب 5 ہے اور 5، 4 سے بڑا ہے"])
        self.assertEqual(last("5 > 5 ؟").notes, ("5، 5 کے برابر ہے",))
        self.assertIn("یہ حکم سطر 1 کے خلاف ہے", errors("ا > 3", "ا = 2")[0])
        self.assertIn("'زيد' کا ناپ یا جگہ معلوم نہیں", errors("'زيد' > 3")[0])

    def test_every(self):
        """0 پر غلط نکلنے والی بات بھی پکڑی جاتی ہے"""
        found = last("س² > س ؟")
        self.assertEqual((found.answer, found.notes), (NO, ("اس کا مطلب ہے کہ ہر س کے لیے یہی ہو، مگر س = 0 پر یہ غلط ہے",)))


class Libraries(unittest.TestCase):
    """لائبریری جوڑنے کا طریقہ"""

    def made(self, text):
        """عارضی فولڈر میں ایک لائبریری"""
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        path = Path(folder.name) / "dugna.py"
        path.write_text(text, encoding="utf-8")
        return path

    whole = """LIBRARY = "دگنا"
LAWS = {"دگنا": "س + س = 2 × س"}


def help(book, known, goal):
    return [book.law("دگنا", goal.left.left)] if goal and hasattr(goal, "left") and hasattr(goal.left, "left") else []
"""

    def test_right(self):
        """ایک قانون والی لائبریری: قانون زبان پڑھتی ہے، اور لائبریری کا ہر قدم زبان جانچتی ہے"""
        library = load(self.made(self.whole))
        self.assertEqual((library.name, list(library.laws)), ("دگنا", ["دگنا"]))
        for libraries, answer in (((library,), YES), ((), LATER)):
            self.assertEqual(evaluate("ا + ا = 2 × ا ؟", libraries).verdicts[0].answer, answer)

    def test_found_beside(self):
        """اسی فولڈر کی فائل، اور ساتھ والے فولڈر کی وہ فائل جس کا نام فولڈر والا ہو۔ جس میں LIBRARY نہ ہو وہ نہیں"""
        here = self.made(self.whole).parent
        for folder, name, text in (("Hisab", "hisab.py", self.whole), ("Hisab", "test_hisab.py", self.whole), ("aur", "aur.py", "x = 1"),
                                   ("zaban", "zaban.py", self.whole), ("zaban", "sath.py", self.whole)):
            (here / folder).mkdir(exist_ok=True)
            (here / folder / name).write_text(text, encoding="utf-8")
        self.assertEqual([path.name for path in library_files(here / "zaban")], ["sath.py", "zaban.py", "hisab.py"])

    def test_unreadable_beside(self):
        """ساتھ والا فولڈر بند ہو یا اس کی فائل UTF-8 نہ ہو تو زبان رکتی نہیں، اسے چھوڑ دیتی ہے"""
        here = self.made(self.whole).parent
        for folder, content in (("band", b""), ("purana", b"\xff\xfe"), ("zaban", self.whole.encode())):
            (here / folder).mkdir()
            (here / folder / f"{folder}.py").write_bytes(content)
        there = Path.is_file

        def is_file(path):
            if path.name == "band.py":
                raise PermissionError(13, "Permission denied")
            return there(path)

        with patch.object(Path, "is_file", is_file):
            self.assertEqual([path.name for path in library_files(here / "zaban")], ["zaban.py"])

    def test_wrong_law(self):
        """جو قانون کسی عدد پر غلط نکلے، یا پڑھا نہ جائے، اس کی لائبریری نہیں جڑتی"""
        with self.assertRaisesRegex(LibraryError, r"لائبریری «دگنا» نہیں جڑی، اس کا قانون «دگنا» 0\.5 پر غلط نکلتا ہے: س \+ س = س × س"):
            load(self.made(self.whole.replace('"س + س = 2 × س"', '"س + س = س × س"')))
        for text in ("س + + س", "س + س", "ا = 5\\nب = 5"):
            with self.assertRaisesRegex(LibraryError, "پڑھا نہیں گیا"):
                load(self.made(self.whole.replace("س + س = 2 × س", text)))

    def test_broken_file(self):
        with self.assertRaisesRegex(LibraryError, r"dugna\.py نہیں چلی \(ZeroDivisionError"):
            load(self.made(self.whole + "1 / 0\n"))

    def test_unattached_is_told(self):
        path = self.made(self.whole + "1 / 0\n")
        with patch.object(evaluator, "library_files", lambda: [path]):
            self.assertIn("dugna.py نہیں چلی", last("ا + 3 = 8", "ا ؟").notes[0])
            self.assertEqual(values("2 + 3 ؟"), ["5"])

    def test_lying_library(self):
        """لائبریری غلط قدم لکھے تو زبان اسے نہیں مانتی"""
        library = load(self.made(self.whole.replace('book.law("دگنا", goal.left.left)', 'book.sum(goal)')))
        self.assertEqual(evaluate("ا + ا = 3 × ا ؟", (library,)).verdicts[0].answer, UNKNOWN)      # ا = 0 پر ہی سچ ہے
        self.assertEqual(evaluate("س + س = 3 × س ؟", (library,)).verdicts[0].answer, NO)

    def test_only_when_needed(self):
        """جس پروگرام میں حرفوں والا حساب نہیں وہ لائبریری کو ہاتھ نہیں لگاتا"""
        with patch.object(evaluator, "library_files", side_effect=AssertionError):
            self.assertEqual(answers("كللُ بشرٍ جسمٌ", "'زيد' بشرٌ", "'زيد' جسمٌ ؟", "إذنْ 'زيد' جسمٌ", "ا = 5", "ا + 3 = 8 ؟"), [YES, PROVED, YES])

    @needs_algebra
    def test_two_libraries(self):
        """دو لائبریریاں ساتھ چلتی ہیں، اور ایک کا نتیجہ دوسری کو ملتا ہے"""
        found = evaluate("ا + 3 = 8\nا + ا = 10 ؟", (load(self.made(self.whole)), *map(load, library_files())))
        self.assertEqual(found.verdicts[-1].answer, YES)


class WrongSums(unittest.TestCase):
    """غلط حساب سطر کے نمبر کے ساتھ پکڑا جاتا ہے"""

    def test_wrong_claim(self):
        self.assertEqual(errors("2 + 3 = 6"), ["سطر 1: حساب غلط ہے: 2 + 3 کا جواب 5 ہے، 6 نہیں"])
        self.assertEqual(errors("6 = 2 + 3"), ["سطر 1: حساب غلط ہے: 2 + 3 کا جواب 5 ہے، 6 نہیں"])
        self.assertEqual(errors("2 = 3"), ["سطر 1: حساب غلط ہے: 2 اور 3 ایک عدد نہیں"])
        self.assertEqual(errors("2 + 3 = 4 + 2"), ["سطر 1: حساب غلط ہے: 2 + 3 کا جواب 5 ہے اور 4 + 2 کا جواب 6"])
        self.assertEqual(errors("10 ÷ 3 = 3.33"), ["سطر 1: حساب غلط ہے: 10 ÷ 3 کا جواب 10/3 (تقریباً 3.3333) ہے، 3.33 نہیں"])
        self.assertEqual(errors("ليسَ 2 + 3 = 5"), ["سطر 1: حساب غلط ہے: 2 + 3 کا جواب 5 ہی ہے"])

    def test_right_claim(self):
        self.assertEqual(errors("2 + 3 = 5", "5 = 2 + 3", "2 + 3 = 4 + 1", "10 ÷ 4 = 2.5", "ليسَ 2 + 3 = 6", "2.0 = 2"), [])

    def test_against_lines(self):
        self.assertEqual(errors("ا = 5", "ب = ا + 3", "ب = 9"), ["سطر 3: حساب غلط ہے: سطر 1 اور 2 سے ب کی قیمت 8 ہے، 9 نہیں"])
        self.assertEqual(errors("ا = 5", "ا = 5.0", "ا + 1 = 6"), [])
        self.assertEqual(errors("ا = 2", "ليسَ ا = 2"), ["سطر 2: حساب غلط ہے: سطر 1 سے ا کی قیمت 2 ہی ہے"])

    def test_wrong_line_is_left(self):
        """غلط سطر آگے نہیں چلتی"""
        self.assertEqual(answers("ا = 5", "ا = 6", "ا = 5 ؟", "ا = 6 ؟"), [YES, NO])

    def test_every_number(self):
        """ویری ایبل کا مطلب ہر ہے"""
        hint = "۔ کسی ایک نامعلوم کی بات ہو تو شروع میں فرضٌ لکھیں"
        self.assertEqual(errors("س × س = س"), [
            f"سطر 1: حساب غلط ہے: اس کا مطلب ہے کہ ہر س کے لیے یہی ہو، مگر س = 2 پر یہ غلط ہے{hint}"])
        self.assertEqual(errors("س = ا"), [f"سطر 1: حساب غلط ہے: اس کا مطلب ہے کہ ہر س کے لیے یہی ہو، اور یہ نہیں ہو سکتا{hint}"])
        for line in ("س + 3 = 7", "س = 5", "س + ص = 10", "س = ص", "ص = 2 × س + 1"):
            self.assertEqual(len(errors(line)), 1, line)
        self.assertEqual(errors("س + ص = ص + س", "س × 0 = 0", "س + 0 = س", "س = س", "س ÷ س = 1"), [])


class ByZero(unittest.TestCase):
    """صفر سے تقسیم"""

    def test_wrong(self):
        for line in ("10 ÷ 0 ؟", "10 ÷ 0 = 5", "10 ÷ 0 = 5 ؟", "فرضٌ 10 ÷ 0 = 5", "ا : 10 ÷ 0", "ليسَ 10 ÷ 0 = 5"):
            self.assertEqual(errors(line), ["سطر 1: 10 ÷ 0 کا کوئی جواب نہیں۔ صفر سے تقسیم نہیں ہوتی"], line)
        self.assertEqual(errors("5 ÷ (3 − 3) ؟"), ["سطر 1: 5 ÷ (3 − 3) کا کوئی جواب نہیں، کیونکہ 3 − 3 = 0 ہے۔ صفر سے تقسیم نہیں ہوتی"])
        self.assertEqual(errors("0 ÷ 0 = 1 ؟")[0], "سطر 1: 0 ÷ 0 کا کوئی جواب نہیں۔ صفر سے تقسیم نہیں ہوتی")

    def test_right(self):
        self.assertEqual(values("0 ÷ 5 ؟", "0 × 7 ؟", "10 ÷ 0.5 ؟"), ["0", "0", "20"])

    def test_through_constants(self):
        self.assertEqual(errors("ا = 0", "5 ÷ ا ؟"), [
            "سطر 2: 5 ÷ ا کا کوئی جواب نہیں، کیونکہ سطر 1 سے ا = 0 ہے۔ صفر سے تقسیم نہیں ہوتی"])
        self.assertEqual(errors("ا = 3", "ب = ا − 3", "7 ÷ ب = 1 ؟"), [
            "سطر 3: 7 ÷ ب کا کوئی جواب نہیں، کیونکہ سطر 1 اور 2 سے ب = 0 ہے۔ صفر سے تقسیم نہیں ہوتی"])

    def test_zero_comes_later(self):
        self.assertEqual(errors("ا = 7 ÷ د", "د = 0"), [
            "سطر 2: اس سے د = 0 ہو جاتا ہے، اور سطر 1 میں 7 ÷ د ہے۔ صفر سے تقسیم نہیں ہوتی"])
        self.assertEqual(errors("ا = 7 ÷ د", "د = 2"), [])

    def test_in_assumption(self):
        found = evaluate("فرضٌ س = 0\nإذنْ 5 ÷ س = 1")
        self.assertEqual([str(error) for error in found.errors], [
            "سطر 2: 5 ÷ س کا کوئی جواب نہیں، کیونکہ سطر 1 سے س = 0 ہے۔ صفر سے تقسیم نہیں ہوتی"])
        self.assertEqual(answers("فرضٌ س = 0", "إذنْ س ÷ 5 = 0"), [PROVED])

    def test_unknown_divisor(self):
        """ہر س کی بات میں تقسیم ہو تو غلطی نہیں، صفر والی جگہ پر وہ چلتی ہی نہیں"""
        self.assertEqual(errors("س ÷ 2 = س × 0.5", "س ÷ ص = س × (1 ÷ ص)"), [])


class NotNumbers(unittest.TestCase):
    """حساب صرف عددوں کا"""

    def test_wrong(self):
        self.assertEqual(errors("ا = 'زيد'", "ا + 3 = 5 ؟"), [
            "سطر 2: ا عدد نہیں، سطر 1 سے وہ 'زيد' ہے۔ حساب صرف عددوں کا ہوتا ہے"])
        self.assertEqual(errors("ا + 1 = 2", "ا = 'زيد'"), [
            "سطر 2: اس سے ا عدد نہیں رہتا، 'زيد' بن جاتا ہے، مگر سطر 1 میں ا + 1 ہے۔ حساب صرف عددوں کا ہوتا ہے"])

    def test_right(self):
        self.assertEqual(errors("ا = 'زيد'", "ا = 'زيد' ؟", "ب = 3", "ب + 1 = 4"), [])


class Questions(unittest.TestCase):
    """ہاں، نہیں، معلوم نہیں، ابھی طے نہیں"""

    def test_plan(self):
        """پلان والی مثال"""
        found = last("ا = 5", "ب = ا + 3", "ب = 8 ؟")
        self.assertEqual(found.answer, YES)
        self.assertEqual(rows_of(found.proof), [
            "1. ا = 5 (سطر 1)", "2. ب = ا + 3 (سطر 2)", "3. 5 + 3 = 8 (حساب)", "4. ب = 5 + 3 (قاعدہ 6، قدم 1 اور 2)",
            "5. ب = 8 (قاعدہ 6، قدم 3 اور 4)"])

    def test_no_with_reason(self):
        found = last("ا = 5", "ب = ا + 3", "ب = 9 ؟")
        self.assertEqual((found.answer, found.notes), (NO, ("ب کی قیمت 8 ہے، 9 نہیں",)))
        self.assertEqual(last("ا = 5", "ب = 8", "ب = ا ؟").notes, ("ب کی قیمت 8 ہے اور ا کی قیمت 5",))
        self.assertEqual(last("ا = 2", "ليسَ ا = 2 ؟").notes, ("ا کی قیمت 2 ہی ہے",))

    def test_unknown(self):
        found = last("ا + 3 = 8 ؟")
        self.assertEqual((found.answer, found.notes), (UNKNOWN, ("ا کی قیمت معلوم نہیں۔ اوپر لکھیں، جیسے ا = 5",)))
        self.assertEqual(last("ا = ب + 1", "ا = 5 ؟").notes, ("ب کی قیمت معلوم نہیں۔ اوپر لکھیں، جیسے ب = 5",))
        self.assertEqual(answers("ا × ا = 25", "ا = 5 ؟", "ا = 6 ؟"), [UNKNOWN, NO])       # −5 بھی ہو سکتا ہے
        self.assertEqual(answers("'زيد' = 'خالد' ؟", "2 + 2 = 4 ؟"), [UNKNOWN, YES])

    @needs_algebra
    def test_equation(self):
        """جو قیمت مساوات سے نکلتی ہے وہ لائبریری ڈھونڈتی ہے، لائبریری نہ ہو تو صرف جانچی جا سکتی ہے"""
        self.assertEqual(answers("ا + 3 = 8", "ا = 5 ؟", "ا = 6 ؟"), [YES, NO])
        alone = evaluate("ا + 3 = 8\nا = 5 ؟\nا = 6 ؟", libraries=())
        self.assertEqual([verdict.answer for verdict in alone.verdicts[1:]], [LATER, NO])
        self.assertEqual(answers("ا + 3 = 8", "ا = 5", "ا + 4 = 9 ؟"), [YES])

    @needs_algebra
    def test_written_equation_is_not_a_value(self):
        """«ا + 3 = 8» لکھا ہونا ا کا عدد معلوم ہونا نہیں، اس سے غلط «رد» نہیں نکلنا چاہیے"""
        self.assertEqual(answers("فرضٌ ا + 3 = 8", "إذنْ ا = 5"), [PROVED])
        self.assertEqual(evaluate("فرضٌ ا + 3 = 8\nإذنْ ا = 5", libraries=()).verdicts[-1].answer, LATER)

    def test_every(self):
        found = last("س × س = س ؟")
        self.assertEqual((found.answer, found.notes), (NO, ("اس کا مطلب ہے کہ ہر س کے لیے یہی ہو، مگر س = 2 پر یہ غلط ہے",)))
        self.assertEqual(answers("س + 3 = 7 ؟", "س = 5 ؟", "س = ص ؟", "س = س ؟"), [NO, NO, NO, YES])
        self.assertEqual(answers("س + ص = ص + س", "ا + 1 = 1 + ا ؟"), [YES])

    @needs_algebra
    def test_every_with_library(self):
        """ہر عدد والی بات قانونوں سے ثابت ہوتی ہے، عدد آزما کر نہیں"""
        self.assertEqual(answers("س + ص = ص + س ؟", "س + 0 = س ؟", "إنْ ليسَ س = 0 فَ س ÷ س = 1 ؟"), [YES, YES, YES])
        found = last("س ÷ س = 1 ؟")
        self.assertEqual((found.answer, found.notes), (LATER, (
            "یہ حساب ہر عدد کے بارے میں ہے۔ س ÷ س میں س صفر نہیں ہو سکتا، یہ شرط بھی لکھیں: إنْ ليسَ س = 0 فَ ...",)))

    @needs_algebra
    def test_true_line_does_not_stop(self):
        """جو سطر خود ثابت ہے اس سے کوئی نئی خبر نہیں، اس لیے دوسرا جواب نہیں رکتا"""
        self.assertEqual(answers("س + ص = ص + س", "'زيد' = 'خالد' ؟"), [UNKNOWN])

    @needs_algebra
    def test_two_values_known(self):
        self.assertEqual(last("ا × ا = 25", "ا = 5 ؟").notes, ("ا کی ایک قیمت طے نہیں، 5 یا −5 ہے",))

    def test_dropped_line(self):
        self.assertEqual(last("2 + 3 = 6", "ا ؟").notes[-1], "سطر 1 غلطی کی وجہ سے شامل نہیں ہوئی، پہلے وہ ٹھیک کریں")

    def test_logic_as_before(self):
        """جس فائل میں حساب نہیں وہاں Kernel والا جواب ہی رہتا ہے"""
        lines = "كللُ بشرٍ جسمٌ\n'زيد' بشرٌ\n'زيد' جسمٌ ؟\n'عمر' جسمٌ ؟\nفرضٌ س بشرٌ\nإذنْ س جسمٌ\nإذنْ س حجرٌ"
        ours, theirs = evaluate(lines), judge(lines)
        self.assertEqual(list(map(describe, ours.verdicts)), list(map(describe, theirs.verdicts)))
        self.assertEqual(list(map(str, ours.errors)), list(map(str, theirs.errors)))
        self.assertEqual(ours.values, [])


class AndOr(unittest.TestCase):
    """حساب وَ اور أوْ کے اندر"""

    def test_or_leaves_the_value(self):
        self.assertEqual(values("ا = 2 أوْ ا = 3", "ليسَ ا = 2", "ا + 1 ؟"), ["4"])
        self.assertEqual(answers("ا = 2 أوْ ا = 3", "ا = 3 ؟"), [UNKNOWN])
        self.assertEqual(values("ا = 2 أوْ ا = 3", "ا ؟"), ["2 یا 3"])

    def test_and_gives_the_values(self):
        self.assertEqual(values("ب = 4 وَ ج = 5", "ب + ج ؟"), ["9"])
        self.assertEqual(answers("ب = 4 وَ ج = 5", "ب + ج = 9 ؟", "ب + ج = 8 ؟"), [YES, NO])

    def test_questions(self):
        self.assertEqual(answers("2 + 2 = 5 أوْ 2 + 2 = 4 ؟", "2 + 2 = 5 وَ 2 + 2 = 4 ؟"), [YES, NO])
        self.assertEqual(answers("2 + 2 = 5 أوْ 2 + 2 = 3 ؟", "2 + 3 = 5 وَ 2 + 2 = 4 ؟"), [NO, YES])

    def test_false_sum_leaves_the_other(self):
        """أوْ کا ایک حصہ غلط حساب ہو تو دوسرا سچ ہے"""
        self.assertEqual(answers("2 + 2 = 5 أوْ 'زيد' بشرٌ", "'زيد' بشرٌ ؟"), [YES])

    def test_wrong(self):
        self.assertEqual(len(errors("2 + 2 = 5 وَ 'عمر' بشرٌ")), 1)
        self.assertEqual(errors("2 + 2 = 5 أوْ 'عمر' بشرٌ"), [])
        self.assertIn("صفر سے تقسیم", errors("ا = 6 ÷ 0 أوْ 'عمر' بشرٌ")[0])
        self.assertEqual(len(errors("ا = 2 أوْ ا = 3", "ا = 4")), 1)


class Proofs(unittest.TestCase):
    """فرضٌ اور إذنْ میں حساب"""

    def test_proved(self):
        self.assertEqual(answers("فرضٌ س = 4", "إذنْ س + 3 = 7", "إذنْ س × س = 16"), [PROVED, PROVED])
        self.assertEqual(answers("ا = 5", "ب = ا + 3", "إذنْ ب × 2 = 16"), [PROVED])

    def test_result_is_for_every(self):
        found = evaluate("فرضٌ س = 4\nإذنْ س + 3 = 7\nفرضٌ ص = 4\nإذنْ ص + 3 = 7")
        self.assertEqual([verdict.answer for verdict in found.verdicts if verdict.answer], [PROVED, PROVED])
        self.assertIsNotNone(found.verdicts[1].general)

    def test_refused(self):
        found = evaluate("فرضٌ س = 4\nإذنْ س + 3 = 8")
        self.assertEqual([verdict.answer for verdict in found.verdicts if verdict.answer], [REFUSED])
        self.assertEqual(str(found.errors[0]), "سطر 2: یہ نتیجہ اوپر کی سطروں سے نہیں نکلتا۔ س + 3 کا جواب 7 ہے، 8 نہیں")

    def test_refused_by_example(self):
        found = evaluate("فرضٌ س × س = 25\nإذنْ س = 5")
        self.assertIn("س = −5", str(found.errors[0]))

    @needs_algebra
    def test_equation(self):
        self.assertEqual(answers("فرضٌ س + 3 = 7", "إذنْ س = 4"), [PROVED])
        self.assertEqual(answers("فرضٌ س³ = 8", "إذنْ س = 2"), [LATER])

    def test_sum_step(self):
        """ہر ثبوت Kernel کے جانچنے والے حصے سے گزرا ہے، اور حساب کا قدم الگ لکھا ہے"""
        steps = last("ا = 5", "ا + 3 = 8 ؟").proof.steps
        self.assertEqual([step.rule for step in steps].count(Rule.SUM), 1)


class Definitions(unittest.TestCase):
    """حساب والی تعریف"""

    double = "س (ضعفٌ) ص : س = 2 × ص"

    def test_right(self):
        self.assertEqual(answers(self.double, "4 (ضعفٌ) 2 ؟", "ا = 10", "ا (ضعفٌ) 5 ؟"), [YES, YES])
        self.assertEqual(values(self.double, "ا (ضعفٌ) 10", "ا ؟"), ["20"])

    def test_wrong(self):
        self.assertEqual(answers(self.double, "5 (ضعفٌ) 2 ؟"), [NO])
        self.assertEqual(len(errors(self.double, "5 (ضعفٌ) 2")), 1)

    def test_unknown(self):
        found = last(self.double, "ا (ضعفٌ) 2 ؟")
        self.assertEqual((found.answer, found.notes), (UNKNOWN, ("ا کی قیمت معلوم نہیں۔ اوپر لکھیں، جیسے ا = 5",)))
        self.assertEqual(answers(self.double, "'زيد' = 'خالد' ؟"), [UNKNOWN])        # تعریف دوسری باتوں کو نہیں روکتی

    def test_two_deep(self):
        lines = self.double, "س (ربعٌ) ص : س (ضعفٌ) (2 × ص)"
        self.assertEqual(answers(*lines, "12 (ربعٌ) 3 ؟", "10 (ربعٌ) 3 ؟", "ا (ربعٌ) 3 ؟"), [YES, NO, UNKNOWN])

    def test_counting(self):
        """قاعدہ بار بار لگا کر 1 سے 5 تک"""
        self.assertEqual(answers("1 عددٌ", "إنْ س عددٌ فَ س + 1 عددٌ", "5 عددٌ ؟"), [YES])


class Everything(unittest.TestCase):
    def test_random_worlds(self):
        """حرفوں کی قیمت چھپا کر سچی سطریں بنتی ہیں۔ «ہاں» اور قیمت کبھی غلط نہ ہو، اور سچی بات پر کبھی «نہیں» نہ آئے"""
        for seed in range(300):
            chance = random.Random(seed)
            hidden = {letter: Fraction(chance.randint(-3, 8), chance.choice((1, 1, 2))) for letter in "ابج"[:chance.randint(1, 3)]}
            lines, right = [], {}
            for turn in range(chance.randint(2, 7)):
                text, answer = random_sum(chance, 2, hidden)
                if answer is None:
                    continue
                if turn < 3:
                    lines.append(f"{text} = {fiker(answer)}")
                elif chance.random() < .4:
                    lines.append(f"{text} ؟")
                    right[len(lines)] = answer
                else:
                    shown = answer + chance.choice((0, 0, 1, Fraction(-1, 3)))
                    lines.append(f"{text} = {fiker(shown)} ؟")
                    right[len(lines)] = shown == answer
            found = evaluate("\n".join(lines))
            self.assertEqual(found.errors, [], lines)
            for value in found.values:
                self.assertIn(written(right[value.line]), value.text.split(" یا "), lines)
            for verdict in found.verdicts:
                if verdict.answer in (YES, NO):
                    self.assertEqual(verdict.answer is YES, right[verdict.line], lines)

    def test_random_and_or(self):
        """وَ اور أوْ سے جڑے ہوئے حساب: جواب وہی جو Python حصوں سے نکالتا ہے"""
        count = {YES: 0, NO: 0}
        for seed in range(150):
            chance = random.Random(seed)
            parts, right = [], []
            for _ in range(chance.choice((2, 2, 3))):
                text, answer = random_sum(chance, 1, {})
                if answer is not None:
                    shown = answer + chance.choice((0, 1))
                    parts.append(f"{text} = {fiker(shown)}")
                    right.append(shown == answer)
            if len(parts) > 1:
                sign, joined = chance.choice((("وَ", all), ("أوْ", any)))
                answer = last(f" {sign} ".join(parts) + " ؟").answer
                self.assertIs(answer, YES if joined(right) else NO, parts)
                count[answer] += 1
        self.assertGreater(min(count.values()), 30)

    def test_never_breaks(self):
        """اتفاقی سطریں، بے معنی بھی۔ Python کی غلطی کبھی نہیں آنی چاہیے"""
        pieces = ("2 + 3", "ا", "ب", "س", "س", "0", "'زيد'", "3.5", "=", "=", "+", "÷", "×", "−", "√", "²", "<", ">", "(", ")", "؟", "؟",
                  "ليسَ", "فرضٌ", "فرضٌ", "إذنْ", "أوْ",
                  "(ضعفٌ)", "بشرٌ", ":", "1 ÷ 0")
        for seed in range(400):
            chance = random.Random(seed)
            source = "\n".join(" ".join(chance.choices(pieces, k=chance.randint(1, 6))) for _ in range(chance.randint(1, 5)))
            found = evaluate(source)
            for verdict in found.verdicts:
                describe(verdict)
            self.assertEqual(len(found.values), sum(verdict.answer is FOUND for verdict in found.verdicts), source)

    def test_long_file(self):
        """ایک سو سطروں کی زنجیر"""
        letters = "ابجدهوزحطيكلمنفقر"
        letters = [letter for letter in letters if not evaluate(f"{letter} = 1\n{letter} ؟").errors]
        lines = [f"{letters[0]} = 1"] + [f"{new} = {old} × 2 + 1" for old, new in zip(letters, letters[1:])]
        self.assertEqual(values(*lines, f"{letters[-1]} ؟"), [str(2 ** len(letters) - 1)])

    def test_same_answer_every_time(self):
        """حد قدم گن کر ہے، سیکنڈ گن کر نہیں، اس لیے جواب ہر بار ایک رہتا ہے"""
        source = "إنْ ليسَ س = 2 فَ 3.5 ÷ (2 − س) + ا × 5 > س\nا = 2 ؟\nا ؟"
        first, second = (list(map(describe, evaluate(source).verdicts)) for _ in range(2))
        self.assertEqual(first, second)
        self.assertEqual(len(first), 3)

    def test_empty(self):
        found = evaluate("")
        self.assertEqual((found.verdicts, found.errors, found.values), ([], [], []))

    def test_show(self):
        screen = io.StringIO()
        with redirect_stdout(screen):
            show("2 + 3 ؟\n2 + 3 = 6", evaluate)
        self.assertEqual(screen.getvalue(), "سطر 1، قیمت کا سوال: قیمت\n  2 + 3 = 5\n  1. 2 + 3 = 5 (حساب)\n"
                                            "غلطی: سطر 2: حساب غلط ہے: 2 + 3 کا جواب 5 ہے، 6 نہیں\n")

    def test_main(self):
        screen = io.StringIO()
        file = Path(evaluator.__file__).with_name("test_sample.txt")
        file.write_text("ا = 5\nا + 3 ؟\n", encoding="utf-8")
        try:
            with patch.object(sys, "argv", ["evaluator.py", str(file)]), redirect_stdout(screen):
                main(evaluate)
        finally:
            file.unlink()
        self.assertIn("ا + 3 = 8", screen.getvalue())


def fiker(answer):
    """Fraction کو فکر کی سطر میں لکھنے کی شکل"""
    text = str(abs(answer)).replace("/", " ÷ ")
    text = f"({text})" if "÷" in text else text
    return f"(−{text})" if answer < 0 else text


def random_sum(chance, depth, hidden):
    """(حساب کی تحریر، اس کا جواب)۔ صفر سے تقسیم ہو تو جواب None"""
    if depth == 0 or chance.random() < .25:
        if hidden and chance.random() < .6:
            return chance.choice(list(hidden.items()))
        answer = Fraction(chance.randint(-9, 20), chance.choice((1, 1, 1, 2, 3, 10)))
        return fiker(answer), answer
    (left, one), (right, two) = (random_sum(chance, depth - 1, hidden) for _ in range(2))
    sign = chance.choice("+−×÷")
    text = f"({left} {sign} {right})"
    if one is None or two is None or sign == "÷" and two == 0:
        return text, None
    return text, {"+": one + two, "−": one - two, "×": one * two, "÷": two and one / two}[sign]


if __name__ == "__main__":
    unittest.main()
