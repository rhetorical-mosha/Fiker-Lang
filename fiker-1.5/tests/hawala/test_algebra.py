"""الجبرا لائبریری کی جانچ: python3 test_algebra.py"""

import random
import sys
import unittest
from fractions import Fraction
from pathlib import Path

for _name in ("evaluator", "Evaluator"):
    sys.path.append(str(Path(__file__).resolve().parent.parent / _name))

import algebra
from evaluator import LibraryError, attach, calc, evaluate
from kernel import Answer, Rule, by_sum, proof_rows, rows_of, text
from types import SimpleNamespace

PROVED, REFUSED, YES, NO, UNKNOWN, LATER, FOUND = Answer
ALGEBRA = attach(algebra)
OF_X, NOT_ZERO, NOT_LESS = "س کی قیمت معلوم ہوئے بغیر یہ حساب طے نہیں ہوا۔ ", "فرضٌ لا س = 0", "فرضٌ لا س < 0"


def run(*lines):
    return evaluate("\n".join(lines), (ALGEBRA,))


def last(*lines):
    return run(*lines).verdicts[-1]


def answers(*lines):
    return [verdict.answer for verdict in run(*lines).verdicts if verdict.answer]


def solved(*equations, asked="س"):
    """مساوات فرض کر کے «س ؟» کا جواب"""
    found = run(*(line if line.startswith("فرضٌ") else f"فرضٌ {line}" for line in equations), f"{asked} ؟")
    return found.values[-1].text if found.values else found.verdicts[-1].answer


def steps(*equations, asked="س"):
    """حل کے قدم: (نئی بات، وجہ بغیر حوالے کے)۔ جو کچھ اوپر سے لیا گیا وہ چھوڑ کر"""
    proof = last(*(line if line.startswith("فرضٌ") else f"فرضٌ {line}" for line in equations), f"{asked} ؟").proof
    return [(text, why.removeprefix("الجبرا: ").partition("، قدم")[0]) for text, why in proof_rows(proof)
            if not why.startswith("سطر") and why != "مان لیا"]


class Laws(unittest.TestCase):
    """قانون: فکر لینگ میں لکھے ہوئے، زبان خود پڑھتی اور آزماتی ہے"""

    def with_law(self, title, text):
        return attach(SimpleNamespace(LIBRARY="الجبرا", LAWS={title: text}, help=algebra.help))

    def test_all_attached(self):
        self.assertEqual(list(ALGEBRA.laws), list(algebra.LAWS))
        self.assertEqual(ALGEBRA.name, "الجبرا")

    def test_each_law_is_true(self):
        """ہر قانون الگ سے پوچھا جائے تو «ہاں»"""
        for title, text in algebra.LAWS.items():
            self.assertEqual(answers(f"{text} ؟"), [YES], title)

    def test_each_law_wrong(self):
        """ہر قانون ذرا سا بدل کر: اب وہ غلط ہے، اس لیے جڑتا نہیں"""
        wrong = {
            "جمع کی ترتیب": "س − ص = ص − س", "جمع کے بریکٹ": "(س − ص) − ع = س − (ص − ع)", "صفر جمع": "س + 1 = س",
            "گھٹانا": "س − ص = س + ص", "نشان بدلنا": "−س = س", "ضرب کی ترتیب": "س × ص = ص + س", "ضرب کے بریکٹ": "(س × ص) + ع = س × (ص + ع)",
            "ایک سے ضرب": "س × 1 = 1", "صفر سے ضرب": "س × 0 = س", "بریکٹ کھولنا": "س × (ص + ع) = س × ص + ع",
            "بانٹنا": "إنْ لا ص = 0 فَ س ÷ ص = ص ÷ س", "بانٹ کر ضرب": "إنْ لا ص = 0 فَ (1 ÷ ص) × ص = ص",
            "مربع": "س^2 = 2 × س", **{f"قوت {n}": f"س^{n} = س^{n - 1} × 2" for n in range(3, 11)},
            "جذر کا مربع": "إنْ لا س < 0 فَ √س = س", "صفر والی ضرب": "إنْ س × ص = 0 فَ س = 0", "مربع منفی نہیں": "إنْ س × ص < 0 فَ س = ص",
            "جذر منفی نہیں": "إنْ لا س < 0 فَ √س < 0", "ایک طرف کا چھوٹا": "إنْ س < ص فَ ص < س",
            "چھوٹے سے چھوٹا": "إنْ س < ص وَ ص < ع فَ ع < س", "تین میں سے ایک": "إنْ لا س < ص فَ س = ص",
            "چھوٹے میں جمع": "إنْ س < ص فَ س + ع < ص", "چھوٹے کو ضرب": "إنْ س < ص فَ س × ع < ص × ع"}
        self.assertEqual(list(wrong), list(algebra.LAWS))
        for title, text in wrong.items():
            with self.assertRaisesRegex(LibraryError, "پر غلط نکلتا ہے", msg=title):
                self.with_law(title, text)

    def test_each_law_is_used(self):
        """کوئی قانون فالتو نہیں: ہر ایک کسی نہ کسی ثبوت میں لگتا ہے"""
        used = set()
        for lines in (("فرضٌ س² − 5 × س + 6 = 0", "س ؟"), ("فرضٌ −س = 4", "س ؟"), (NOT_LESS, "فرضٌ √س = 3", "س ؟"),
                      (NOT_LESS, "فرضٌ √س = −3", "س ؟"), (NOT_ZERO, "فرضٌ 12 ÷ س = 3", "س ؟"), ("فرضٌ س² = −4", "س ؟"),
                      ("(س + ص)^10 = (ص + س)^10 ؟",), ("إنْ لا س < 3 وَ لا س > 3 فَ س = 3 ؟",), ("فرضٌ س > 0", "إذنْ س² > 0"),
                      ("فرضٌ س > ص", "فرضٌ لا ص < ع", "إذنْ 2 × س > 2 × ع"), ("0 × س = 0 ؟",), ("فرضٌ س < ص", "إذنْ لا ص < س")):
            proof = last(*lines).proof
            self.assertIsNotNone(proof, lines)
            used |= {step.extra.title for step in proof.steps if step.rule is Rule.LAW}
        self.assertEqual(set(algebra.LAWS) - used, set())


class OneUnknown(unittest.TestCase):
    """سیدھی مساوات"""

    def test_plan(self):
        """پلان والی مثال، دلیل کے ساتھ"""
        found = last("فرضٌ س + 3 = 7", "س ؟")
        self.assertEqual(found.answer, FOUND)
        self.assertEqual(rows_of(found.proof), ["1. س + 3 = 7 (سطر 1)", "2. س = 7 − 3 (الجبرا: دونوں طرف سے 3 گھٹایا، قدم 1)",
                                               "3. س = 4 (حساب، قدم 2)"])

    def test_each_step(self):
        """ہر قدم کا اپنا نام ہے، جیسے کاپی پر لکھتے ہیں"""
        for equation, answer, why in (
                ("س + 3 = 7", "4", "دونوں طرف سے 3 گھٹایا"), ("3 + س = 7", "4", "دونوں طرف سے 3 گھٹایا"),
                ("س − 3 = 7", "10", "دونوں طرف 3 جمع کیا"), ("10 − س = 4", "6", "دونوں طرف س جمع کیا اور 4 گھٹایا"),
                ("3 × س = 12", "4", "دونوں طرف کو 3 سے بانٹا"), ("س ÷ 4 = 2.5", "10", "دونوں طرف کو 4 سے ضرب دی"),
                ("−س = 4", "−4", "دونوں طرف کا نشان بدلا"), ("2 × س + 3 × س = 10", "2", "س والے حصے جمع کیے"),
                ("5 × س = 3 × س + 8", "4", "س والے حصے ایک طرف، عدد دوسری طرف")):
            self.assertEqual(solved(equation), answer, equation)
            self.assertEqual(steps(equation)[0][1], why, equation)

    def test_unknown_on_the_right(self):
        self.assertEqual([solved("7 = س + 3"), solved("12 = 3 × س"), solved("س = 7 − 3")], ["4", "4", "4"])

    def test_longer(self):
        self.assertEqual([solved("2 × س + 1 = 5 × س − 8"), solved("3 × (س − 2) = 12"), solved("س ÷ 2 + س ÷ 3 = 5"),
                          solved("(س + 1) ÷ 2 = س − 3"), solved("س × √2 = 2"), solved("س + √2 = 2 × √2")],
                         ["3", "6", "6", "7", "√2", "√2"])

    def test_no_number(self):
        """جو مساوات کسی عدد پر سچ نہیں اس کا جواب بھی یہی ہے، ثبوت کے ساتھ"""
        for equation, step in (("س + 1 = س", "1 = 0"), ("0 × س = 5", "−5 = 0"), ("2 × (س + 1) = 2 × س", "2 = 0")):
            self.assertEqual(solved(equation), "کوئی عدد نہیں")
            self.assertEqual(steps(equation)[0], (step, "س دونوں طرف سے کٹ گیا"))

    def test_every_number(self):
        """جو ہر عدد پر سچ ہے اس سے س کی ایک قیمت نہیں نکلتی"""
        for equation in ("س + س = 2 × س", "0 × س = 0", "س − س = 0"):
            found = last(f"فرضٌ {equation}", "س ؟")
            self.assertEqual((found.answer, found.notes), (UNKNOWN, ("س کی ایک قیمت طے نہیں ہوتی، 0 بھی ہو سکتی ہے اور 1 بھی",)))

    def test_therefore(self):
        self.assertEqual(answers("فرضٌ س + 3 = 7", "إذنْ س = 4", "إذنْ س × س = 16"), [PROVED, PROVED])
        found = run("فرضٌ س + 3 = 7", "إذنْ س = 5")
        self.assertEqual(str(found.errors[0]), "سطر 2: یہ نتیجہ اوپر کی سطروں سے نہیں نکلتا۔ س کی قیمت 4 ہے، 5 نہیں")
        self.assertEqual(answers("إنْ س + 3 = 7 فَ س = 4 ؟", "إنْ س + 3 = 7 فَ س = 5 ؟"), [YES, NO])

    def test_constants(self):
        self.assertEqual([value.text for value in run("ا + 3 = 8", "ا ؟", "ا × 2 ؟", "ب = ا + 1", "ب ؟").values], ["5", "10", "6"])
        self.assertEqual(answers("ا + 3 = 8", "ا = 5 ؟", "ا = 6 ؟"), [YES, NO])
        self.assertEqual(len(run("ا + 3 = 8", "ا = 6").errors), 1)

    def test_with_words(self):
        """الجبرا سے نکلی ہوئی قیمت منطق والی سطروں میں بھی کام آتی ہے"""
        self.assertEqual(answers("عددٌ : نوعٌ", "إنْ س = 4 فَ س عددٌ", "ا + 3 = 7", "ا عددٌ ؟"), [YES])
        self.assertEqual(last("ضعفٌ : نسبةٌ", "فرضٌ س (ضعفٌ) 5", "س ؟").notes, ("س کی ایک قیمت طے نہیں ہوتی",))
        self.assertEqual(run("س (ضعفٌ) ص : س = 2 × ص", "فرضٌ س (ضعفٌ) 5", "س ؟").values[0].text, "10")

    def test_random(self):
        """اتفاقی سیدھی مساوات، جواب پہلے سے معلوم"""
        for seed in range(120):
            chance = random.Random(seed)
            answer = Fraction(chance.randint(-12, 12), chance.choice((1, 1, 1, 2, 5)))
            left, one = side(chance, answer)
            right, two = side(chance, answer)
            shift = one(answer) - two(answer)
            found = solved(f"{left} = {right} + {fiker(shift)}")
            if one(answer + 1) - two(answer + 1) == shift:                      # ہر عدد پر سچ ہے
                self.assertEqual(found, UNKNOWN, (left, right))
            else:
                self.assertEqual(found, calc_text(answer), (left, right, shift))


class Squares(unittest.TestCase):
    """مربع والی مساوات"""

    def test_two_values(self):
        self.assertEqual(steps("س² = 9"), [("س = √9 یا س = −√9", "دونوں طرف کا جذر لیا"), ("س = 3 یا س = −3", "حساب")])
        self.assertEqual([solved("س² = 9"), solved("س × س = 9"), solved("2 × س² = 18"), solved("(س + 1)² = 9"), solved("9 = س²")],
                         ["3 یا −3", "3 یا −3", "3 یا −3", "2 یا −4", "3 یا −3"])

    def test_root_that_is_not_whole(self):
        found = run("فرضٌ س² = 2", "س ؟")
        self.assertEqual((found.values[0].text, found.values[0].approx), ("√2 یا −√2", "1.4142 یا −1.4142"))
        self.assertEqual(solved("س² + س = 1"), "(−1 + √5) ÷ 2 یا (−1 − √5) ÷ 2")

    def test_product(self):
        self.assertEqual(steps("س² − 5 × س + 6 = 0"), [
            ("(س − 2) × (س − 3) = 0", "دو حصوں کی ضرب بنائی"), ("س − 2 = 0 یا س − 3 = 0", "ضرب 0 ہے تو ایک حصہ 0 ہے"),
            ("س = 2 یا س = 3", "پہلی میں دونوں طرف 2 جمع کیا، دوسری میں دونوں طرف 3 جمع کیا")])
        self.assertEqual([solved("س² = س"), solved("س × (س − 1) = 0"), solved("س² + 6 × س = 16"), solved("(س − 1) × (س + 2) = 4")],
                         ["0 یا 1", "0 یا 1", "2 یا −8", "2 یا −3"])

    def test_completed_square(self):
        self.assertEqual([why for _, why in steps("س² + س = 1")], [
            "سب کچھ ایک طرف کیا", "مربع پورا کیا", "دونوں طرف کا جذر لیا", "حساب", "دونوں طرف سے 0.5 گھٹایا", "حساب"])

    def test_one_value(self):
        self.assertEqual([solved("س² = 0"), solved("(س − 3)² = 0"), solved("4 × س² − 12 × س + 9 = 0")], ["0", "3", "1.5"])

    def test_no_number(self):
        for equation in ("س² = −4", "س² + 4 = 0", "س² + س + 1 = 0", "(س − 1)² + 3 = 2"):
            self.assertEqual(solved(equation), "کوئی عدد نہیں", equation)
            self.assertIn("کوئی مربع منفی نہیں ہوتا", [why for _, why in steps(equation)])

    def test_one_is_left(self):
        """ساتھ اور بات معلوم ہو تو جو قیمت اس پر پوری نہیں اترتی وہ نکل جاتی ہے"""
        self.assertEqual([solved("س² = 9", "س > 0"), solved("س² = 9", "لا س = 3"), solved("س² = 9", "س + 1 = 4"), solved("س² = 9", "س > 5")],
                         ["3", "−3", "3", "کوئی عدد نہیں"])

    def test_therefore(self):
        self.assertEqual(answers("فرضٌ س² = 9", "إذنْ س = 3 أوْ س = −3"), [PROVED])
        found = run("فرضٌ س² = 9", "إذنْ س = 3")
        self.assertEqual(found.verdicts[-1].answer, REFUSED)
        self.assertIn("مثال: س = −3", str(found.errors[0]))
        self.assertEqual(last("إنْ س² = 9 فَ س = 3 ؟").notes, ("اس کا مطلب ہے کہ ہر س کے لیے یہی ہو، مگر س = −3 پر یہ غلط ہے",))

    def test_random(self):
        """اتفاقی مربع والی مساوات (س − ایک) × (س − دو) = 0، کھول کر اور کسی عدد سے ضرب دے کر"""
        for seed in range(80):
            chance = random.Random(seed)
            one, two = (Fraction(chance.randint(-9, 9), chance.choice((1, 1, 2))) for _ in range(2))
            many = chance.choice((1, 1, 2, -3, Fraction(1, 2)))
            a, b, c = many, -many * (one + two), many * one * two
            moved = chance.choice((0, c, 5))
            found = solved(f"{fiker(a)} × س² + {fiker(b)} × س + {fiker(c - moved)} = {fiker(-moved)}")
            self.assertEqual(set(found.split(" یا ")), {calc_text(one), calc_text(two)}, (a, b, c, moved))

    def test_random_roots(self):
        """جن کا جواب پورا عدد نہیں: جواب مساوات میں رکھ کر دیکھا جاتا ہے"""
        chance, seen = random.Random(5), 0
        while seen < 25:
            b, c = chance.randint(-7, 7), chance.randint(-9, 9)
            if (gap := b * b - 4 * c) <= 0:
                self.assertEqual(solved(f"س² + {fiker(b)} × س + {fiker(c)} = 0") == "کوئی عدد نہیں", gap < 0)
                continue
            found = solved(f"س² + {fiker(b)} × س + {fiker(c)} = 0").split(" یا ")
            self.assertEqual(len(found), 2)
            for answer in found:
                self.assertEqual(run(f"({answer})² + {fiker(b)} × ({answer}) + {fiker(c)} ؟").values[0].text, "0", (b, c))
            seen += 1


class UnderDivision(unittest.TestCase):
    """نامعلوم ÷ یا √ کے نیچے: شرط ساتھ لکھنی پڑتی ہے"""

    def test_with_condition(self):
        self.assertEqual([solved(NOT_ZERO, "12 ÷ س = 3"), solved(NOT_ZERO, "س + 6 ÷ س = 5"), solved("لا س + 1 = 0", "(س − 1) ÷ (س + 1) = 2"),
                          solved(NOT_LESS, "√س = 3"), solved("لا س + 1 < 0", "√(س + 1) = 3")], ["4", "2 یا 3", "−3", "9", "8"])
        self.assertEqual(steps(NOT_ZERO, "12 ÷ س = 3")[0], ("3 × س = 12", "دونوں طرف کو س سے ضرب دی"))
        self.assertEqual(steps(NOT_LESS, "√س = 3")[0], ("س = 3²", "دونوں طرف کا مربع لیا"))
        self.assertEqual(solved(NOT_ZERO, "لا س + 1 = 0", "1 ÷ س = 2 ÷ (س + 1)"), "1")

    def test_without_condition(self):
        """شرط نہ ہو تو جواب نہیں، اور شرط کے لفظ لکھے آتے ہیں"""
        for equation, why in (("12 ÷ س = 3", "12 ÷ س میں س صفر نہیں ہو سکتا، یہ شرط بھی لکھیں: فرضٌ لا س = 0"),
                              ("√س = 3", "√س میں س منفی نہیں ہو سکتا، یہ شرط بھی لکھیں: فرضٌ لا س < 0"),
                              ("5 ÷ (س + 1) = 1", "5 ÷ (س + 1) میں س + 1 صفر نہیں ہو سکتا، یہ شرط بھی لکھیں: فرضٌ لا س + 1 = 0")):
            found = last(f"فرضٌ {equation}", "س ؟")
            self.assertEqual((found.answer, found.notes), (LATER, (OF_X + why,)))
            self.assertIsNot(solved(why.partition("لکھیں: ")[2], equation), LATER)      # جو بتایا وہ لکھنے سے کام چلتا ہے

    def test_square_needs_no_condition(self):
        """مربع منفی ہوتا ہی نہیں، اس لیے شرط نہیں مانگی جاتی"""
        self.assertEqual([solved("√(س²) = 3"), solved("√(س² + 9) = 5"), solved("6 ÷ (س² + 1) = 3")], ["3 یا −3", "4 یا −4", "1 یا −1"])

    def test_condition_from_another_line(self):
        self.assertEqual([solved("س > 2", "12 ÷ س = 3"), solved("س > 0", "√س = 3"), solved("0 < س − 1", "12 ÷ س = 3")], ["4", "9", "4"])

    def test_answer_against_condition(self):
        self.assertEqual([solved("لا س − 1 = 0", "(س² − 1) ÷ (س − 1) = 2"), solved(NOT_LESS, "√س = −3"), solved(NOT_ZERO, "5 ÷ س = 0")],
                         ["کوئی عدد نہیں"] * 3)

    def test_every(self):
        self.assertEqual(answers("إنْ لا س = 0 فَ س ÷ س = 1 ؟", "إنْ لا س = 0 فَ س² ÷ س = س ؟", "إنْ لا س < 0 فَ √س × √س = س ؟"), [YES] * 3)
        self.assertEqual(last("س ÷ س = 1 ؟").notes, (
            "یہ حساب ہر عدد کے بارے میں ہے۔ س ÷ س میں س صفر نہیں ہو سکتا، یہ شرط بھی لکھیں: إنْ لا س = 0 فَ ...",))
        self.assertEqual(last("√(س²) = س ؟").notes, ("اس کا مطلب ہے کہ ہر س کے لیے یہی ہو، مگر س = −1 پر یہ غلط ہے",))

    def test_constant(self):
        self.assertIn("یہ شرط بھی لکھیں: لا ا = 0", last("12 ÷ ا = 3", "ا ؟").notes[0])
        self.assertEqual(run("لا ا = 0", "12 ÷ ا = 3", "ا ؟").values[0].text, "4")


class EveryNumber(unittest.TestCase):
    """ہر عدد والی بات"""

    def test_right(self):
        for line in ("س + ص = ص + س", "س × ص = ص × س", "س × (ص + ع) = س × ص + س × ع", "(س + ص)² = س² + 2 × س × ص + ص²",
                     "(س − ص) × (س + ص) = س² − ص²", "(س + ص)³ = س³ + 3 × س² × ص + 3 × س × ص² + ص³", "−(س − ص) = ص − س",
                     "س − ص = −ص + س", "(س + 1) ÷ 2 = س ÷ 2 + 0.5", "س^10 = س^5 × س^5", "س × √8 = 2 × √2 × س"):
            found = last(f"{line} ؟")
            self.assertEqual(found.answer, YES, line)
            self.assertIn("الجبرا: دونوں طرف کھول کر ایک ہی چیز بنتی ہے", " ".join(rows_of(found.proof)))

    def test_wrong(self):
        for line, where in (("(س + ص)² = س² + ص²", "س = 2، ص = 2"), ("س − ص = ص − س", "س = 0، ص = 1"), ("س² = 2 × س", "س = 1")):
            found = last(f"{line} ؟")
            self.assertEqual(found.answer, NO, line)
            self.assertIn(f"مگر {where}", found.notes[0])

    def test_as_a_line(self):
        self.assertEqual(run("س + ص = ص + س").errors, [])
        self.assertIn("حساب غلط ہے", str(run("س + 1 = س").errors[0]))

    def test_random(self):
        """اتفاقی جملے: کھول کر دوسری طرح لکھا ہوا ہمیشہ «ہاں»، ایک عدد بدل دیا جائے تو «نہیں»"""
        for seed in range(60):
            chance = random.Random(seed)
            text, worth = phrase(chance, 3)
            other = opened(worth)
            self.assertEqual(answers(f"{text} = {other} ؟", f"{text} = {other} + 1 ؟"), [YES, NO], text)


class Bigger(unittest.TestCase):
    """چھوٹا بڑا، حرفوں کے ساتھ"""

    def test_right(self):
        for line in ("إنْ س > 3 فَ س + 1 > 4", "إنْ س > 3 فَ 2 × س > 6", "إنْ س > 3 فَ −س < −3", "إنْ س > 0 فَ س² > 0", "إنْ س > 3 فَ لا س = 2",
                     "إنْ س > ص وَ ص > ع فَ س > ع", "إنْ س > 0 وَ ص > 0 فَ س × ص > 0", "س + 1 > س", "س² > 0 أوْ س² = 0", "إنْ 2 × س + 1 > 7 فَ س > 3",
                     "إنْ لا س < 3 وَ لا س > 3 فَ س = 3", "إنْ س = 5 فَ س > 3",
                     "إنْ س > 0 وَ ص > 0 فَ س + ص > 0", "إنْ س > 2 فَ س² > 4", "إنْ س > 0 وَ س² > 4 فَ س > 2",
                     "إنْ س > ص وَ ص > 0 فَ س² > ص²", "إنْ س × ص > 0 وَ س > 0 فَ ص > 0"):
            self.assertEqual(answers(f"{line} ؟"), [YES], line)
        self.assertEqual(text(last("فرضٌ س > ص", "إذنْ س > ص").general), "ہر س، ص: اگر س > ص تو س > ص")     # جیسے لکھا ویسے ہی

    def test_wrong(self):
        for line in ("إنْ س > 3 فَ س + 1 > 5", "إنْ س > 3 فَ 2 × س > 7", "إنْ س > 3 فَ −س > −3", "إنْ س² > 0 فَ س > 0", "إنْ س > ص فَ ص > س",
                     "إنْ س > ص فَ س² > ص²", "إنْ س² > 4 فَ س > 2", "إنْ س × ص > 0 فَ س > 0",
                     "س > س", "س² > س", "س² > 0"):
            self.assertEqual(answers(f"{line} ؟"), [NO], line)
        self.assertEqual(last("س > ص ؟").notes, ("اس کا مطلب ہے کہ ہر س، ص کے لیے یہی ہو، مگر س = 1، ص = 1 پر یہ غلط ہے",))

    def test_roots(self):
        self.assertEqual(answers("إنْ لا س < 0 فَ لا √س < 0 ؟", "إنْ س > 0 فَ √س > 0 ؟", "إنْ لا س < 0 فَ √س > 0 أوْ √س = 0 ؟",
                                 "إنْ لا س < 0 فَ √س > 0 ؟"), [YES, YES, YES, NO])

    def test_reasons(self):
        def why(*lines):
            return [why.removeprefix("الجبرا: ").partition("، قدم")[0] for _, why in proof_rows(last(*lines).proof)][-1]
        self.assertEqual(why("فرضٌ س > 3", "إذنْ س + 1 > 4"), "دونوں طرف ایک جیسا عمل کیا")
        self.assertEqual(why("فرضٌ س > ص", "فرضٌ ص > ع", "إذنْ س > ع"), "اوپر کی باتیں جوڑ کر")
        self.assertEqual(why("فرضٌ س > 3", "إذنْ س > 2"), "اوپر کی بات سے نکلا")
        self.assertEqual(why("فرضٌ لا س < 3", "فرضٌ لا س > 3", "إذنْ س = 3"), "نہ چھوٹا ہے نہ بڑا")

    def test_against(self):
        """جو باتیں ساتھ نہیں چل سکتیں وہ پکڑی جاتی ہیں"""
        self.assertEqual(solved("س > 3", "س < 2"), "کوئی عدد نہیں")
        self.assertEqual(len(run("ا > 3", "ا + 1 < 4").errors), 1)
        self.assertEqual(run("ا > 3", "ا + 1 < 5").errors, [])

    def test_random(self):
        """اتفاقی باتیں: «ہاں» اور «نہیں» عدد رکھ کر دیکھے ہوئے سے کبھی نہ ٹکرائیں"""
        count = {YES: 0, NO: 0, LATER: 0, UNKNOWN: 0}
        for seed in range(150):
            chance = random.Random(seed)
            parts = []
            for _ in range(3):
                (left, one), (right, two) = side(chance, None), (str(number := chance.randint(-5, 5)).replace("-", "−"), lambda _, number=number: number)
                more = chance.random() < .5
                parts.append((f"{left} {'>' if more else '<'} {right}", lambda x, one=one, two=two, more=more: (one(x) > two(x)) is more and one(x) != two(x)))
            (first, one), (second, two), (third, three) = parts
            answer = last(f"إنْ {first} وَ {second} فَ {third} ؟").answer
            count[answer] += 1
            wrong = [x for x in (Fraction(top, 4) for top in range(-200, 200)) if one(x) and two(x) and not three(x)]
            if answer in (YES, NO):
                self.assertEqual(answer is YES, not wrong, (first, second, third))
        self.assertGreater(min(count[YES], count[NO]), 20, count)
        self.assertEqual(count[UNKNOWN], 0)


class LeftOut(unittest.TestCase):
    """جو ابھی نہیں ہوتا: غلط جواب نہیں آتا، وجہ آتی ہے"""

    def test_reason(self):
        for lines, why in ((("س³ = 8",), "ابھی صرف سیدھی اور مربع والی مساوات حل ہوتی ہے، اس سے بڑی قوت والی نہیں"),
                           (("لا س = 0", "لا س + 1 = 0", "1 ÷ س + 1 ÷ (س + 1) = 1"), "حرف کئی جگہ ÷ یا √ کے نیچے ہو تو مساوات ابھی حل نہیں ہوتی")):
            found = last(*(f"فرضٌ {line}" for line in lines), "س ؟")
            self.assertEqual((found.answer, found.notes), (LATER, (OF_X + why,)))

    def test_some_answers(self):
        """کچھ قیمتیں مثال سے مل جائیں تو بھی یہ نہیں کہا جاتا کہ سب مل گئیں"""
        most = "ابھی صرف سیدھی اور مربع والی مساوات حل ہوتی ہے، اس سے بڑی قوت والی نہیں"
        for equation, two, why in (("س⁴ = 16", "2 بھی ہو سکتی ہے اور −2", most), ("س × (س² − 4) = 0", "0 بھی ہو سکتی ہے اور 2", most),
                                   ("6 ÷ (س² − 1) = 2", "2 بھی ہو سکتی ہے اور −2",
                                    "6 ÷ (س² − 1) میں س² − 1 صفر نہیں ہو سکتا، یہ شرط بھی لکھیں: فرضٌ لا س² − 1 = 0")):
            found = last(f"فرضٌ {equation}", "س ؟")
            self.assertEqual((found.answer, found.notes),
                             (UNKNOWN, (f"س کی ایک قیمت طے نہیں ہوتی، {two} بھی", f"سب قیمتیں ابھی نہیں نکلیں۔ {why}")))
        self.assertEqual(last("فرضٌ س > 0", "إذنْ √(س²) = س").notes[0],
                         OF_X + "√(س²) ابھی سادہ نہیں ہوتا، جذر کے اندر حرف کا مربع ابھی نہیں کھلتا")

    def test_named_size(self):
        """نام کا ناپ لکھا ہو تو مساوات اس سے بھی حل ہوتی ہے"""
        self.assertEqual(run("'م' : فردٌ", "'م' = 20", "فرضٌ س + 'م' = 50", "س ؟").values[-1].text, "30")
        self.assertEqual(run("'م' : فردٌ", "'م' = 20", "فرضٌ 'م' × س = 3 × 'م'", "س ؟").values[-1].text, "3")

    def test_impossible_half(self):
        """«یا» کا ایک حصہ ناممکن ہو (جذر منفی عدد کے برابر) تو پروگرام نہیں ٹوٹتا"""
        self.assertEqual(last("فرضٌ س > 0", "فرضٌ (√(س + 1))² = 2", "س ؟").answer, LATER)

    def test_two_unknowns(self):
        found = last("فرضٌ س + ص = 5", "فرضٌ س − ص = 1", "س ؟")
        self.assertEqual((found.answer, found.notes), (LATER, (
            "س اور ص کی قیمت معلوم ہوئے بغیر یہ حساب طے نہیں ہوا۔ ایک سے زیادہ نامعلوم والی مساوات ابھی حل نہیں ہوتی",)))
        self.assertEqual(last("فرضٌ س + ص = 5", "س ؟").notes, ("س کی ایک قیمت طے نہیں ہوتی، 0 بھی ہو سکتی ہے اور 1 بھی",))

    def test_one_known(self):
        """دو حرف ہوں مگر ایک کی قیمت معلوم ہو تو دوسرا نکل آتا ہے"""
        self.assertEqual([solved("س = 2", "س + ص = 5", asked="ص"), solved("س + 3 = 7", "ص = 2 × س", asked="ص")], ["3", "8"])
        self.assertEqual(answers("فرضٌ س + 3 = ص", "إذنْ س = ص − 3"), [PROVED])


class Everything(unittest.TestCase):
    def test_never_breaks(self):
        """اتفاقی سطریں، بے معنی بھی۔ Python کی غلطی کبھی نہیں آنی چاہیے، اور قیمت مساوات پر پوری اترنی چاہیے"""
        pieces = ("س", "س", "ص", "ا", "0", "1", "2", "3", "+", "−", "×", "÷", "²", "√", "(", ")")
        for seed in range(500):
            chance = random.Random(seed)

            def words(least, most):
                return " ".join(chance.choices(pieces, k=chance.randint(least, most)))
            lines = [f"فرضٌ {words(1, 5)} {chance.choice('==<>')} {words(1, 3)}" for _ in range(chance.randint(1, 2))]
            run(*lines, "س ؟", f"إذنْ س {chance.choice('=<>')} {words(1, 2)}")

    def test_each_step_is_checked(self):
        """لائبریری کا ایک بھی قدم زبان کی جانچ سے بچ کر نہیں گزرتا: قاعدہ، حساب، یا جڑی ہوئی لائبریری کا قانون"""
        proof = last("فرضٌ س² − 5 × س + 6 = 0", "س ؟").proof
        laws = set(ALGEBRA.laws.values())
        for step in proof.steps:
            if step.rule is Rule.LAW:
                self.assertIn(step.extra, laws)
            if step.rule is Rule.SUM:
                self.assertTrue(by_sum(calc, step.fact))
        self.assertGreater(len(proof.steps), 100)


def fiker(answer):
    """Fraction کو فکر کی سطر میں لکھنے کی شکل"""
    text = str(abs(Fraction(answer))).replace("/", " ÷ ")
    text = f"({text})" if "÷" in text else text
    return f"(−{text})" if answer < 0 else text


def calc_text(answer):
    return run(f"{fiker(answer)} ؟").values[0].text


def side(chance, _):
    """سیدھا جملہ جیسے 3 × (س − 2) + 1، اور س سے اس کی قیمت"""
    a, b, c = chance.choice((-3, -2, -1, 1, 2, 3, 4)), chance.randint(-5, 5), chance.randint(-9, 9)
    shape = chance.randrange(4)
    if shape == 0:
        return f"{fiker(a)} × (س + {fiker(b)}) + {fiker(c)}", lambda x: a * (x + b) + c
    if shape == 1:
        return f"س ÷ {fiker(a)} − {fiker(b)}", lambda x: Fraction(x) / a - b
    if shape == 2:
        return f"{fiker(c)} − {fiker(a)} × س", lambda x: c - a * x
    return f"{fiker(a)} × س + س + {fiker(b)}", lambda x: a * x + x + b


def phrase(chance, depth):
    """(جملے کی تحریر، اس کی قیمت {حرفوں کی قوتیں: عدد})"""
    if depth == 0 or chance.random() < .2:
        letter = chance.choice("سصع")
        if chance.random() < .3:
            number = chance.randint(1, 4)
            return str(number), {(): number}
        return letter, {(letter,): 1}
    if chance.random() < .15:
        text, worth = phrase(chance, 1)
        return f"({text})²", product_of(worth, worth)
    (left, one), (right, two) = phrase(chance, depth - 1), phrase(chance, depth - 1)
    sign = chance.choice("+−×")
    if sign == "×":
        return f"({left}) × ({right})", product_of(one, two)
    many = 1 if sign == "+" else -1
    return f"({left}) {sign} ({right})", {key: one.get(key, 0) + many * two.get(key, 0) for key in {**one, **two}}


def product_of(one, two):
    found = {}
    for left, a in one.items():
        for right, b in two.items():
            key = tuple(sorted(left + right))
            found[key] = found.get(key, 0) + a * b
    return found


def opened(worth):
    """کھلا ہوا جملہ، ٹکڑے الٹی ترتیب میں"""
    parts = [" × ".join([fiker(number), *reversed(letters)]) for letters, number in sorted(worth.items(), reverse=True) if number]
    return " + ".join(parts) or "0"


if __name__ == "__main__":
    unittest.main()
