"""1.1 کی نئی باتوں کی Evaluator جانچ: python3 -m unittest discover -s tests -p test_evaluator_11.py

ساتھ 1 اور 0 کے حساب کی جانچ بھی ہے۔
"""

import unittest

from elaborator import _term as term_text, elaborate, opposite
from evaluator import ZeroOneNumbers, evaluate, tidy
from kernel import Answer

TREE = ("حييٌ : نوعٌ", "نطقٌ : نوعٌ", "صهلٌ : نوعٌ", "بشرٌ : حييٌ × نطقٌ", "فرسٌ : حييٌ × صهلٌ")
APART = (*TREE, "لا شيءَ نطقٍ صهلٌ")
LENGTH = ("سنمٌ : طولٌ", "مترٌ = 100 × سنمٌ")


def run(*lines):
    return evaluate("\n".join(lines))


def value(*lines):
    result = run(*lines)
    assert not result.errors, (lines, [str(error) for error in result.errors])
    return result.values[-1].text


def answer(*lines):
    result = run(*lines)
    assert not result.errors, (lines, [str(error) for error in result.errors])
    return result.verdicts[-1].answer


class Individuals(unittest.TestCase):
    def test_common_genus(self):
        self.assertEqual(value(*APART, "2 بشرٌ + 3 فرسٌ ؟"), "5 حيي")

    def test_not_written_apart(self):
        self.assertEqual(answer(*TREE, "2 بشرٌ + 3 فرسٌ ؟"), Answer.UNKNOWN)

    def test_one_inside_another(self):
        self.assertEqual(answer(*TREE, "2 بشرٌ + 3 حييٌ ؟"), Answer.UNKNOWN)
        self.assertEqual(value(*TREE, "5 حييٌ − 2 بشرٌ ؟"), "3 حيي")


class Division(unittest.TestCase):
    def test_difference(self):
        self.assertEqual(value(*TREE, "بشرٌ ÷ حييٌ ؟"), "نطق")
        self.assertEqual(value(*TREE, "بشرٌ ÷ نطقٌ ؟"), "حيي")
        self.assertEqual(value(*TREE, "بشرٌ ÷ بشرٌ ؟"), "شيء")
        self.assertEqual(answer(*TREE, "بشرٌ ÷ حييٌ = نطقٌ ؟"), Answer.YES)

    def test_only_by_definition(self):
        self.assertEqual([error.line for error in run(*TREE, "فرسٌ ÷ نطقٌ ؟").errors], [6])


class Units(unittest.TestCase):
    def test_sum(self):
        self.assertEqual(value(*LENGTH, "2 مترٌ + 30 سنمٌ ؟"), "230 سنم")
        self.assertEqual(value(*LENGTH, "2 مترٌ + 3 مترٌ ؟"), "5 متر")

    def test_ratio(self):
        self.assertEqual(value(*LENGTH, "مترٌ ÷ سنمٌ ؟"), "100")
        self.assertEqual(answer(*LENGTH, "مترٌ × 2 = 200 سنمٌ ؟"), Answer.YES)

    def test_wrong_claim(self):
        self.assertEqual([error.line for error in run(*LENGTH, "مترٌ × 2 = 20 سنمٌ").errors], [3])

    def test_unlike(self):
        self.assertEqual([error.line for error in run(*LENGTH, "سيرٌ : وزنٌ", "2 مترٌ + 3 سيرٌ ؟").errors], [4])

    def test_logic_beside_units(self):
        self.assertEqual(answer(*TREE, *LENGTH, "مترٌ × 2 = 200 سنمٌ", "'زيد' : فردٌ", "'زيد' حييٌ ؟"), Answer.UNKNOWN)


class UnitsInCondition(unittest.TestCase):
    PEOPLE = ("وزنٌ : مقياسٌ", "رطلٌ : وزنٌ", "ساخنٌ : نوعٌ", "'قد' : فردٌ", "'زيد' : فردٌ")

    def heated(self, worth, condition):
        return answer(*LENGTH, *self.PEOPLE[1:], f"'قد' = {worth}", f"إنْ {condition} فَ 'زيد' ساخنٌ", "'زيد' ساخنٌ ؟")

    def test_same_and_different_units(self):
        self.assertEqual(self.heated("92 سنمٌ", "'قد' > 80 سنمٌ"), Answer.YES)
        self.assertEqual(self.heated("2 مترٌ", "'قد' > 80 سنمٌ"), Answer.YES)
        self.assertEqual(self.heated("2 مترٌ", "'قد' = 200 سنمٌ"), Answer.YES)
        self.assertNotEqual(self.heated("92 سنمٌ", "'قد' > 1 مترٌ"), Answer.YES)

    def test_different_measures_are_not_compared(self):
        for condition in ("'قد' > 80 رطلٌ", "'قد' < 80 رطلٌ", "'قد' = 92 رطلٌ", "'قد' > 80"):
            self.assertNotEqual(self.heated("92 سنمٌ", condition), Answer.YES, condition)


class EveryNumber(unittest.TestCase):
    """«ہر عدد» والی غلط بات خلف کے بغیر رد ہوتی ہے: اسے عددوں پر رکھ کر ٹکراؤ دیکھا جاتا ہے۔"""

    def test_refused(self):
        for line in ("ا = س", "س = 5", "س = ص", "س + 1 = س", "س × س = س", "س < 5", "س = −س", "(س + 1)^2 = س^2 + 1"):
            self.assertEqual([error.line for error in run(line).errors], [1], line)
        self.assertEqual([error.line for error in run("س × ا = ا", "ا = 2").errors], [2])

    def test_accepted(self):
        for line in ("س + 0 = س", "س + ص = ص + س", "ا × س = س", "ا + س = س", "(س + 1)^2 = س^2 + 2 × س + 1"):
            self.assertFalse(run(line).errors, line)

    def test_power_that_is_not_whole(self):
        for worth in ("0.5", "−1"):
            run(f"فرضٌ 2 = {worth}", "إذنْ (2 + 3)^2 = 25")           # پہلے پروگرام بند ہو جاتا تھا


class UnknownLetter(unittest.TestCase):
    """«ہر عدد» والی بات جو نامعلوم حرف کی کسی قیمت پر سچ نہ ہو سکے، رد ہوتی ہے۔"""

    def test_refused(self):
        for line in ("س < ا", "ا < س", "س + ا = 5", "س × ا = 6", "ا < ا", "3 × (س − س) < 3 + (س + 5)",
                     "(س − ا)^2 > 10", "س × (ا − 1) + ا = 2"):
            self.assertEqual([error.line for error in run(line).errors], [1], line)
        self.assertEqual([error.line for error in run("ا > 5", "س × ا = س").errors], [2])

    def test_accepted(self):
        for line in ("ا + 0 = ا", "ا × 0 = 0", "س + ا = ا + س", "ا = 7", "ا > 5", "س × ا = س", "ا + س = س",
                     "س × ا < 6", "س^2 > ا", "س + ا > س", "س × س + ا > 0", "س × (ا − 1) + ا = 1"):
            self.assertFalse(run(line).errors, line)


class InsideCondition(unittest.TestCase):
    """«اگر»، «اور» اور «یا» کے اندر کی بات جو کسی قیمت پر سچ نہ ہو سکے، رد ہوتی ہے۔"""

    def test_refused(self):
        for line in ("إنْ س + 3 > 5 فَ ا > ا", "إنْ س > 5 فَ ا + 1 = ا", "إنْ س > 5 فَ ا > س", "إنْ س > 5 فَ س < 3",
                     "إنْ س > 5 أوْ س < 2 فَ ا > ا", "ا > ا أوْ ب > ب", "إنْ س ≠ 7 فَ ا > ا", "س − 4 < 5 وَ 1 > ا",
                     "5 < س + 4 وَ س − 4 ≠ ا"):
            self.assertEqual([error.line for error in run(line).errors], [1], line)

    def test_refused_with_the_line_above(self):
        for above, line in (("ا > 5", "ا < 2"), ("ا = ب + 1", "ا < ب"), ("إنْ ا > 5 فَ ب > ب", "ا = 7")):
            self.assertEqual([error.line for error in run(above, line).errors], [2], line)

    def test_accepted(self):
        for line in ("إنْ س > 5 فَ س > 3", "إنْ س > 5 فَ ا > 3", "إنْ ا > 5 فَ ا > ا", "إنْ س > 5 فَ ا > ا أوْ ب > 2",
                     "إنْ س > 5 وَ س < 2 فَ ا > ا", "إنْ س > ا وَ س < ب فَ ا < ب", "إنْ س ≠ 7 فَ ا > 2",
                     "س + 1 > س وَ ا > 2"):
            self.assertFalse(run(line).errors, line)

    def test_letters_multiplied(self):
        """حرف ضرب حرف، اور مربع"""
        for *above, line in (("إنْ س > 5 فَ ا × س = 6",), ("إنْ س² = 4 فَ ا > ا",), ("ا × ب > 0", "ا > 0", "ب < 0"), ("ا² < ا", "ا > 1")):
            self.assertEqual([error.line for error in run(*above, line).errors], [len(above) + 1], line)
        for lines in (("إنْ س > 5 فَ ا × س > 6",), ("إنْ س² = 4 فَ ا > 5",), ("ا × ب > 0", "ا < 0", "ب < 0"), ("ا² < ا", "ا < 1"),
                      ("ا × ب = 6", "ا > 2", "ب > 2")):
            self.assertFalse(run(*lines).errors, lines)

    def test_letter_with_its_square(self):
        """حرف اپنے مربع کے ساتھ: بے حد بڑا عدد اور پورا نہ نکلنے والا جذر بھی دیکھا جاتا ہے"""
        for *above, line in (("ب² < ب − 4",), ("إنْ س > 5 فَ ا > س²",), ("إنْ ا < س² فَ س × س = ا",), ("ا > س² وَ 1 ≠ س − 4",),
                             ("ا² < ب", "ب < 2 × ا − 2"), ("ا² = 2", "ا > 1.42"), ("إنْ س² = 7 فَ س > 1",), ("إنْ 1 < س فَ س × س > 2",)):
            self.assertEqual([error.line for error in run(*above, line).errors], [len(above) + 1], line)
        for lines in (("ب² < ب + 4",), ("ب² < ب",), ("إنْ س > 5 فَ س² > ا",), ("ا² < ب", "ب < 2 × ا"), ("ا² = 2", "ا > 1.41", "ا < 1.42"),
                      ("إنْ س² = 7 فَ س > −3",), ("إنْ س² < 2 فَ س < ا", "ا = 1.42")):
            self.assertFalse(run(*lines).errors, lines)

    def test_no_wrong_yes_after_it(self):
        self.assertNotEqual(run("إنْ س + 3 > 5 فَ ا > ا", "ا > ا ؟").verdicts[-1].answer, Answer.YES)
        self.assertNotEqual(run("إنْ س² = 4 فَ ا > ا", "ا > ا ؟").verdicts[-1].answer, Answer.YES)


class ZeroOneSum(unittest.TestCase):
    """عدد، نوع، ناپ اور جذر والی سب سطریں ایک ساتھ 1 اور 0 کے حساب میں۔ ہر فہرست کی آخری سطر رد ہونی چاہیے۔"""

    KINDS = ("بشرٌ : نوعٌ", "حجرٌ : نوعٌ", "شغلٌ : نوعٌ", "'زيد' : فردٌ", "'عمر' : فردٌ", "سنمٌ : طولٌ", "مترٌ = 100 × سنمٌ")

    def errors(self, *lines):
        return [error.line - len(self.KINDS) for error in run(*self.KINDS, *lines).errors]

    def test_impossible_together(self):
        for lines in (("إنْ س > 3 فَ س حجرٌ", "إنْ س حجرٌ فَ س شغلٌ", "لا شيءَ حجرٍ شغلٌ"),
                      ("إنْ س بشرٌ فَ س − 3 < 8", "إنْ س > 3 فَ س بشرٌ"),
                      ("'عمر' > 5 سنمٌ", "'عمر' < 3 سنمٌ"), ("'عمر' > 2 مترٌ", "'عمر' < 150 سنمٌ"),
                      ("لا ا > ب", "لا ب > ا", "ا ≠ ب"), ("إنْ س × س = 7 فَ س < ب", "ب < 2"),
                      ("ا × ب > 0", "ا > 0", "ب < 0")):
            self.assertEqual(self.errors(*lines), [len(lines)], lines)

    def test_possible_together(self):
        for lines in (("إنْ س > 3 فَ س حجرٌ", "إنْ س حجرٌ فَ س شغلٌ", "لا شيءَ بشرٍ شغلٌ"),
                      ("إنْ س بشرٌ فَ س < 8", "إنْ س > 9 فَ س لا بشرٌ"), ("'عمر' > 3 سنمٌ", "'عمر' < 1 مترٌ"),
                      ("لا ا > ب", "لا ب > ا", "ا = ب"), ("إنْ س × س = 7 فَ س < ب", "ب < 3"), ("ا × ب > 0", "ا < 0", "ب < 0")):
            self.assertEqual(self.errors(*lines), [], lines)

    def test_measure_and_kind(self):
        """ناپ والی سطر کے بعد نوع کا سوال یا دعویٰ"""
        self.assertEqual(answer(*self.KINDS, "'زيد' < 5 سنمٌ", "'زيد' بشرٌ ؟"), Answer.UNKNOWN)
        self.assertEqual(self.errors("'زيد' = 9 سنمٌ", "إنْ س > 3 سنمٌ فَ س بشرٌ", "'زيد' لا بشرٌ"), [3])


class BeforeAlgebra(unittest.TestCase):
    """الجبرا سے پہلے ٹھیک کی گئی تین کمیاں"""

    def test_root_and_its_negative_do_not_loop(self):
        """√2 کی جگہ −√2 اور پھر اس کے اندر √2 کی جگہ −√2 رکھتے رہنے سے پروگرام کبھی ختم نہ ہوتا تھا"""
        for one, two in (("√2", "−√2"), ("−√2", "√2")):
            result = run(f"ا = {one}", f"ا = {two}", "ا ؟")
            self.assertEqual([error.line for error in result.errors], [2])
            self.assertEqual(result.values[-1].text, one)

    def test_equality_stays_as_written(self):
        fact = elaborate("فرضٌ س + 3 = 7").lines[0].gates[0]
        self.assertEqual((term_text(fact.left), term_text(fact.right)), ("س + 3", "7"))

    def test_letters_inside_letters_are_numbers(self):
        """«ہر س، ص: س + ص = ص + س» کا الٹ کسی عدد پر سچ نہیں، اس لیے یہ سوال لائبریری تک پہنچتا ہے"""
        goal = tidy(elaborate("س + ص = ص + س ؟").lines[0].gates[0])
        self.assertEqual(ZeroOneNumbers({}, {}, False).is_zero({0: [opposite(goal)]}), [0])

    def test_two_measured_individuals(self):
        kinds = "بشرٌ : نوعٌ", "'زيد' : فردٌ", "'بكر' : فردٌ", "سنمٌ : طولٌ"
        for lines in (("'زيد' = 9 سنمٌ", "'بكر' = 7 سنمٌ"), ("9 سنمٌ = 'زيد'", "7 سنمٌ = 'بكر'")):
            result = run(*kinds, *lines, "إنْ س > 3 سنمٌ فَ س بشرٌ", "'بكر' لا بشرٌ")
            self.assertEqual([error.line for error in result.errors], [8], lines)


class ManyNumbers(unittest.TestCase):
    """بہت سے عددوں والی مثال ڈھونڈنے کا جواب وہی رہتا ہے۔"""

    def test_sensors(self):
        lines, asked = ["شغلٌ : نوعٌ"], []
        for i, (sensor, pump) in enumerate(zip(("سمبم", "سمبر", "سمبس", "سمبد"), ("فمبم", "فمبر", "فمبس", "فمبد"))):
            lines += [f"'{sensor}' : فردٌ", f"'{pump}' : فردٌ", f"'{sensor}' = {90 + i if i < 2 else 70 + i}",
                      f"إنْ '{sensor}' > 80 فَ '{pump}' شغلٌ"]
            asked.append(f"'{pump}' شغلٌ ؟")
        result = run(*lines, *asked)
        self.assertFalse(result.errors)
        self.assertEqual([v.answer for v in result.verdicts if v.answer], [Answer.YES, Answer.YES, Answer.LATER, Answer.LATER])


if __name__ == "__main__":
    unittest.main()
