"""1.1 کی نئی باتوں کی Kernel جانچ: python3 -m unittest discover -s tests -p test_kernel_11.py

ساتھ 1 اور 0 کے حساب کی جانچ بھی ہے۔
"""

import itertools
import unittest

from elaborator import opposite
from kernel import Answer, Checker, Refused, Rule, Step, judge

MAN = ("حييٌ : نوعٌ", "نطقٌ : نوعٌ", "جسمٌ : نوعٌ", "حجرٌ : نوعٌ", "بشرٌ : حييٌ × نطقٌ", "'زيد' : فردٌ")


def answer(*lines):
    result = judge("\n".join((*MAN, *lines)))
    assert not result.errors, (lines, [str(error) for error in result.errors])
    return result.verdicts[-1].answer


class FirstFigure(unittest.TestCase):
    def test_four_moods(self):
        for lines in (("كللُ بشرٍ حييٌ", "كللُ حييٍ جسمٌ", "كللُ بشرٍ جسمٌ ؟"),
                      ("كللُ بشرٍ حييٌ", "لا شيءَ حييٍ حجرٌ", "لا شيءَ بشرٍ حجرٌ ؟"),
                      ("كللُ حييٍ جسمٌ", "بعضُ حجرٍ حييٌ", "بعضُ حجرٍ جسمٌ ؟"),
                      ("لا شيءَ حييٍ حجرٌ", "بعضُ جسمٍ حييٌ", "بعضُ جسمٍ لا حجرٌ ؟")):
            self.assertEqual(answer(*lines), Answer.YES, lines)

    def test_second_and_third(self):
        for figure, lines in (("دوسری شکل، پہلی", ("كللُ بشرٍ حييٌ", "لا شيءَ حجرٍ حييٌ", "لا شيءَ بشرٍ حجرٌ ؟")),
                              ("دوسری شکل، دوسری", ("لا شيءَ حجرٍ جسمٌ", "كللُ طيرٍ جسمٌ", "لا شيءَ حجرٍ طيرٌ ؟")),
                              ("دوسری شکل، تیسری", ("بعضُ جسمٍ طيرٌ", "لا شيءَ حجرٍ طيرٌ", "بعضُ جسمٍ لا حجرٌ ؟")),
                              ("دوسری شکل، چوتھی", ("بعضُ جسمٍ لا طيرٌ", "كللُ حجرٍ طيرٌ", "بعضُ جسمٍ لا حجرٌ ؟")),
                              ("تیسری شکل، پہلی", ("بعضُ طيرٍ شيءٌ", "كللُ طيرٍ جسمٌ", "كللُ طيرٍ حجرٌ", "بعضُ جسمٍ حجرٌ ؟")),
                              ("تیسری شکل، دوسری", ("بعضُ طيرٍ شيءٌ", "كللُ طيرٍ جسمٌ", "لا شيءَ طيرٍ حجرٌ", "بعضُ جسمٍ لا حجرٌ ؟")),
                              ("تیسری شکل، تیسری", ("بعضُ طيرٍ جسمٌ", "كللُ طيرٍ حجرٌ", "بعضُ جسمٍ حجرٌ ؟")),
                              ("تیسری شکل، چوتھی", ("بعضُ طيرٍ جسمٌ", "لا شيءَ طيرٍ حجرٌ", "بعضُ جسمٍ لا حجرٌ ؟")),
                              ("تیسری شکل، پانچویں", ("كللُ طيرٍ جسمٌ", "بعضُ طيرٍ حجرٌ", "بعضُ جسمٍ حجرٌ ؟")),
                              ("تیسری شکل، چھٹی", ("كللُ طيرٍ جسمٌ", "بعضُ طيرٍ لا حجرٌ", "بعضُ جسمٍ لا حجرٌ ؟"))):
            result = judge("\n".join((*MAN, "طيرٌ : نوعٌ", *lines)))
            self.assertFalse(result.errors, lines)
            self.assertEqual(result.verdicts[-1].answer, Answer.YES, lines)
            self.assertTrue(str(result.verdicts[-1].figure).startswith(figure), (figure, str(result.verdicts[-1].figure)))
        self.assertEqual(answer("كللُ بشرٍ حييٌ", "'زيد' لا حييٌ", "'زيد' لا بشرٌ ؟"), Answer.YES)      # ایک فرد، دوسری شکل

    def test_conversion_and_fourth(self):
        for lines in (("بعضُ حجرٍ جسمٌ", "بعضُ جسمٍ حجرٌ ؟"), ("لا شيءَ بشرٍ حجرٌ", "لا شيءَ حجرٍ بشرٌ ؟"),       # عکس
                      ("كللُ حجرٍ جسمٌ", "لا شيءَ جسمٍ حييٌ", "لا شيءَ حييٍ حجرٌ ؟"),                          # چوتھی شکل
                      ("بعضُ حجرٍ جسمٌ", "كللُ جسمٍ حييٌ", "بعضُ حييٍ حجرٌ ؟"),
                      ("لا شيءَ حجرٍ جسمٌ", "بعضُ جسمٍ حييٌ", "بعضُ حييٍ لا حجرٌ ؟")):
            self.assertEqual(answer(*lines), Answer.YES, lines)
        # تیسری اور چوتھی کی پہلی ضرب، حيي کا ہونا نہیں لکھا
        for lines in (("كللُ حييٍ جسمٌ", "كللُ حييٍ حجرٌ", "بعضُ جسمٍ حجرٌ ؟"), ("كللُ حييٍ جسمٌ", "كللُ حجرٍ حييٌ", "بعضُ جسمٍ حجرٌ ؟")):
            self.assertEqual(answer(*lines), Answer.UNKNOWN, lines)

    def test_fourth_figure_names(self):
        for mood, lines in (("پہلی", ("بعضُ حجرٍ شيءٌ", "كللُ طيرٍ جسمٌ", "كللُ حجرٍ طيرٌ", "بعضُ جسمٍ حجرٌ ؟")),
                            ("دوسری", ("كللُ طيرٍ جسمٌ", "بعضُ حجرٍ طيرٌ", "بعضُ جسمٍ حجرٌ ؟")),
                            ("تیسری", ("لا شيءَ طيرٍ جسمٌ", "كللُ حجرٍ طيرٌ", "لا شيءَ جسمٍ حجرٌ ؟")),
                            ("چوتھی", ("بعضُ طيرٍ شيءٌ", "كللُ طيرٍ جسمٌ", "لا شيءَ حجرٍ طيرٌ", "بعضُ جسمٍ لا حجرٌ ؟")),
                            ("پانچویں", ("بعضُ طيرٍ جسمٌ", "لا شيءَ حجرٍ طيرٌ", "بعضُ جسمٍ لا حجرٌ ؟"))):
            result = judge("\n".join((*MAN, "طيرٌ : نوعٌ", *lines)))
            self.assertFalse(result.errors, lines)
            self.assertEqual(result.verdicts[-1].answer, Answer.YES, lines)
            self.assertTrue(str(result.verdicts[-1].figure).startswith(f"چوتھی شکل، {mood} ضرب"), (mood, str(result.verdicts[-1].figure)))


class IfThen(unittest.TestCase):
    IF = "إنْ 'زيد' حجرٌ فَ 'زيد' جسمٌ"

    def test_both_valid_ways(self):
        self.assertEqual(answer(self.IF, "'زيد' حجرٌ", "'زيد' جسمٌ ؟"), Answer.YES)
        self.assertEqual(answer(self.IF, "'زيد' لا جسمٌ", "'زيد' حجرٌ ؟"), Answer.NO)
        self.assertEqual(answer("إنْ 'زيد' حجرٌ فَ 'زيد' لا جسمٌ", "'زيد' جسمٌ", "'زيد' حجرٌ ؟"), Answer.NO)
        self.assertEqual(answer("إنْ 'زيد' لا حجرٌ فَ 'زيد' جسمٌ", "'زيد' لا جسمٌ", "'زيد' حجرٌ ؟"), Answer.YES)

    def test_fallacies_stay_unknown(self):
        self.assertEqual(answer(self.IF, "'زيد' جسمٌ", "'زيد' حجرٌ ؟"), Answer.UNKNOWN)
        self.assertEqual(answer(self.IF, "'زيد' لا حجرٌ", "'زيد' جسمٌ ؟"), Answer.UNKNOWN)

    def test_chain_and_joined_condition(self):
        self.assertEqual(answer(self.IF, "إنْ 'زيد' جسمٌ فَ 'زيد' نطقٌ", "'زيد' لا نطقٌ", "'زيد' حجرٌ ؟"), Answer.NO)
        both = "إنْ 'زيد' حجرٌ وَ 'زيد' نطقٌ فَ 'زيد' جسمٌ"
        self.assertEqual(answer(both, "'زيد' لا جسمٌ", "'زيد' نطقٌ", "'زيد' حجرٌ ؟"), Answer.NO)
        self.assertEqual(answer(both, "'زيد' لا جسمٌ", "'زيد' حجرٌ ؟"), Answer.UNKNOWN)


class EitherInCondition(unittest.TestCase):
    """«یا» کا ایک حصہ سچ ہو تو پوری بات سچ ہے، چاہے وہ حصہ «اگر» سے پہلے معلوم ہو یا بعد میں۔"""

    IF = "إنْ 'زيد' حجرٌ أوْ 'زيد' نطقٌ فَ 'زيد' جسمٌ"
    AND = "إنْ 'زيد' حجرٌ فَ 'زيد' نطقٌ وَ 'زيد' جسمٌ"

    def test_one_side_is_enough(self):
        self.assertEqual(answer(self.IF, "'زيد' حجرٌ", "'زيد' جسمٌ ؟"), Answer.YES)
        self.assertEqual(answer(self.IF, "'زيد' نطقٌ", "'زيد' جسمٌ ؟"), Answer.YES)
        self.assertEqual(answer("'زيد' حجرٌ", self.IF, "'زيد' جسمٌ ؟"), Answer.YES)

    def test_side_known_later(self):
        self.assertEqual(answer(self.IF, "إنْ 'زيد' حييٌ فَ 'زيد' حجرٌ", "'زيد' حييٌ", "'زيد' جسمٌ ؟"), Answer.YES)
        self.assertEqual(answer(self.AND, "لا شيءَ حييٍ جسمٌ", "'زيد' حييٌ", "'زيد' حجرٌ ؟"), Answer.NO)

    def test_one_false_part_of_and(self):
        for part in ("'زيد' لا جسمٌ", "'زيد' لا نطقٌ"):
            self.assertEqual(answer(self.AND, part, "'زيد' حجرٌ ؟"), Answer.NO, part)

    def test_still_unknown(self):
        self.assertEqual(answer(self.IF, "'زيد' جسمٌ", "'زيد' حجرٌ ؟"), Answer.UNKNOWN)
        self.assertEqual(answer(self.AND, "'زيد' لا حجرٌ", "'زيد' جسمٌ ؟"), Answer.UNKNOWN)

    def test_conversion(self):
        self.assertEqual(answer("لا شيءَ بشرٍ حجرٌ", "لا شيءَ حجرٍ بشرٌ ؟"), Answer.YES)


class Absurd(unittest.TestCase):
    """خلف، قاعدہ 3: بات کا الٹ مان کر ایک بات اور اس کا الٹ دونوں نکلیں۔"""

    def test_both_ways_lead_to_a_clash(self):
        result = judge("\n".join((*MAN, "شغلٌ : نوعٌ", "إنْ 'زيد' بشرٌ فَ 'زيد' شغلٌ", "إنْ 'زيد' بشرٌ فَ 'زيد' لا شغلٌ", "'زيد' بشرٌ ؟")))
        self.assertEqual(result.verdicts[-1].answer, Answer.NO)
        self.assertIn(Rule.ABSURD, [step.rule for step in result.verdicts[-1].proof.steps])

    def test_one_way_is_not_enough(self):
        self.assertEqual(answer("إنْ 'زيد' بشرٌ فَ 'زيد' حجرٌ", "'زيد' بشرٌ ؟"), Answer.UNKNOWN)

    def test_wrong_proof_is_refused(self):
        said = judge("\n".join((*MAN, "'زيد' حجرٌ", "إنْ 'زيد' حجرٌ فَ 'زيد' جسمٌ", "'زيد' جسمٌ ؟"))).verdicts[-1].proof.steps
        stone = next(step.fact for step in said if step.rule is Rule.LINE)
        body = said[-1].fact
        def add(lines, *steps):
            checker = Checker(lines)
            for step in steps:
                checker.add(step)
        no_stone = Step(opposite(stone), Rule.SUPPOSE)
        line = Step(stone, Rule.LINE, (), 1)
        add({1: (stone,)}, no_stone, line, Step(stone, Rule.ABSURD, (0, 1, 0)))                 # درست: مانی ہوئی بات خود ٹکرائی
        with self.assertRaises(Refused):                                                        # الٹ نہیں
            add({1: (body,)}, no_stone, Step(body, Rule.LINE, (), 1), Step(stone, Rule.ABSURD, (0, 1, 0)))
        with self.assertRaises(Refused):                                                        # ٹکراؤ مانی ہوئی بات پر کھڑا نہیں
            add({1: (stone,), 2: (opposite(stone),)}, Step(opposite(body), Rule.SUPPOSE), line,
                Step(opposite(stone), Rule.LINE, (), 2), Step(body, Rule.ABSURD, (0, 1, 2)))
        with self.assertRaises(Refused):                                                        # نتیجہ مانی ہوئی بات کا الٹ نہیں
            add({1: (stone,)}, no_stone, line, Step(body, Rule.ABSURD, (0, 1, 0)))


class ManyIndividuals(unittest.TestCase):
    """نیا فرد پرانی مثال میں بیٹھ جائے تو اوپر کی سطریں دوبارہ نہیں جانچی جاتیں۔ ٹکراؤ پھر بھی پکڑا جاتا ہے۔"""

    def test_clash_after_many(self):
        people = [f"'{name}' : فردٌ" for name in ("بكر", "عمر", "سعد", "حسن")]
        facts = [f"'{name}' بشرٌ" for name in ("بكر", "عمر", "سعد", "حسن")]
        result = judge("\n".join((*MAN, *people, "لا شيءَ بشرٍ حجرٌ", *facts, "'حسن' حجرٌ")))
        self.assertEqual([error.line for error in result.errors], [len(MAN) + 10])


class RuleOnItsOwnResult(unittest.TestCase):
    """قاعدے کا نتیجہ خود اسی کی شرط پوری کرے تو حساب کے اندر حساب کا سلسلہ نہیں چلتا، ورنہ پروگرام کبھی ختم نہ ہوتا۔"""

    def test_square(self):
        above = "إنْ س > 2 فَ س × س > 2", "ا > 2"
        self.assertEqual(answer(*above, "ا × ا > 2 ؟"), Answer.YES)
        self.assertEqual(answer(*above, "ا × ا × (ا × ا) > 2 ؟"), Answer.YES)       # سوال میں لکھی ہوئی چیز پر قاعدہ لگتا ہے


class Either(unittest.TestCase):
    def test_one_side(self):
        self.assertEqual(answer("'زيد' بشرٌ", "'زيد' بشرٌ أوْ حجرٌ ؟"), Answer.YES)

    def test_both_cases(self):
        self.assertEqual(answer("'زيد' بشرٌ أوْ حجرٌ", "كللُ بشرٍ جسمٌ", "كللُ حجرٍ جسمٌ", "'زيد' جسمٌ ؟"), Answer.YES)

    def test_other_side_is_false(self):
        self.assertEqual(answer("'زيد' بشرٌ أوْ حجرٌ", "'زيد' لا حجرٌ", "'زيد' بشرٌ ؟"), Answer.YES)


class Clashes(unittest.TestCase):
    def test_claim_against_above(self):
        result = judge("\n".join((*MAN, "لا شيءَ بشرٍ حجرٌ", "'زيد' حجرٌ", "'زيد' بشرٌ")))
        self.assertEqual([error.line for error in result.errors], [9])


class ZeroOneSum(unittest.TestCase):
    """شیء 1، لا شیء 0: ہر ا ب: ا × (1 − ب) = 0، کوئی ا ب نہیں: ا × ب = 0، بعض: 0 نہیں۔ سب سطریں ایک ساتھ دیکھی جاتی ہیں۔"""

    KINDS = ("بشرٌ : نوعٌ", "حجرٌ : نوعٌ", "جسمٌ : نوعٌ", "'زيد' : فردٌ")

    def errors(self, *lines):
        return [error.line - len(self.KINDS) for error in judge("\n".join((*self.KINDS, *lines))).errors]

    def test_impossible_together(self):
        for lines in (("كللُ بشرٍ حجرٌ", "بعضُ بشرٍ لا حجرٌ"), ("لا شيءَ بشرٍ حجرٌ", "بعضُ بشرٍ حجرٌ"),
                      ("كللُ بشرٍ حجرٌ", "لا شيءَ حجرٍ جسمٌ", "بعضُ بشرٍ جسمٌ"), ("إنْ س بشرٌ فَ س حجرٌ", "'زيد' بشرٌ", "'زيد' لا حجرٌ"),
                      ("'زيد' بشرٌ أوْ 'زيد' حجرٌ", "'زيد' لا بشرٌ", "'زيد' لا حجرٌ")):
            self.assertEqual(self.errors(*lines), [len(lines)], lines)

    def test_possible_together(self):
        for lines in (("كللُ بشرٍ حجرٌ", "لا شيءَ بشرٍ حجرٌ", "'زيد' لا بشرٌ"), ("بعضُ بشرٍ حجرٌ", "بعضُ بشرٍ لا حجرٌ"),
                      ("كللُ بشرٍ حجرٌ", "بعضُ حجرٍ لا بشرٌ"), ("إنْ س بشرٌ فَ س حجرٌ", "'زيد' لا بشرٌ", "'زيد' حجرٌ")):
            self.assertEqual(self.errors(*lines), [], lines)


class Opposed(unittest.TestCase):
    """فصلوں کی ضد سے نوعوں کی ضد، اب دوسری شکل سے۔"""
    HORSE = ("صهلٌ : نوعٌ", "فرسٌ : حييٌ × صهلٌ", "لا شيءَ نطقٍ صهلٌ")

    def test_both_sides(self):
        for line in ("لا شيءَ بشرٍ فرسٌ ؟", "لا شيءَ فرسٍ بشرٌ ؟", "لا شيءَ فرسٍ نطقٌ ؟"):
            self.assertEqual(answer(*self.HORSE, line), Answer.YES, line)
        self.assertEqual(answer(*self.HORSE, "'زيد' بشرٌ", "'زيد' فرسٌ ؟"), Answer.NO)

    def test_without_the_differentia(self):
        self.assertEqual(answer("'زيد' لا نطقٌ", "'زيد' بشرٌ ؟"), Answer.NO)


class Measures(unittest.TestCase):
    def test_kind_said_of_a_measure(self):
        result = judge("\n".join(("سنمٌ : طولٌ", *MAN, "2 سنمٌ بشرٌ", "'زيد' بشرٌ", "'زيد' حييٌ ؟")))
        self.assertEqual([error.line for error in result.errors], [8])
        self.assertEqual(result.verdicts[-1].answer, Answer.YES)


class MaybeUntrue(unittest.TestCase):
    def test_error_not_warning(self):
        """1 اور 0 کا حساب پکا بتاتا ہے کہ یہ سطریں ایک ساتھ سچ نہیں ہو سکتیں، اس لیے «شاید» نہیں، ایرر آتا ہے۔"""
        result = judge("\n".join(("جسمٌ : نوعٌ", "حجرٌ : نوعٌ", "'زيد' : فردٌ", "'بكر' : فردٌ",
                "لا شيءَ حجرٍ جسمٌ", "كللُ جسمٍ حجرٌ", "'زيد' لا حجرٌ أوْ 'زيد' جسمٌ", "'بكر' جسمٌ أوْ 'زيد' حجرٌ")))
        self.assertEqual([error.line for error in result.errors], [8])
        self.assertIn("سطر 5، 6 اور 7 کے خلاف", result.errors[0].message)

    KINDS = ("بشر", "فرس", "كلب", "جمل", "سمك")
    FIVE = ("حييٌ : نوعٌ", "'زيد' : فردٌ", *(f"{kind}ٌ : نوعٌ" for kind in KINDS),
            *(f"بعضُ حييٍ {kind}ٌ" for kind in KINDS),
            *(f"لا شيءَ {a}ٍ {b}ٌ" for a, b in itertools.combinations(KINDS, 2)))
    CONTRARY = ("حجرٌ : نوعٌ", "'زيد' لا حجرٌ", "إنْ 'زيد' بشرٌ فَ 'زيد' حجرٌ", "إنْ 'زيد' لا بشرٌ فَ 'زيد' حجرٌ")

    @staticmethod
    def warnings(lines):
        result = judge("\n".join(lines))
        assert not result.errors, [str(error) for error in result.errors]
        return [note for verdict in result.verdicts for note in verdict.notes if "شاید" in note]

    def test_five_kinds_can_all_be_true(self):
        """پانچ الگ قسمیں پانچ چیزیں مانگتی ہیں۔ چھوٹی دنیا میں نہ سمانا تضاد نہیں۔"""
        self.assertEqual(self.warnings(self.FIVE), [])

    def test_contradiction_among_five_kinds_is_still_said(self):
        """رفعِ تالی سے یہ تضاد اب ثابت ہو جاتا ہے، اس لیے تنبیہ نہیں، ایرر آتا ہے۔"""
        result = judge("\n".join((*self.FIVE, *self.CONTRARY)))
        self.assertEqual([error.line for error in result.errors], [len(self.FIVE) + len(self.CONTRARY)])


class Modality(unittest.TestCase):
    def test_all_necessary(self):
        result = judge("\n".join((*MAN, "ضروريٌ كللُ بشرٍ حييٌ", "ضروريٌ 'زيد' بشرٌ", "'زيد' حييٌ ؟")))
        self.assertEqual(result.verdicts[-1].modality, "ضروري")

    def test_possible_is_not_used(self):
        self.assertEqual(answer("ممكنٌ كللُ بشرٍ حجرٌ", "'زيد' بشرٌ", "'زيد' حجرٌ ؟"), Answer.UNKNOWN)


if __name__ == "__main__":
    unittest.main()
