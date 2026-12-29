"""Elaborator کی جانچ: python3 -m unittest discover -s tests -p test_elaborator.py"""

import io
import random
import unittest
from contextlib import redirect_stdout
from itertools import product

from elaborator import (LESS, Both, Either, ForAll, Holds, IfThen, Nand, No, Role, Same, describe, elaborate, say, show,
                        to_gates, variables_in)
from parser import And, Arithmetic, Constant, Equal, Every, If, Is, Negative, Not, Number, Or, Relation, Root, Variable, parse


def good(*lines):
    """ایسی عبارت جس میں کوئی غلطی نہیں۔"""
    result = elaborate("\n".join(lines))
    assert not result.errors, (lines, [str(e) for e in result.errors])
    assert len(result.lines) == len(lines)
    return result.lines


def says(*lines):
    """آخری سطر کی سب باتیں، پہلی شکل میں۔"""
    return [say(fact) for fact in good(*lines)[-1].facts]


def gates(*lines):
    return [say(gate) for gate in good(*lines)[-1].gates]


class Definitions(unittest.TestCase):
    """تعریف دونوں طرف سے چلتی ہے"""

    def test_word(self):
        self.assertEqual(says("بشرٌ : جسمٌ + نطقٌ"), [
            "ہر س: اگر س بشر ہے تو س جسم ہے",
            "ہر س: اگر س بشر ہے تو س نطق ہے",
            "ہر س: اگر س جسم ہے تو اگر س نطق ہے تو س بشر ہے"])

    def test_word_in_gates(self):
        self.assertEqual(gates("بشرٌ : جسمٌ + نطقٌ"), [
            "ہر س: ایسا نہیں کہ س بشر ہو اور س جسم نہ ہو",
            "ہر س: ایسا نہیں کہ س بشر ہو اور س نطق نہ ہو",
            "ہر س: ایسا نہیں کہ س جسم ہو اور س نطق ہو اور س بشر نہ ہو"])

    def test_two_differences(self):
        facts = says("بشرٌ : جسمٌ + حسسٌ + نطقٌ")
        self.assertEqual(len(facts), 4)
        self.assertEqual(facts[-1], "ہر س: اگر س جسم ہے تو اگر س حسس ہے تو اگر س نطق ہے تو س بشر ہے")

    def test_relation(self):
        self.assertEqual(says("س (صغرٌ) ص : ص (كبرٌ) س"), [
            "ہر س، ص: اگر س (صغر) ص ہے تو ص (كبر) س ہے",
            "ہر س، ص: اگر ص (كبر) س ہے تو س (صغر) ص ہے"])

    def test_new_variable_in_meaning(self):
        """مطلب میں نیا ویری ایبل آئے تو اس پر «ہر» مطلب کے اندر لگتا ہے"""
        self.assertEqual(says("س (رأسٌ) ص : إنْ ع بشرٌ فَ س (كبرٌ) ع"), [
            "ہر س، ص: اگر س (رأس) ص ہے تو ہر ع: اگر ع بشر ہے تو س (كبر) ع ہے",
            "ہر س، ص: اگر [ہر ع: اگر ع بشر ہے تو س (كبر) ع ہے] تو س (رأس) ص ہے"])

    def test_grandfather(self):
        """دادا: کوئی ایک ع بیچ میں ہے"""
        self.assertEqual(says("س (جددٌ) ص : ليسَ إنْ س (أبوٌ) ع فَ ع ليسَ (أبوً) ص")[0],
                         "ہر س، ص: اگر س (جدد) ص ہے تو "
                         "ایسا نہیں کہ ہر ع: اگر س (أبو) ع ہے تو ع (أبو) ص نہیں ہے")

    def test_value(self):
        line, = good("ا : 5")
        self.assertEqual(line.role, Role.VALUE)
        self.assertEqual(says("ا : 5"), ["ا = 5"])

    def test_three_sides(self):
        self.assertEqual(says("س (وسطٌ) ص ، ع : ص (كبرٌ) ع")[0],
                         "ہر س، ص، ع: اگر س (وسط) ص، ع ہے تو ص (كبر) ع ہے")


class FourSentences(unittest.TestCase):
    """منطق کے چار جملے: ہر، کوئی نہیں، بعض، بعض نہیں"""

    def test_every(self):
        self.assertEqual(says("كللُ بشرٍ جسمٌ"), ["ہر س: اگر س بشر ہے تو س جسم ہے"])

    def test_none(self):
        self.assertEqual(says("كللُ بشرٍ ليسَ حجرً"), ["ہر س: اگر س بشر ہے تو س حجر نہیں ہے"])
        self.assertEqual(gates("كللُ بشرٍ ليسَ حجرً"), ["ہر س: ایسا نہیں کہ س بشر ہو اور س حجر ہو"])

    def test_some_not(self):
        self.assertEqual(says("ليسَ كللُ بشرٍ كتبً"), ["ایسا نہیں کہ ہر س: اگر س بشر ہے تو س كتب ہے"])

    def test_some(self):
        self.assertEqual(gates("ليسَ كللُ بشرٍ ليسَ كتبً"),
                         ["ایسا نہیں کہ ہر س: ایسا نہیں کہ س بشر ہو اور س كتب ہو"])

    def test_opposites(self):
        """شروع والا ليسَ اسی جملے کی پوری نفی ہے"""
        for plain, denied in (("كللُ بشرٍ كتبٌ", "ليسَ كللُ بشرٍ كتبً"),
                              ("كللُ بشرٍ ليسَ كتبً", "ليسَ كللُ بشرٍ ليسَ كتبً")):
            first, second = good(plain, denied)
            self.assertEqual(second.facts, (No(first.facts[0]),))


class Variables(unittest.TestCase):
    """ویری ایبل پر «ہر» کہاں لگتا ہے"""

    def test_front(self):
        self.assertEqual(says("س جسمٌ"), ["ہر س: س جسم ہے"])
        self.assertEqual(says("س ليسَ حجرً"), ["ہر س: س حجر نہیں ہے"])

    def test_leading_not(self):
        self.assertEqual(says("ليسَ س حجرً"), ["ایسا نہیں کہ ہر س: س حجر ہو"])

    def test_order_of_writing(self):
        self.assertEqual(says("ص (كبرٌ) س"), ["ہر ص، س: ص (كبر) س ہے"])

    def test_rule(self):
        self.assertEqual(says("إنْ س (كبرٌ) ص فَ إنْ ص (كبرٌ) ع فَ س (كبرٌ) ع"),
                         ["ہر س، ص، ع: اگر س (كبر) ص ہے تو اگر ص (كبر) ع ہے تو س (كبر) ع ہے"])

    def test_shared_variable_stays_in_front(self):
        """ویری ایبل ليسَ سے باہر بھی آیا ہو تو اس کا «ہر» باہر ہی رہتا ہے"""
        self.assertEqual(says("إنْ س بشرٌ فَ ليسَ س حجرً"), ["ہر س: اگر س بشر ہے تو س حجر نہیں ہے"])

    def test_not_inside_condition(self):
        self.assertEqual(says("إنْ س بشرٌ فَ ليسَ ص حجرً"),
                         ["ہر س: اگر س بشر ہے تو ایسا نہیں کہ ہر ص: ص حجر ہو"])

    def test_equality(self):
        self.assertEqual(says("س + 0 = س"), ["ہر س: س + 0 = س"])
        self.assertEqual(says("ليسَ س = 3"), ["ایسا نہیں کہ ہر س: س = 3 ہو"])

    def test_constant_and_individual_have_no_every(self):
        self.assertEqual(says("'سقراط' بشرٌ"), ["'سقراط' بشر ہے"])
        self.assertEqual(says("ا (كبرٌ) ب"), ["ا (كبر) ب ہے"])


class OneThing(unittest.TestCase):
    """فرضٌ اور إذنْ میں ویری ایبل ایک ہی چیز ہے"""

    def test_no_every(self):
        assume, therefore = good("فرضٌ س + 3 = 7", "إذنْ س = 4")
        self.assertEqual((assume.role, therefore.role), (Role.ASSUME, Role.THEREFORE))
        self.assertEqual(say(assume.facts[0]), "س + 3 = 7")
        self.assertIsInstance(assume.facts[0], Same)
        self.assertEqual([v.letter for v in assume.fixed], ["س"])
        self.assertEqual(assume.fixed, therefore.fixed)

    def test_leading_not(self):
        """یہاں «ہر» ہے ہی نہیں، اس لیے ليسَ اسی ایک چیز کی نفی کرتا ہے"""
        self.assertEqual(says("فرضٌ ليسَ س حجرً"), ["س حجر نہیں ہے"])

    def test_every_word_still_works(self):
        self.assertEqual(says("فرضٌ كللُ بشرٍ (حببٌ) س"), ["ہر ص: اگر ص بشر ہے تو ص (حبب) س ہے"])

    def test_shown(self):
        line, = good("فرضٌ س (كبرٌ) ص")
        self.assertIn("س، ص: پورے ثبوت میں وہی ایک چیز", describe(line))
        self.assertEqual(good("س (كبرٌ) ص")[0].fixed, ())


class EveryWord(unittest.TestCase):
    """كللُ لکھنے کی ترتیب سے لگتا ہے"""

    def test_inside_condition(self):
        self.assertEqual(says("إنْ كللُ بشرٍ جسمٌ فَ 'زيد' جسمٌ"),
                         ["اگر [ہر س: اگر س بشر ہے تو س جسم ہے] تو 'زيد' جسم ہے"])

    def test_two(self):
        self.assertEqual(says("كللُ بشرٍ (حببٌ) كللُ حجرٍ"),
                         ["ہر س: اگر س بشر ہے تو ہر ص: اگر ص حجر ہے تو س (حبب) ص ہے"])

    def test_not_between(self):
        """ليسَ دوسرے كللُ سے پہلے لکھا ہے، اس لیے صرف اسی کی نفی ہوتی ہے"""
        self.assertEqual(says("كللُ بشرٍ ليسَ (حببً) كللُ حجرٍ"),
                         ["ہر س: اگر س بشر ہے تو ایسا نہیں کہ ہر ص: اگر ص حجر ہے تو س (حبب) ص ہے"])

    def test_letter_is_new(self):
        """كللُ کو وہ حرف نہیں ملتا جو سطر میں لکھا ہے"""
        self.assertEqual(says("كللُ بشرٍ (حببٌ) س"), ["ہر س، ص: اگر ص بشر ہے تو ص (حبب) س ہے"])
        fact, = says("س (وسطٌ) ص ، ع ، ش ، ض ، غ ، كللُ بشرٍ ، كللُ حجرٍ")
        self.assertIn("س2: اگر س2 بشر ہے تو ہر س3: اگر س3 حجر ہے", fact)

    def test_letter_is_new_in_definition(self):
        """نسبت کی تعریف میں فریقوں والے حرف بھی كللُ کو نہیں ملتے"""
        self.assertEqual(says("س (رأسٌ) ص : كللُ بشرٍ (حببٌ) ص")[0],
                         "ہر س، ص: اگر س (رأس) ص ہے تو ہر ع: اگر ع بشر ہے تو ع (حبب) ص ہے")

    def test_letters_differ_in_one_line(self):
        fact, = says("إنْ كللُ بشرٍ جسمٌ فَ كللُ حجرٍ جسمٌ")
        self.assertEqual(fact, "اگر [ہر س: اگر س بشر ہے تو س جسم ہے] تو ہر ص: اگر ص حجر ہے تو ص جسم ہے")


class AndOr(unittest.TestCase):
    """وَ اور أوْ والی سطریں"""

    def test_and(self):
        self.assertEqual(says("'زيد' بشرٌ وَ كتبٌ"), ["'زيد' بشر ہے اور 'زيد' كتب ہے"])
        self.assertEqual(says("'زيد' بشرٌ وَ 'عمر' ليسَ حجرً وَ ا = 5"),
                         ["'زيد' بشر ہے اور 'عمر' حجر نہیں ہے اور ا = 5"])

    def test_or(self):
        self.assertEqual(says("'زيد' بشرٌ أوْ حجرٌ"), ["'زيد' بشر ہے یا 'زيد' حجر ہے"])
        self.assertEqual(says("ليسَ 'زيد' بشرً أوْ 'عمر' بشرٌ"), ["'زيد' بشر نہیں ہے یا 'عمر' بشر ہے"])

    def test_in_gates(self):
        """وَ: «دونوں سچ نہ ہوں» کی نفی۔ أوْ: ایسا نہیں کہ دونوں جھوٹ ہوں"""
        man, stone, both, either = (line.gates[0] for line in good(
            "'زيد' بشرٌ", "'زيد' حجرٌ", "'زيد' بشرٌ وَ حجرٌ", "'زيد' بشرٌ أوْ حجرٌ"))
        self.assertEqual(both, Nand(Nand(man, stone)))
        self.assertEqual(either, Nand(Nand(man), Nand(stone)))
        self.assertEqual(gates("'زيد' بشرٌ أوْ حجرٌ"), ["ایسا نہیں کہ 'زيد' بشر نہ ہو اور 'زيد' حجر نہ ہو"])

    def test_or_is_only_remembered(self):
        """گیٹ أوْ سے بنا یا إنْ سے، برابری میں فرق نہیں"""
        one, two = good("'زيد' بشرٌ أوْ حجرٌ", "إنْ ليسَ 'زيد' بشرً فَ 'زيد' حجرٌ")
        self.assertEqual((one.gates, hash(one.gates[0])), (two.gates, hash(two.gates[0])))
        self.assertEqual((one.gates[0].either, two.gates[0].either), (True, False))

    def test_every(self):
        """أوْ کے ساتھ ایک ہی «ہر»، وَ کے ساتھ ہر حصے کا اپنا"""
        self.assertEqual(says("كللُ عددٍ زوجٌ أوْ فردٌ"), ["ہر س: اگر س عدد ہے تو س زوج ہے یا س فرد ہے"])
        self.assertEqual(says("كللُ عددٍ زوجٌ أوْ كللُ عددٍ فردٌ"),
                         ["[ہر س: اگر س عدد ہے تو س زوج ہے] یا [ہر ص: اگر ص عدد ہے تو ص فرد ہے]"])
        self.assertEqual(says("كللُ بشرٍ حييٌ وَ ليسَ حجرً"),
                         ["[ہر س: اگر س بشر ہے تو س حيي ہے] اور [ہر ص: اگر ص بشر ہے تو ص حجر نہیں ہے]"])

    def test_letter_is_one_thing_in_or(self):
        self.assertEqual(says("س بشرٌ أوْ س حجرٌ"), ["ہر س: س بشر ہے یا س حجر ہے"])
        self.assertEqual(says("ليسَ س ليسَ بشرً أوْ ليسَ ص ليسَ حجرً"),
                         ["[ایسا نہیں کہ ہر س: س بشر نہ ہو] یا [ایسا نہیں کہ ہر ص: ص حجر نہ ہو]"])

    def test_and_line_is_two_lines(self):
        """وَ والی سطر ٹھیک وہی کہتی ہے جو اس کے حصے الگ سطروں میں کہتے، حرف ایک ہو تو بھی"""
        for one, two in (("س بشرٌ", "س جسمٌ"), ("ليسَ س ليسَ بشرً", "ليسَ س ليسَ حجرً"), ("كللُ بشرٍ جسمٌ", "'زيد' بشرٌ")):
            joined, first, second = good(f"{one} وَ {two}", one, two)
            self.assertEqual(joined.facts[0], Both(first.facts + second.facts))

    def test_inside_condition(self):
        self.assertEqual(says("إنْ س بشرٌ وَ س كتبٌ فَ س قرءٌ أوْ س شعرٌ"),
                         ["ہر س: اگر [س بشر ہے اور س كتب ہے] تو س قرء ہے یا س شعر ہے"])

    def test_one_thing(self):
        """فرضٌ اور إذنْ میں «ہر» نہیں لگتا"""
        self.assertEqual(says("فرضٌ س زوجٌ أوْ فردٌ"), ["س زوج ہے یا س فرد ہے"])
        self.assertEqual(good("إذنْ س بشرٌ وَ ص بشرٌ")[0].fixed, (Variable("س", None), Variable("ص", None)))


class Lines(unittest.TestCase):
    def test_roles(self):
        lines = good("بشرٌ : جسمٌ + نطقٌ", "ا : 5", "كللُ بشرٍ جسمٌ", "فرضٌ س بشرٌ", "إذنْ س جسمٌ", "س جسمٌ ؟", "ا + 3 ؟")
        self.assertEqual([line.role for line in lines], list(Role))
        self.assertEqual([line.line for line in lines], [1, 2, 3, 4, 5, 6, 7])

    def test_question_means_the_same_as_claim(self):
        claim, question = good("ليسَ س حجرً", "ليسَ س حجرً ؟")
        self.assertEqual(claim.facts, question.facts)

    def test_value_question(self):
        """قیمت کے سوال میں کوئی حکم نہیں، صرف وہ حساب ہے جس کی قیمت چاہیے"""
        claim, asked = good("(ا + 2) × 3 = 21", "(ا + 2) × 3 ؟")
        self.assertEqual((asked.role, asked.facts, asked.gates, asked.fixed), (Role.ASK, (), (), ()))
        self.assertEqual(asked.asked, claim.facts[0].left)
        self.assertIsNone(claim.asked)
        self.assertEqual(describe(asked), "سطر 2، قیمت کا سوال\n  مطلب: (ا + 2) × 3 کی قیمت کیا ہے")

    def test_same_word_is_same_name(self):
        """تعریف والا بشر اور حکم والا بشر ایک ہی نام ہیں، اس لیے ایک جیسی باتیں برابر نکلتی ہیں"""
        definition, claim = good("بشرٌ : جسمٌ + نطقٌ", "كللُ بشرٍ جسمٌ")
        self.assertEqual(definition.facts[0], claim.facts[0])
        self.assertEqual(definition.gates[0], claim.gates[0])

    def test_errors_of_earlier_stages(self):
        result = elaborate("بشرٌ جسمٌ\n@\nنطقٌ : نطقٌ + فكرٌ\n'سقراط' بشرٌ")
        self.assertEqual([e.line for e in result.errors], [1, 2, 3])
        self.assertEqual([line.line for line in result.lines], [4])

    def test_empty(self):
        self.assertEqual((elaborate("").lines, elaborate("").errors), ([], []))

    def test_show(self):
        out = io.StringIO()
        with redirect_stdout(out):
            show("كللُ بشرٍ جسمٌ\n'سقراط' بشرٌ\nبشرٌ جسمٌ")
        rows = out.getvalue().splitlines()
        self.assertEqual(rows[:5], [
            "سطر 1، حکم", "  مطلب: ہر س: اگر س بشر ہے تو س جسم ہے",
            "  گیٹ: ہر س: ایسا نہیں کہ س بشر ہو اور س جسم نہ ہو",
            "سطر 2، حکم", "  مطلب: 'سقراط' بشر ہے"])
        self.assertEqual(len(rows), 6)
        self.assertTrue(rows[5].startswith("غلطی: سطر 3"))


class Gates(unittest.TestCase):
    """آخر میں صرف NAND، «ہر» اور چھوٹی باتیں بچتی ہیں"""

    def test_not_is_one_gate(self):
        atom = Same(1, 2)
        self.assertEqual(to_gates(No(atom)), Nand(atom))
        self.assertEqual(to_gates(No(No(atom))), atom)

    def test_if_then(self):
        a, b = Same(1, 2), Same(3, 4)
        self.assertEqual(to_gates(IfThen(a, b)), Nand(a, Nand(b)))
        self.assertEqual(to_gates(IfThen(a, No(b))), Nand(a, b))

    def test_both_true(self):
        self.assertEqual(gates("فرضٌ ليسَ إنْ س بشرٌ فَ س حجرٌ"), ["س بشر ہے اور س حجر نہیں ہے"])

    def test_both_true_in_condition(self):
        self.assertEqual(gates("إنْ ليسَ إنْ س بشرٌ فَ س حجرٌ فَ س كتبٌ"),
                         ["ہر س: ایسا نہیں کہ س بشر ہو اور س حجر نہ ہو اور س كتب نہ ہو"])

    def test_nested_condition(self):
        self.assertEqual(gates("إنْ إنْ س بشرٌ فَ س حجرٌ فَ س كتبٌ"),
                         ["ہر س: ایسا نہیں کہ [ایسا نہیں کہ س بشر ہو اور س حجر نہ ہو] اور س كتب نہ ہو"])


class Arithmetic_(unittest.TestCase):
    """حساب ویسا ہی رہتا ہے اور بریکٹ وہیں آتے ہیں جہاں ضروری ہوں"""

    def test_brackets(self):
        for text in ("س + 3 = 7", "(ا + ب) × 2 = −ج", "ا − (ب − ج) = 1", "ا − ب − ج = 1",
                     "ا ÷ (ب × ج) = −(ا + 2)", "ا + ب × ج = ا × −3",
                     "−5² = (−5)²", "(√4)² = √(4²)", "√√16 = √(9 + 16) × 2", "(س + 1)² = (2²)³", "−(ا × ب)³ = س¹²",
                     "√(−4) = √س"):
            self.assertEqual(says("فرضٌ " + text), [text])

    def test_pi_and_lists(self):
        for text in ("2 × π = 6", "π² ÷ √π = −π", "س = (3، −4)", "'ب' = 'ا' + (2، 1 + ا)", "((0، 0)، (1، 2)) = ('ا'، س، 5)",
                     "2 × (3، 4) = −(1، 2)"):
            self.assertEqual(says("فرضٌ " + text), [text])
        self.assertEqual(says("'ا' (خططٌ) (1، 2)، 3"), ["'ا' (خطط) (1، 2)، 3 ہے"])

    def test_letters_in_lists(self):
        """فہرست کے اندر کا نامعلوم بھی «ہر» میں آتا ہے"""
        self.assertEqual(says("'ا' (خططٌ) (س، ص)"), ["ہر س، ص: 'ا' (خطط) (س، ص) ہے"])

    def test_fraction_has_brackets(self):
        """10/3 خود ایک تقسیم ہے، اس لیے بڑے حساب کے اندر بریکٹ میں آتا ہے"""
        third, two = Number("10/3", None), Number("2", None)
        self.assertEqual(say(Same(Arithmetic("÷", two, third), third)), "2 ÷ (10/3) = 10/3")
        self.assertEqual(say(Same(Arithmetic("^", third, two), Root(third))), "(10/3)² = √(10/3)")

    def test_minus_number_has_brackets(self):
        """منفی عدد حساب کے بعد ایک ہی عدد بن جاتا ہے، پھر بھی اس کی قوت، جذر اور منفی میں بریکٹ لازم ہے"""
        minus, two = Number("−3", None), Number("2", None)
        self.assertEqual(say(Same(Arithmetic("^", minus, two), Root(minus))), "(−3)² = √(−3)")
        self.assertEqual(say(Same(Negative(minus), Arithmetic("×", two, minus))), "−(−3) = 2 × −3")

    def test_random(self):
        """لکھا ہوا حساب دوبارہ پڑھیں تو وہی ڈھانچہ ملتا ہے"""
        rng = random.Random(4)

        def value(depth):
            kind = rng.random()
            if depth == 0 or kind < 0.25:
                return rng.choice(("ا", "ب", "س", "ص", "7", "12"))
            if kind < 0.4:
                return f"−({value(depth - 1)})"
            if kind < 0.5:
                return f"√({value(depth - 1)})"
            if kind < 0.6:
                return f"({value(depth - 1)}){rng.choice(('²', '³', '¹²', '^2'))}"
            return f"({value(depth - 1)}) {rng.choice('+−×÷')} ({value(depth - 1)})"

        for _ in range(3000):
            source = f"فرضٌ {value(4)} = {value(3)}"
            line, = good(source)
            again, errors = parse("فرضٌ " + say(line.facts[0]))
            self.assertEqual(errors, [])
            self.assertEqual(parse(source)[0], again, source)


class Comparing(unittest.TestCase):
    """چھوٹا اور بڑا ایک ہی نسبت ہیں"""

    def test_one_relation(self):
        less, = good("3 < 5")[0].facts
        more, = good("5 > 3")[0].facts
        self.assertIs(less.name, LESS)
        self.assertEqual(less, more)                            # بات ایک ہے، صرف لکھائی الگ یاد رہتی ہے
        self.assertEqual((say(less), say(more)), ("3 < 5", "5 > 3"))
        self.assertNotEqual(less, good("3 > 5")[0].facts[0])

    def test_said(self):
        self.assertEqual(says("ليسَ 5 < 3"), ["5 < 3 نہیں ہے"])
        self.assertEqual(says("إنْ س > 3 فَ س > 2"), ["ہر س: اگر س > 3 تو س > 2"])
        self.assertEqual(gates("إنْ س > 3 فَ س > 2"), ["ہر س: ایسا نہیں کہ س > 3 ہو اور س > 2 نہ ہو"])
        self.assertEqual(says("فرضٌ 1 < س وَ س < 5"), ["1 < س اور س < 5"])
        self.assertEqual(says("س (صغرٌ) ص : س < ص")[0], "ہر س، ص: اگر س (صغر) ص ہے تو س < ص")

    def test_not_in_names(self):
        """یہ زبان کی اپنی نسبت ہے، لکھنے والے کا دیا ہوا نام نہیں"""
        self.assertEqual(elaborate("ا < 5").names[0].text, "ا")
        self.assertEqual(len(elaborate("ا < 5").names), 1)

    def test_every(self):
        self.assertEqual(says("س < س + 1"), ["ہر س: س < س + 1"])
        self.assertEqual(says("ليسَ √س > ص²"), ["ایسا نہیں کہ ہر س، ص: √س > ص² ہو"])


# ---------------------------------------------------------------- مطلب کی الگ جانچ
#
# نیچے مطلب چھوٹی چھوٹی دنیاؤں میں آزمایا جاتا ہے۔ ہر دنیا میں دو یا تین چیزیں ہیں اور طے ہے کہ کون سی چیز
# کس نوع کی ہے اور کس کی کس سے نسبت ہے۔ جملہ ایک بار سیدھا Parser کے ڈھانچے سے جانچا جاتا ہے (true_as_written)،
# اور ایک بار Elaborator کے جواب سے (true)۔ دونوں کا جواب ہر دنیا میں ایک ہونا چاہیے۔


def true(node, world, given):
    """Elaborator کی دونوں شکلیں۔"""
    match node:
        case ForAll(variable, body):
            return all(true(body, world, {**given, variable.letter: thing}) for thing in world["things"])
        case No(body):
            return not true(body, world, given)
        case IfThen(condition, result):
            return not true(condition, world, given) or true(result, world, given)
        case Both(parts):
            return all(true(part, world, given) for part in parts)
        case Either(parts):
            return any(true(part, world, given) for part in parts)
        case Nand(left, right):
            return not (true(left, world, given) and (right is None or true(right, world, given)))
        case Holds(name, sides):
            return tuple(value(side, world, given) for side in sides) in world[name.text]
        case Same(left, right):
            return value(left, world, given) == value(right, world, given)


def value(node, world, given):
    return given[node.letter] if isinstance(node, Variable) else world["names"][
        node.letter if isinstance(node, Constant) else node.name]


def scopes(statement):
    """ہر ویری ایبل کا «ہر» کہاں ہے: ليسَ سے شروع ہونے والا سب سے چھوٹا جملہ جس میں وہ سب جگہ آ گیا۔
    راستوں سے نکالا جاتا ہے: () پورا جملہ ہے، ورنہ اس ليسَ تک کا راستہ۔"""
    paths = {}

    def walk(node, path, nots):
        match node:
            case Not(inner):
                walk(inner, path + ("n",), nots + [path + ("n",)])
            case If(left, right):
                walk(left, path + ("l",), nots)
                walk(right, path + ("r",), nots)
            case And(parts) | Or(parts):
                for at, part in enumerate(parts):
                    walk(part, path + (at,), nots)
            case _:
                for variable in variables_in(node):
                    paths.setdefault(variable.letter, []).append(set(nots))

    walk(statement, (), [])
    return {letter: max(set.intersection(*found), key=len, default=()) for letter, found in paths.items()}


def true_as_written(statement, world, fixed=None):
    """سیدھا ڈھانچے سے۔ fixed دیا ہو تو ویری ایبل وہی ایک چیز ہیں۔"""
    if isinstance(statement, And):              # وَ والی پوری سطر اپنے حصوں کی الگ الگ سطریں ہے
        return all(true_as_written(part, world, fixed) for part in statement.parts)
    place = {} if fixed is not None else scopes(statement)
    word = lambda w: world["".join(w.letters)]

    def bound(node, path, given):
        letters = [letter for letter, at in place.items() if at == path]
        return all(check(node, path, {**given, **dict(zip(letters, things))})
                   for things in product(world["things"], repeat=len(letters)))

    def group(side, given):
        """فریق کی چیزیں: كللُ بشرٍ ہو تو سب بشر، ورنہ ایک۔"""
        if isinstance(side, Every):
            return [thing for thing in world["things"] if (thing,) in word(side.kind)]
        return [value(side, world, given)]

    def check(node, path, given):
        match node:
            case Not(inner):
                return not bound(inner, path + ("n",), given)
            case If(left, right):
                return check(right, path + ("r",), given) if check(left, path + ("l",), given) else True
            case Or(parts, Every() as every):
                return all(any(((thing,) in word(part.kind)) != part.denied for part in parts) for thing in group(every, given))
            case And(parts) | Or(parts):
                found = [check(part, path + (at,), given) for at, part in enumerate(parts)]
                return all(found) if isinstance(node, And) else any(found)
            case Is(subject, kind, denied):
                return all(((thing,) in word(kind)) != denied for thing in group(subject, given))
            case Relation(name, (first, *others), denied):
                return all(all((thing, *rest) in word(name) for rest in product(*(group(o, given) for o in others)))
                           != denied for thing in group(first, given))
            case Equal(left, right):
                return value(left, world, given) == value(right, world, given)

    return bound(statement, (), fixed or {})


KINDS, RELATIONS = ("بشر", "حجر", "جسم"), ("حبب", "كبر")


def random_world(rng):
    things = range(rng.choice((1, 2, 2, 3)))
    world = {"things": things, "names": {n: rng.choice(things) for n in ("زيد", "عمر", "ا", "ب")}}
    density = rng.random()
    for kind in KINDS:
        world[kind] = {(a,) for a in things if rng.random() < density}
    for relation in RELATIONS:
        world[relation] = {(a, b) for a in things for b in things if rng.random() < density}
    world["وسط"] = {t for t in product(things, repeat=3) if rng.random() < density}
    return world


def random_statement(rng, depth=3, letters="سصع", joined=False):
    """joined ہو تو حکموں کی جگہ وَ اور أوْ سے جڑے ہوئے حکم بھی آتے ہیں، پورے اور مختصر"""
    def side(equal=False):
        if not equal and rng.random() < 0.3:
            return f"كللُ {rng.choice(KINDS)}ٍ"
        return rng.choice((*letters, *letters, "'زيد'", "'عمر'", "ا", "ب"))

    def simple(mark):
        kind = rng.random()
        if kind < 0.15:
            return f"{side(True)} = {side(True)}"
        middle, end = ("ليسَ ", "ً") if rng.random() < 0.3 else ("", mark)
        if kind < 0.5:
            return f"{side()} {middle}{rng.choice(KINDS)}{end}"
        if kind < 0.6:
            return f"{side()} {middle}(وسط{end}) {side()} ، {side()}"
        return f"{side()} {middle}({rng.choice(RELATIONS)}{end}) {side()}"

    def several():
        sign, count = rng.choice((" وَ ", " أوْ ")), rng.choice((2, 2, 3))
        if rng.random() < 0.4:
            return f"{side()} " + sign.join(rng.choice((f"{kind}ٌ", f"ليسَ {kind}ً")) for kind in rng.choices(KINDS, k=count))
        return sign.join(f"ليسَ {simple('ً')}" if rng.random() < 0.2 else simple("ٌ") for _ in range(count))

    def statement(depth):
        if joined and rng.random() < 0.4:
            return several()
        kind = rng.random()
        if depth and kind < 0.45:
            return f"إنْ {statement(depth - 1)} فَ {statement(depth - 1)}"
        if kind < 0.65:
            if depth and rng.random() < 0.5:
                return f"ليسَ إنْ {statement(depth - 1)} فَ {statement(depth - 1)}"
            return f"ليسَ {simple('ً')}"
        return simple("ٌ")

    return statement(depth)


class SmallWorlds(unittest.TestCase):
    def test_claims(self, seed=1, joined=False):
        rng = random.Random(seed)
        answers = {True: 0, False: 0}
        for _ in range(4000):
            source = random_statement(rng, rng.randrange(4), joined=joined)
            line, = good(source)
            (parsed,), _ = parse(source)
            for _ in range(6):
                world = random_world(rng)
                expected = true_as_written(parsed.statement, world)
                self.assertEqual(true(line.facts[0], world, {}), expected, source)
                self.assertEqual(true(line.gates[0], world, {}), expected, source)
                answers[expected] += 1
        self.assertGreater(min(answers.values()), 2000)     # دونوں جواب کافی بار آئے

    def test_and_or(self):
        """وَ اور أوْ والے جملے بھی انہی دنیاؤں میں"""
        self.test_claims(11, joined=True)
        self.test_assumptions(12, joined=True)

    def test_assumptions(self, seed=2, joined=False):
        rng = random.Random(seed)
        for _ in range(2000):
            source = "فرضٌ " + random_statement(rng, rng.randrange(3), joined=joined)
            line, = good(source)
            (parsed,), _ = parse(source)
            for _ in range(4):
                world = random_world(rng)
                fixed = {letter: rng.choice(world["things"]) for letter in "سصع"}
                expected = true_as_written(parsed.statement, world, fixed)
                self.assertEqual(true(line.facts[0], world, fixed), expected, source)
                self.assertEqual(true(line.gates[0], world, fixed), expected, source)

    def test_word_definition(self):
        """تعریف کی سب باتیں مل کر ٹھیک وہی کہتی ہیں: بشر = وہ جو جسم بھی ہے اور حجر بھی"""
        line, = good("بشرٌ : جسمٌ + حجرٌ")
        rng = random.Random(3)
        for _ in range(2000):
            world = random_world(rng)
            if rng.random() < 0.5:
                world["بشر"] = world["جسم"] & world["حجر"]
            expected = world["بشر"] == world["جسم"] & world["حجر"]
            for shape in (line.facts, line.gates):
                self.assertEqual(all(true(fact, world, {}) for fact in shape), expected)

    def test_relation_definition(self):
        """نسبت کی تعریف: نسبت ٹھیک وہیں ہے جہاں مطلب سچ ہے۔ مطلب میں ع نیا ویری ایبل ہے"""
        rng = random.Random(5)
        for _ in range(1500):
            meaning = random_statement(rng, rng.randrange(3))
            line, = good(f"س (رأسٌ) ص : {meaning}")
            (parsed,), _ = parse(meaning)
            world = random_world(rng)
            pairs = list(product(world["things"], repeat=2))
            exact = {(a, b) for a, b in pairs
                     if self.meaning_holds(parsed.statement, world, {"س": a, "ص": b})}
            for guess in (exact, exact ^ {rng.choice(pairs)}):
                world["رأس"] = guess
                for shape in (line.facts, line.gates):
                    self.assertEqual(all(true(fact, world, {}) for fact in shape), guess == exact, meaning)

    @staticmethod
    def meaning_holds(statement, world, sides):
        """س اور ص باہر سے طے ہیں، ع پر «ہر» لگنا ہے۔ س اور ص کی جگہ کانسٹنٹ رکھ کر دیکھا جاتا ہے۔"""
        def swap(node):
            match node:
                case Variable(letter) if letter in sides:
                    return Constant(letter, node.place)
                case Not(inner):
                    return Not(swap(inner))
                case If(left, right):
                    return If(swap(left), swap(right))
                case Equal(left, right):
                    return Equal(swap(left), swap(right))
                case Is(subject, kind, denied):
                    return Is(swap(subject), kind, denied)
                case Relation(name, others, denied):
                    return Relation(name, tuple(map(swap, others)), denied)
            return node

        return true_as_written(swap(statement), {**world, "names": {**world["names"], **sides}})


class FourFigures(unittest.TestCase):
    """چار شکلوں کی 64 ضربیں۔ نتیجہ نکالنا Kernel کا کام ہے، یہاں صرف یہ دیکھا جاتا ہے کہ چاروں جملوں کا مطلب
    ٹھیک ہے: مطلب ٹھیک ہو تو سب دنیاؤں میں گننے سے وہی 19 ضربیں نکلنی چاہئیں جو شرح تہذیب میں ہیں۔"""

    FORMS = ("كللُ {}ٍ {}ٌ", "كللُ {}ٍ ليسَ {}ً", "ليسَ كللُ {}ٍ ليسَ {}ً", "ليسَ كللُ {}ٍ {}ً")

    def productive(self, existence):
        """ہر شکل کی منتج ضربیں۔ تین نوعوں کی ہر ممکن دنیا: آٹھ خانوں میں سے کون سے بھرے ہیں۔"""
        small, middle, large = "بشر", "جسم", "حجر"
        cells = list(product((0, 1), repeat=3))
        worlds = []
        for filled in product((0, 1), repeat=8):
            things = [cell for cell, there in zip(cells, filled) if there]
            world = {"things": things}
            for at, kind in enumerate((small, middle, large)):
                world[kind] = {(cell,) for cell in things if cell[at]}
            if not existence or all(world[kind] for kind in (small, middle, large)):
                worlds.append(world)

        def truths(first, second):
            """چاروں جملے کس کس دنیا میں سچ ہیں۔"""
            lines = good(*(form.format(first, second) for form in self.FORMS))
            return [{i for i, world in enumerate(worlds) if true(line.gates[0], world, {})} for line in lines]

        figures = (((small, middle), (middle, large)), ((small, middle), (large, middle)),
                   ((middle, small), (middle, large)), ((middle, small), (large, middle)))
        conclusions = truths(small, large)
        return [sum(any(a & b <= c for c in conclusions) for a, b in product(truths(*minor), truths(*major)))
                for minor, major in figures]

    def test_nineteen(self):
        self.assertEqual(self.productive(existence=True), [4, 4, 6, 5])

    def test_without_existence(self):
        """وجودِ موضوع نہ مانیں تو چار ضربیں کم ہو جاتی ہیں، اسی لیے یہ شرط لائبریری میں لکھی جائے گی"""
        self.assertEqual(self.productive(existence=False), [4, 4, 4, 3])


class Big(unittest.TestCase):
    def test_long_condition(self):
        """900 شرطیں، ایک کے بعد ایک"""
        source = " ".join(["إنْ س بشرٌ فَ"] * 900) + " س جسمٌ"
        line, = good(source)
        self.assertEqual(say(line.facts[0]).count("اگر"), 900)
        self.assertEqual(say(line.gates[0]).count("س بشر ہو"), 900)

    def test_long_sum(self):
        source = "فرضٌ " + " + ".join(["س"] * 5000) + " = 7"
        line, = good(source)
        self.assertEqual(say(line.facts[0]), source.removeprefix("فرضٌ "))

    def test_too_deep(self):
        """حد سے گہری سطر پر غلطی آتی ہے، پروگرام نہیں رکتا"""
        for depth in (100, 300, 400, 500, 600, 700, 800, 900, 3000):
            source = "إنْ " * depth + "س بشرٌ" + " فَ س جسمٌ" * depth
            result = elaborate(source + "\n'زيد' بشرٌ\nبشرٌ جسمٌ")
            self.assertEqual(len(result.lines) + len(result.errors), 3)
            self.assertEqual(result.lines[-1].line, 2)
            for line in result.lines:
                describe(line)
            *deep, last = result.errors
            self.assertEqual(last.line, 3)              # غلطیاں سطر کی ترتیب سے
            for error in deep:
                self.assertIn("ایک دوسرے کے اندر", error.message)

    def test_many_lines(self):
        rng = random.Random(6)
        sources = [random_statement(rng, 2) for _ in range(3000)]
        self.assertEqual([line.line for line in good(*sources)], list(range(1, 3001)))


if __name__ == "__main__":
    unittest.main()
