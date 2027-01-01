"""1.1 کی نئی باتوں کی Elaborator جانچ: python3 -m unittest discover -s tests -p test_elaborator_11.py

ابھی چلائی نہیں گئی۔ سب حصے بننے کے بعد اکٹھی جانچ میں چلے گی۔
"""

import unittest

from elaborator import Role, Same, elaborate, say


def good(*lines):
    result = elaborate("\n".join(lines))
    assert not result.errors, (lines, [str(e) for e in result.errors])
    assert len(result.lines) == len(lines)
    return result.lines


def gates(*lines):
    return [say(gate) for gate in good(*lines)[-1].gates]


MAN = ("حييٌ : نوعٌ", "نطقٌ : نوعٌ", "بشرٌ : حييٌ × نطقٌ", "حجرٌ : نوعٌ")


class Quantified(unittest.TestCase):
    def same(self, expected, *written):
        for line in written:
            self.assertEqual(gates(*MAN, line), [expected], line)

    def test_every(self):
        self.same("ہر س: ایسا نہیں کہ س بشر ہو اور س حيي نہ ہو",
                  "كللُ بشرٍ حييٌ", "بشرٌ × (1 − حييٌ) = 0", "بشرٌ × حييٌ = بشرٌ", "حييٌ × بشرٌ = بشرٌ")

    def test_none(self):
        self.same("ہر س: ایسا نہیں کہ س بشر ہو اور س حجر ہو",
                  "لا شيءَ بشرٍ حجرٌ", "بشرٌ × حجرٌ = 0")

    def test_some(self):
        self.same("ایسا نہیں کہ ہر س: ایسا نہیں کہ س حيي ہو اور س بشر ہو",
                  "بعضُ حييٍ بشرٌ", "حييٌ × بشرٌ ≠ 0")

    def test_some_not(self):
        self.same("ایسا نہیں کہ ہر س: ایسا نہیں کہ س حيي ہو اور س بشر نہ ہو",
                  "بعضُ حييٍ لا بشرٌ", "حييٌ × (1 − بشرٌ) ≠ 0")


class LibraryWords(unittest.TestCase):
    APART = "تباينٌ ا بٌ : لا شيءَ ا بٌ"

    def test_opened(self):
        self.assertEqual(gates(*MAN, self.APART, "تباينٌ بشرٌ حجرٌ"),
                         ["ہر س: ایسا نہیں کہ س بشر ہو اور س حجر ہو"])

    def test_word_on_word(self):
        self.assertEqual(gates(*MAN, self.APART, "خصمٌ ا بٌ : تباينٌ بٌ ا", "خصمٌ بشرٌ حجرٌ"),
                         ["ہر س: ایسا نہیں کہ س حجر ہو اور س بشر ہو"])

    def test_definition_line(self):
        line = good(*MAN, self.APART)[-1]
        self.assertEqual((line.role, line.facts, line.told.text), (Role.LIBRARY, (), "تباين"))


class Lines(unittest.TestCase):
    def test_introduction_and_unit(self):
        first, second = good("سنمٌ : طولٌ", "مترٌ = 100 × سنمٌ")
        self.assertEqual((first.role, first.told.text), (Role.INTRODUCTION, "سنم"))
        self.assertEqual((second.role, second.told.text, second.unit[0].digits, second.unit[1].text),
                         (Role.UNIT, "متر", "100", "سنم"))

    def test_modality(self):
        self.assertEqual(good(*MAN, "ضروريٌ كللُ بشرٍ حييٌ")[-1].modality, "ضروري")

    def test_counting_stays_arithmetic(self):
        line = good("حييٌ : نوعٌ", "بشرٌ : نوعٌ", "2 بشرٌ + 3 حييٌ = 5 حييٌ ؟")[-1]
        self.assertIsInstance(line.facts[0], Same)


if __name__ == "__main__":
    unittest.main()
