"""1.1 کی نئی باتوں کی Resolver جانچ: python3 -m unittest discover -s tests -p test_resolver_11.py

ابھی چلائی نہیں گئی۔ سب حصے بننے کے بعد اکٹھی جانچ میں چلے گی۔
"""

import unittest

from resolver import Job, describe, resolve


def good(*lines):
    result = resolve("\n".join(lines))
    assert not result.errors, (lines, [str(e) for e in result.errors])
    assert len(result.lines) == len(lines)
    return result


def names(result):
    return {name.text: name for name in result.names}


MAN = ("حييٌ : نوعٌ", "نطقٌ : نوعٌ", "بشرٌ : حييٌ × نطقٌ")


class Introduced(unittest.TestCase):
    def wrong(self, lines, line, *words):
        """ایک ہی غلطی آئے، اسی سطر پر، اور پیغام میں یہ الفاظ ہوں۔"""
        result = resolve("\n".join(lines))
        self.assertEqual(len(result.errors), 1, [str(e) for e in result.errors])
        self.assertEqual(result.errors[0].line, line, str(result.errors[0]))
        for word in words:
            self.assertIn(word, result.errors[0].message)

    def test_definition_introduces(self):
        result = good(*MAN, "'زيد' : فردٌ", "'زيد' بشرٌ")
        found = names(result)
        self.assertEqual((found["بشر"].introduced, found["بشر"].defined), (3, 3))
        self.assertEqual((found["حيي"].introduced, found["حيي"].defined), (1, 0))
        self.assertEqual(found["'زيد'"].job, Job.INDIVIDUAL)

    def test_missing(self):
        self.wrong((*MAN, "كللُ بسرٍ حييٌ"), 4, "تعارف نہیں")
        self.wrong((*MAN, "'زيد' بشرٌ"), 4, "فردٌ")
        self.wrong(("نطقٌ : نوعٌ", "بشرٌ : حييٌ × نطقٌ", "حييٌ : نوعٌ"), 2, "استعمال سے پہلے")

    def test_twice(self):
        self.wrong(("حييٌ : نوعٌ", "حييٌ : نوعٌ"), 2, "ایک بار")
        self.wrong((*MAN, "بشرٌ : نوعٌ"), 4, "ایک بار")

    def test_language_words(self):
        result = good("حييٌ : نوعٌ", "كللُ حييٍ شيءٌ", "ا : 5", "س = ا")
        self.assertEqual(describe(names(result)["شيء"]), "شيء: زبان کا لفظ")

    def test_relation(self):
        result = good("صغرٌ : نسبةٌ", "'زيد' : فردٌ", "'عمر' : فردٌ", "'زيد' (صغرٌ) 'عمر'")
        smaller = names(result)["صغر"]
        self.assertEqual((smaller.job, smaller.sides, smaller.defined), (Job.RELATION, 2, 0))

    def test_quantified(self):
        good(*MAN, "لا شيءَ بشرٍ نطقٌ", "بعضُ حييٍ لا بشرٌ", "2 بشرٌ + 3 حييٌ ؟", "بشرٌ ÷ حييٌ ؟",
             "ضروريٌ كللُ بشرٍ حييٌ")

    def test_units(self):
        result = good("سنمٌ : طولٌ", "مترٌ = 100 × سنمٌ")
        meter = names(result)["متر"]
        self.assertEqual((meter.job, meter.dimension, meter.defined), (Job.UNIT, "طول", 2))
        self.wrong(("مترٌ = 100 × سنمٌ",), 1, "بنیادی اکائی")
        self.wrong(("سنمٌ : طولٌ", "رطلٌ : وزنٌ", "رطلٌ = 40 × سنمٌ"), 3, "اکائی")

    def test_library_word(self):
        result = good(*MAN, "تباينٌ ا بٌ : لا شيءَ ا بٌ", "تباينٌ بشرٌ حييٌ")
        word = result.library_words()["تباين"]
        self.assertEqual((word.sides, word.defined), (2, 4))
        self.assertIs(result.kind_of(result.lines[4].statement.name), Job.LIBRARY)


if __name__ == "__main__":
    unittest.main()
