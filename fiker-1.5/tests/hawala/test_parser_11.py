"""1.1 کی نئی باتوں کی Parser جانچ: python3 -m unittest discover -s tests -p test_parser_11.py

ابھی چلائی نہیں گئی۔ سب حصے بننے کے بعد اکٹھی جانچ میں چلے گی۔
"""

import unittest

from parser import (Claim, Introduction, Is, LibraryDefinition, LibraryUse, NoneOf, Not, Quantity, SomeOf,
                    UnitDefinition, ValueQuestion, WordDefinition, parse)


def read(text):
    lines, errors = parse(text)
    assert not errors, (text, [str(e) for e in errors])
    return lines[-1]


class New(unittest.TestCase):
    def test_quantified(self):
        for text, kind, denied in (("لا شيءَ بشرٍ حجرٌ", NoneOf, False), ("بعضُ حييٍ بشرٌ", SomeOf, False),
                                   ("بعضُ حييٍ لا بشرٌ", SomeOf, True)):
            statement = read(text).statement
            self.assertIsInstance(statement, Is, text)
            self.assertIsInstance(statement.subject, kind, text)
            self.assertEqual(statement.denied, denied, text)

    def test_not(self):
        self.assertTrue(read("'زيد' لا حجرٌ").statement.denied)
        self.assertEqual(read("س ≠ 5"), read("لا س = 5"))
        self.assertIsInstance(read("س ≠ 5").statement, Not)

    def test_new_lines(self):
        for text, kind in (("بشرٌ : حييٌ × نطقٌ", WordDefinition), ("'زيد' : فردٌ", Introduction),
                           ("حييٌ : نوعٌ", Introduction), ("مترٌ = 100 × سنمٌ", UnitDefinition),
                           ("تباينٌ ا بٌ : لا شيءَ ا بٌ", LibraryDefinition), ("بشرٌ ÷ حييٌ ؟", ValueQuestion),
                           ("2 بشرٌ + 3 فرسٌ ؟", ValueQuestion)):
            self.assertIsInstance(read(text), kind, text)

    def test_category_words_are_ordinary_names(self):
        for text in ("فردٌ : نوعٌ", "طولٌ : مقياسٌ", "وزنٌ : مقياسٌ"):
            self.assertIsInstance(read(text), Introduction, text)

    def test_quantity(self):
        value = read("2 بشرٌ + 3 فرسٌ ؟").value
        self.assertIsInstance(value.left, Quantity)
        self.assertNotIsInstance(read("2 + 3 فردٌ ؟"), ValueQuestion)

    def test_measures(self):
        start = "سنمٌ : طولٌ\nمترٌ = 100 × سنمٌ\n"
        self.assertIsInstance(read(start + "2 مترٌ ؟").value, Quantity)
        for text in ("2 مترٌ = 200 سنمٌ ؟", "200 سنمٌ = 2 مترٌ ؟", "2 مترٌ > 150 سنمٌ ؟"):
            statement = read(start + text).statement
            self.assertIsInstance(statement.left, Quantity, text)
            self.assertIsInstance(statement.right, Quantity, text)

    def test_constant_with_unit(self):
        start = "سنمٌ : طولٌ\nمترٌ = 100 × سنمٌ\n"
        self.assertIsInstance(read(start + "ا : 2 مترٌ").value, Quantity)

    def test_library_word(self):
        line = read("تباينٌ ا بٌ : لا شيءَ ا بٌ\nتباينٌ بشرٌ فرسٌ")
        self.assertIsInstance(line, Claim)
        self.assertIsInstance(line.statement, LibraryUse)

    def test_library_equation_between_holes(self):
        for meaning in ("ا = بٌ", "ا ≠ بٌ", "ا = 1 − بٌ"):
            self.assertIsInstance(read(f"تساويٌ ا بٌ : {meaning}"), LibraryDefinition, meaning)

    def test_modality(self):
        self.assertEqual(read("ضروريٌ كللُ بشرٍ حييٌ").modality, "ضروري")

    def test_wrong(self):
        for text in ("'سقراط' ليسَ حجرٌ", "بشرٌ : حييٌ + نطقٌ", "كللُ بشرٍ لا حجرٌ", "لا شيءَ بشرٍ لا حجرٌ",
                     "بعضُ حييٍ = 5"):
            lines, errors = parse(text)
            self.assertFalse(lines, text)
            self.assertEqual(len(errors), 1, text)


if __name__ == "__main__":
    unittest.main()
