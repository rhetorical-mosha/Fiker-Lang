"""Resolver کی جانچ: python3 -m unittest discover -s tests -p test_resolver.py"""

import io
import random
import unittest
from contextlib import redirect_stdout
from graphlib import CycleError, TopologicalSorter

from resolver import Job, RelationDefinition, describe, found_in, parse, resolve, show


def good(*lines):
    """ایسی عبارت جس میں کوئی غلطی نہیں۔"""
    result = resolve("\n".join(lines))
    assert not result.errors, (lines, [str(e) for e in result.errors])
    assert len(result.lines) == len(lines)
    return result


def names(result):
    return {name.text: name for name in result.names}


def bases(result):
    return [name.text for name in result.names if not name.defined]


class Checks(unittest.TestCase):
    def wrong(self, lines, line, piece, *words):
        """ایک ہی غلطی آئے، اسی سطر اور ٹکڑے پر، اور پیغام میں یہ الفاظ ہوں۔"""
        result = resolve("\n".join(lines))
        self.assertEqual(len(result.errors), 1, [str(e) for e in result.errors])
        error = result.errors[0]
        self.assertEqual((error.line, error.piece), (line, piece), str(error))
        for word in words:
            self.assertIn(word, error.message)
        self.assertNotIn(line, [l.line for l in result.lines])
        self.assertEqual(len(result.lines), len(lines) - 1)
        return result


class Links(Checks):
    """ہر لفظ اپنی تعریف سے جڑتا ہے"""

    def test_word(self):
        result = good("بشرٌ : جسمٌ + نطقٌ", "كللُ بشرٍ جسمٌ", "'سقراط' بشرٌ")
        definition, every, one = result.lines
        man = result.name(definition.word)
        self.assertIs(man.definition, definition)
        self.assertIs(result.name(every.statement.subject.kind), man)
        self.assertIs(result.name(one.statement.kind), man)
        self.assertEqual(man.made_of, (result.name(definition.genus), result.name(definition.differences[0])))
        self.assertIs(result.name(every.statement.kind), man.made_of[0])

    def test_relation(self):
        result = good("س (صغرٌ) ص : ص (كبرٌ) س", "'زيد' (صغرٌ) 'عمر'")
        smaller = names(result)["صغر"]
        self.assertEqual((smaller.job, smaller.sides), (Job.RELATION, 2))
        self.assertIsInstance(smaller.definition, RelationDefinition)
        self.assertEqual([n.text for n in smaller.made_of], ["كبر"])
        self.assertIs(result.name(result.lines[1].statement.name), smaller)

    def test_constant(self):
        result = good("ا : 5", "ب : ا × 2 + ا", "ب = 15")
        found = names(result)
        self.assertEqual(found["ا"].definition, result.lines[0])
        self.assertEqual(found["ب"].made_of, (found["ا"],))
        self.assertIs(result.name(result.lines[2].statement.left), found["ب"])

    def test_individual(self):
        result = good("'زيد' بشرٌ", "'زيدٌ' (أبوٌ) 'عمر'")
        found = names(result)
        self.assertEqual(found["'زيد'"].job, Job.INDIVIDUAL)
        self.assertIs(result.name(result.lines[1].statement.sides[0]), found["'زيد'"])
        self.assertIsNot(found["'زيد'"], found["'عمر'"])

    def test_same_letters_other_sort(self):
        """'بشر' فرد کا نام ہے اور بشرٌ لفظ، دونوں ساتھ چل سکتے ہیں"""
        self.assertEqual([n.job for n in good("'بشر' بشرٌ").names], [Job.INDIVIDUAL, Job.KIND])

    def test_every_place_is_seen(self):
        """شرط، نفی، فرض، نتیجہ، سوال اور حساب کے اندر والے نام بھی"""
        result = good("فرضٌ إنْ س بشرٌ فَ ليسَ كللُ حجرٍ (كبرً) 'زيد' ، ا", "إذنْ 'عمر' ليسَ كتبً",
                      "ليسَ −(ب + 2) = ج ؟")
        self.assertEqual([n.text for n in result.names],
                         ["بشر", "حجر", "كبر", "'زيد'", "ا", "'عمر'", "كتب", "ب", "ج"])

    def test_and_or(self):
        """وَ اور أوْ کے ہر حصے کے نام بھی، مختصر لکھائی میں بھی"""
        result = good("بشرٌ : جسمٌ + نطقٌ", "'زيد' بشرٌ أوْ حجرٌ أوْ 'عمر' (كبرٌ) ا", "كللُ عددٍ زوجٌ أوْ ليسَ فردً",
                      "إنْ س بشرٌ وَ س كتبٌ فَ س جسمٌ")
        self.assertEqual([n.text for n in result.names],
                         ["بشر", "جسم", "نطق", "'زيد'", "حجر", "'عمر'", "كبر", "ا", "عدد", "زوج", "فرد", "كتب"])
        self.assertIs(result.name(result.lines[1].statement.parts[0].kind).definition, result.lines[0])

    def test_and_or_wrong_name(self):
        """أوْ کے دوسرے حصے میں نام کا کام بدلے تو غلطی اسی ٹکڑے پر آتی ہے"""
        self.wrong(("'زيد' (كبرٌ) 'عمر'", "'زيد' بشرٌ أوْ كبرٌ"), 2, 4)

    def test_value_question(self):
        """قیمت کے سوال میں آنے والا نام اپنی تعریف سے جڑتا ہے، تعریف نہ ہو تو بھی غلطی نہیں"""
        result = good("ا : 5", "ا × 2 + ب ؟", "2 + 3 ؟")
        self.assertEqual([n.text for n in result.names], ["ا", "ب"])
        self.assertIs(result.name(result.lines[1].value.left.left), names(result)["ا"])
        self.assertEqual(describe(names(result)["ب"]), "ب: کانسٹنٹ، قیمت نہیں رکھی")

    def test_new_signs(self):
        """چھوٹا بڑا، قوت اور جذر کے اندر کے نام بھی جڑتے ہیں، تعریف میں بھی۔"""
        result = good("ا : √(ج + 1)", "ب² < 2 × √ا ؟", "ليسَ ج > ا", "√د ؟")
        self.assertEqual([n.text for n in result.names], ["ا", "ج", "ب", "د"])
        self.assertEqual([n.text for n in names(result)["ا"].made_of], ["ج"])
        less = result.lines[1].statement
        self.assertIs(result.name(less.right.right.value), names(result)["ا"])
        self.assertIs(result.name(less.left.left), names(result)["ب"])
        self.wrong(["ا : √ب", "ب : ا²"], 2, 3, "دور بنتا ہے")

    def test_parser_lines_unchanged(self):
        text = "بشرٌ : جسمٌ + نطقٌ\n'سقراط' بشرٌ ؟"
        self.assertEqual(resolve(text).lines, parse(text)[0])


class InsideLists(Checks):
    """فہرست کے اندر کے نام بھی گنے جاتے ہیں"""

    def test_right(self):
        result = good("ا : 5", "'ج' (خططٌ) ((ا، 2)، 'ب')")
        self.assertEqual({"ا", "خطط", "'ج'", "'ب'"} - set(names(result)), set())

    def test_wrong(self):
        result = resolve("ا : (ب، 2)\nب : (ا، 3)")            # دائرہ فہرست کے راستے
        self.assertEqual([e.line for e in result.errors], [2])


class Bases(Checks):
    """تعریف نہ ہو تو بنیادی لفظ، ایرر نہیں"""

    def test_listed(self):
        result = good("بشرٌ : جسمٌ + نطقٌ", "'زيد' (أبوٌ) 'عمر'", "ا (كبرٌ) ب")
        self.assertEqual(bases(result), ["جسم", "نطق", "'زيد'", "أبو", "'عمر'", "ا", "كبر", "ب"])
        self.assertEqual(describe(names(result)["جسم"]), "جسم: نوع، بنیادی لفظ")
        self.assertEqual(describe(names(result)["أبو"]), "أبو: نسبت، 2 فریق، بنیادی لفظ")
        self.assertEqual(describe(names(result)["ا"]), "ا: کانسٹنٹ، قیمت نہیں رکھی")
        self.assertEqual(describe(names(result)["'زيد'"]), "'زيد': فرد")
        self.assertEqual(describe(names(result)["بشر"]), "بشر: نوع، تعریف سطر 1 میں (جسم، نطق سے)")

    def test_variables_and_numbers_not_listed(self):
        self.assertEqual(good("س + 2 = ص").names, [])


class Order(Checks):
    """تعریف پہلے ہو یا بعد میں"""

    def test_definition_after_use(self):
        result = good("'سقراط' بشرٌ", "ب : ا + 1", "بشرٌ : جسمٌ + نطقٌ", "ا : 5")
        self.assertEqual(names(result)["بشر"].defined, 3)
        self.assertEqual(names(result)["ا"].defined, 4)
        self.assertIs(names(result)["بشر"].definition, result.lines[2])


class Marks(Checks):
    """اعراب سے لفظ پہچاننا"""

    def test_inner_marks_optional(self):
        result = good("كَتِبٌ : جسمٌ + نطقٌ", "س كتبٌ", "س كَتبٌ", "كللُ كتِبٍ جسمٌ")
        self.assertEqual([n.text for n in result.names], ["كَتِب", "جسم", "نطق"])
        self.assertEqual(result.names[0].defined, 1)

    def test_fullest_spelling_shown(self):
        self.assertEqual(good("س كتبٌ", "س كَتِبٌ", "س كَتبٌ").names[0].text, "كَتِب")

    def test_halves_make_one(self):
        self.assertEqual(len(good("س كَتبٌ", "س كتِبٌ", "س كتبٌ").names), 1)

    def test_two_words(self):
        result = good("كَتِبٌ : جسمٌ + نطقٌ", "كِتَبٌ : جسمٌ + ورقٌ", "س كَتِبٌ", "س كِتَبٌ", "س كِتبٌ")
        found = names(result)
        self.assertIs(result.name(result.lines[2].statement.kind), found["كَتِب"])
        self.assertIs(result.name(result.lines[3].statement.kind), found["كِتَب"])
        self.assertIs(result.name(result.lines[4].statement.kind), found["كِتَب"])

    def test_unclear(self):
        self.wrong(["س كَتِبٌ", "ص كِتَبٌ", "ع كتبٌ"], 3, 2, "مراد", "كَتِب (سطر 1)", "كِتَب (سطر 2)")
        self.wrong(["س كتبٌ", "س كَتِبٌ", "س كِتَبٌ"], 1, 2, "كَتِب (سطر 2)، كِتَب (سطر 3)")
        self.wrong(["س كَتبٌ", "س كَتِبٌ", "س كَتُبٌ"], 1, 2, "كَتِب", "كَتُب")

    def test_unclear_shows_only_fullest(self):
        """كَتب کو كَتِب کے ساتھ الگ نہیں گنا جاتا"""
        error = resolve("س كَتبٌ\nس كَتِبٌ\nس كِتَبٌ\nس كتبٌ").errors[0]
        self.assertEqual(error.message.count("سطر"), 2)

    def test_no_marks_written_anywhere(self):
        self.assertEqual(len(good("س كتبٌ", "ص كتبٌ").names), 1)

    def test_hamza_and_alif(self):
        self.assertEqual(len(good("'زيد' (أبوٌ) 'عمر'", "'زيد' (ءبوٌ) 'عمر'").names), 3)
        self.assertEqual(len(good("س بابٌ", "س بَابٌ").names), 1)


class Once(Checks):
    """ایک نام کی ایک ہی تعریف"""

    def test_word(self):
        result = self.wrong(["بشرٌ : جسمٌ + نطقٌ", "بشرٌ : حييٌ + فكرٌ"], 2, 1, "سطر 1 میں آ چکی")
        self.assertIs(names(result)["بشر"].definition, result.lines[0])
        self.wrong(["بشرٌ : جسمٌ + نطقٌ", "بشرٌ : جسمٌ + نطقٌ"], 2, 1, "ایک ہی تعریف")

    def test_relation(self):
        self.wrong(["س (صغرٌ) ص : ص (كبرٌ) س", "ع (صغرٌ) ش : ش (كبرٌ) ع"], 2, 3, "سطر 1 میں آ چکی")

    def test_constant(self):
        self.wrong(["ا : 5", "ا : 6"], 2, 1, "قیمت سطر 1", "پھر نہیں بدلتی")
        good("ا : 5", "ا = 5", "ب : 5")

    def test_marks_make_other_word(self):
        good("كَتِبٌ : جسمٌ + نطقٌ", "كِتَبٌ : جسمٌ + ورقٌ")
        self.wrong(["كَتِبٌ : جسمٌ + نطقٌ", "كتبٌ : جسمٌ + ورقٌ"], 2, 1, "سطر 1 میں آ چکی")


class OneJob(Checks):
    """ایک لفظ یا نوع ہے یا نسبت"""

    def test_first_use_decides(self):
        self.wrong(["س كبرٌ", "س (كبرٌ) ص"], 2, 3, "یہاں نسبت", "سطر 1 میں نوع")
        self.wrong(["س (كبرٌ) ص", "كللُ كبرٍ جسمٌ"], 2, 2, "یہاں نوع", "سطر 1 میں نسبت")

    def test_definition_decides(self):
        self.wrong(["س صغرٌ", "س (صغرٌ) ص : ص (كبرٌ) س"], 1, 2, "یہاں نوع", "سطر 2 میں نسبت")
        self.wrong(["بشرٌ : جسمٌ + كبرٌ", "س (كبرٌ) ص : ص (صغرٌ) س"], 1, 5, "سطر 2 میں نسبت")

    def test_two_definitions(self):
        self.wrong(["كبرٌ : جسمٌ + نطقٌ", "س (كبرٌ) ص : ص (صغرٌ) س"], 2, 3, "سطر 1 میں نوع")

    def test_same_line(self):
        self.wrong(["كللُ كبرٍ (كبرٌ) 'زيد'"], 1, 4, "اسی سطر میں نوع")

    def test_genus_and_difference_are_kinds(self):
        good("بشرٌ : جسمٌ + نطقٌ", "كللُ نطقٍ جسمٌ", "نطقٌ : حييٌ + فكرٌ")


class Sides(Checks):
    """نسبت کے فریق ہر جگہ اتنے ہی"""

    def test_same(self):
        good("ا (وسطٌ) ب ، ج", "س (وسطٌ) ص ، ع", "ليسَ س (وسطً) ص ، ع")

    def test_first_use_decides(self):
        self.wrong(["'زيد' (أبوٌ) 'عمر'", "'زيد' (أبوٌ) 'عمر' ، 'بكر'"], 2, 3, "3 فریقوں", "سطر 1 میں 2")

    def test_definition_decides(self):
        self.wrong(["ا (صغرٌ) ب ، ج", "س (صغرٌ) ص : ص (كبرٌ) س"], 1, 3, "3 فریقوں", "سطر 2 میں 2")


class Circles(Checks):
    """دور"""

    def test_itself(self):
        self.wrong(["بشرٌ : بشرٌ + نطقٌ"], 1, 3, "اپنی ہی تعریف")
        self.wrong(["ا : ا + 1"], 1, 3, "اپنی ہی قیمت")
        self.wrong(["س (كبرٌ) ص : ص (كبرٌ) س"], 1, 9, "اپنی ہی تعریف")

    def test_two(self):
        result = self.wrong(["بشرٌ : جسمٌ + نطقٌ", "نطقٌ : بشرٌ + فكرٌ"], 2, 3, "دور",
                            "نطق کی تعریف میں بشر ہے (سطر 2)، بشر کی تعریف میں نطق ہے (سطر 1)")
        self.assertIn("سطر 2 میں غلطی", describe(names(result)["نطق"]))
        self.assertIsNone(names(result)["نطق"].definition)

    def test_long(self):
        self.wrong(["بشرٌ : حييٌ + نطقٌ", "حييٌ : جسمٌ + حسسٌ", "حسسٌ : فعلٌ + جسمٌ", "فعلٌ : حدثٌ + بشرٌ"], 4, 5,
                   "فعل کی تعریف میں بشر", "بشر کی تعریف میں حيي", "حيي کی تعریف میں حسس", "حسس کی تعریف میں فعل")

    def test_shortest_shown(self):
        self.wrong(["بشرٌ : نطقٌ + جسمٌ", "حييٌ : حسسٌ + جسمٌ", "حسسٌ : نطقٌ + جسمٌ", "نطقٌ : بشرٌ + حييٌ"], 4, 3,
                   "نطق کی تعریف میں بشر ہے (سطر 4)، بشر کی تعریف میں نطق ہے (سطر 1)")

    def test_values(self):
        self.wrong(["ا : ب + 1", "ب : ج × 2", "ج : 3 − ا"], 3, 5, "ج کی قیمت میں ا", "ب کی قیمت میں ج")

    def test_relations(self):
        self.wrong(["س (صغرٌ) ص : ص (كبرٌ) س", "س (كبرٌ) ص : ص (صغرٌ) س"], 2, 9, "كبر کی تعریف میں صغر")

    def test_relation_may_use_words(self):
        good("س (كبرٌ) ص : إنْ س بشرٌ فَ ص حجرٌ", "بشرٌ : جسمٌ + نطقٌ", "ص (صغرٌ) س : س (كبرٌ) ص")

    def test_rule_is_not_definition(self):
        """قاعدے میں نسبت اپنا نام دوبارہ لے سکتی ہے"""
        good("إنْ س (كبرٌ) ص فَ إنْ ص (كبرٌ) ع فَ س (كبرٌ) ع", "كللُ بشرٍ جسمٌ", "كللُ جسمٍ بشرٌ")

    def test_two_circles_both_told(self):
        result = resolve("بشرٌ : نطقٌ + جسمٌ\nنطقٌ : بشرٌ + جسمٌ\nا : ب\nب : ا")
        self.assertEqual([(e.line, e.piece) for e in result.errors], [(2, 3), (4, 3)])

    def test_same_words_twice_is_no_circle(self):
        good("بشرٌ : حييٌ + نطقٌ", "حييٌ : جسمٌ + حسسٌ", "نطقٌ : جسمٌ + حسسٌ")


class Errors(Checks):
    def test_earlier_errors_kept(self):
        result = resolve("گلبٌ : جسمٌ + نطقٌ\nبشرٌ جسمٌ\nا : 5\nا : 6\nس بشرٌ")
        self.assertEqual([e.line for e in result.errors], [1, 2, 4])
        self.assertEqual([l.line for l in result.lines], [3, 5])
        self.assertEqual([e.line for e in resolve("ا : 5\nا : 6\nبشرٌ جسمٌ").errors], [2, 3])

    def test_several_in_one_line(self):
        result = resolve("س (كبرٌ) ص\nس (صغرٌ) ص\nكللُ كبرٍ صغرٌ")
        self.assertEqual([(e.line, e.piece) for e in result.errors], [(3, 2), (3, 3)])

    def test_told_once_per_line(self):
        self.wrong(["س كَتِبٌ", "س كِتَبٌ", "كللُ كتبٍ (حبب\u064C) كللُ كتبٍ"], 3, 2, "مراد")

    def test_wording(self):
        error = resolve("ا : 5\nا : 6").errors[0]
        self.assertEqual(str(error), "سطر 2، ٹکڑا 1: «ا» کی قیمت سطر 1 میں رکھی جا چکی ہے، "
                                     "کانسٹنٹ کی قیمت پھر نہیں بدلتی")

    def test_empty(self):
        self.assertEqual(resolve("").names, [])


class Everything(unittest.TestCase):
    """بے ترتیب پروگرام"""

    LETTERS = "بتثجحخدذرزسشصضطظعغقكلمنه"

    def words(self, rng, count):
        found = set()
        while len(found) < count:
            letters = "".join(rng.sample(self.LETTERS, 3))
            found.add(letters)
        return sorted(found)

    def test_circles_against_python(self):
        """دور ہے یا نہیں، یہ Python کے اپنے طریقے (graphlib) سے ملایا جاتا ہے۔"""
        rng, circles = random.Random(1), 0
        for _ in range(3000):
            words = self.words(rng, rng.randint(3, 9))
            graph = {word: rng.sample(words, 2) for word in rng.sample(words, rng.randint(1, len(words)))}
            result = resolve("\n".join(f"{w}ٌ : {a}ٌ + {b}ٌ" for w, (a, b) in graph.items()))
            try:
                list(TopologicalSorter(graph).static_order())
                self.assertEqual(result.errors, [])
            except CycleError:
                circles += 1
                self.assertTrue(result.errors)
                self.assertTrue(all("دور" in e.message or "اپنی ہی" in e.message for e in result.errors))
            # جو تعریفیں رہ گئیں ان میں دور نہیں، اور چھوٹی ہوئی کوئی بھی واپس ڈالیں تو دور بنتا ہے
            left = {l.word.letters: graph[l.word.letters] for l in result.lines}
            list(TopologicalSorter(left).static_order())
            for word in graph.keys() - left.keys():
                with self.assertRaises(CycleError):
                    list(TopologicalSorter(left | {word: graph[word]}).static_order())
        self.assertGreater(circles, 500)
        self.assertLess(circles, 2500)

    def test_order_of_lines_does_not_matter(self):
        rng = random.Random(2)
        for _ in range(1000):
            words = self.words(rng, 8)
            lines = [f"{w}ٌ : {rng.choice(words[:i])}ٌ + {rng.choice(words[:i])}ٌ"
                     for i, w in enumerate(words) if i > 1 and rng.random() < 0.8]
            lines += [f"'زيد' {rng.choice(words)}ٌ" for _ in range(3)]
            before = resolve("\n".join(lines))
            rng.shuffle(lines)
            after = resolve("\n".join(lines))
            self.assertEqual(before.errors + after.errors, [])

            def linked(result):
                return {n.text: (n.job, bool(n.definition), [p.text for p in n.made_of]) for n in result.names}
            self.assertEqual(linked(before), linked(after))

    def test_marks_rule(self):
        """ایک ہی حروف کی بے ترتیب لکھائیاں: جو ٹکرائیں وہ الگ، جو صاف ہوں اور نہ ٹکرائیں وہ ایک۔"""
        rng, unclear = random.Random(3), 0
        for _ in range(4000):
            marks = [(rng.choice(["", "\u064E", "\u0650", "\u064F"]), rng.choice(["", "\u064E", "\u0650", "\u0652"]))
                     for _ in range(rng.randint(2, 5))]
            result = resolve("\n".join(f"س ك{a}ت{b}بٌ" for a, b in marks))
            wrong = {e.line for e in result.errors}
            unclear += bool(wrong)
            clash = [[any(x and y and x != y for x, y in zip(a, b)) for b in marks] for a in marks]
            for i in range(len(marks)):
                near = [j for j in range(len(marks)) if not clash[i][j]]
                self.assertEqual(i + 1 in wrong, any(clash[j][k] for j in near for k in near))
            name = {line.line - 1: result.name(line.statement.kind) for line in result.lines}
            for i in name:
                for j in name:
                    self.assertEqual(name[i] is name[j], not clash[i][j])
        self.assertGreater(unclear, 500)

    def test_never_breaks(self):
        """بے ترتیب پروگرام: ہر سطر یا جواب میں آئے یا اس پر غلطی ہو، پروگرام کبھی نہ رکے۔"""
        rng = random.Random(4)
        pieces = ("بشرٌ : جسمٌ + نطقٌ|نطقٌ : بشرٌ + فكرٌ|جسمٌ : نطقٌ + كبرٌ|س (كبرٌ) ص : ص (صغرٌ) س|"
                  "س (صغرٌ) ص : ص (كبرٌ) س|ا : ب + 1|ب : ا × 2|ا : 5|كللُ بشرٍ جسمٌ|'زيد' (كبرٌ) 'عمر'|"
                  "ا (كبرٌ) ب ، ج|ا + ب ؟|س كَتِبٌ|كتبٌ : جسمٌ + نطقٌ|كِتَبٌ : كتبٌ + نطقٌ|س كبرٌ ؟|فرضٌ س كَتبٌ|"
                  "إذنْ س (بشرٌ) ص|بشرٌ جسمٌ|گلبٌ").split("|")
        for _ in range(8000):
            lines = [rng.choice(pieces) for _ in range(rng.randint(1, 8))]
            result = resolve("\n".join(lines))
            kept, wrong = {l.line for l in result.lines}, {e.line for e in result.errors}
            self.assertEqual(kept | wrong, set(range(1, len(lines) + 1)))
            self.assertFalse(kept & wrong)
            for line in result.lines:
                for item in found_in(line):
                    name = result.name(item.node)
                    self.assertEqual((name.job, name.sides), (item.job, item.sides))
            for name in result.names:
                self.assertTrue(describe(name))
                self.assertEqual(name.definition is not None, name.defined in kept)

    def test_big_program(self):
        """ہزاروں تعریفوں کی لمبی زنجیر"""
        words = [a + b + c for a in self.LETTERS for b in self.LETTERS for c in self.LETTERS
                 if a + b + c not in ("كلل", "ليس")][:5000]
        lines = [f"{b}ٌ : {a}ٌ + {a}ٌ" for a, b in zip(words, words[1:])]
        for text in (lines, lines[::-1]):
            self.assertEqual(resolve("\n".join(text)).errors, [])
        lines.append(f"{words[0]}ٌ : {words[-1]}ٌ + جسمٌ")
        self.assertEqual([e.line for e in resolve("\n".join(lines)).errors], [5000])

    def test_very_deep(self):
        text = "إنْ س بشرٌ فَ " * 900 + "س بشرٌ\nس = " + " + ".join(["ا"] * 5000)
        self.assertEqual(len(resolve(text).lines), 2)

    def test_show(self):
        out = io.StringIO()
        with redirect_stdout(out):
            show("بشرٌ : جسمٌ + نطقٌ\nا : 5\nا : 6")
        self.assertEqual(out.getvalue().splitlines(), [
            "بشر: نوع، تعریف سطر 1 میں (جسم، نطق سے)", "جسم: نوع، بنیادی لفظ", "نطق: نوع، بنیادی لفظ",
            "ا: کانسٹنٹ، قیمت سطر 2 میں",
            "غلطی: سطر 3، ٹکڑا 1: «ا» کی قیمت سطر 2 میں رکھی جا چکی ہے، کانسٹنٹ کی قیمت پھر نہیں بدلتی"])


if __name__ == "__main__":
    unittest.main()
