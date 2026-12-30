"""Output کی جانچ: python3 -m unittest discover -s tests -p test_output.py"""

import io
import sys
import tempfile
import unittest
from contextlib import redirect_stdout
from html.parser import HTMLParser
from pathlib import Path
from unittest.mock import patch

from output import COLOURS, ERROR, main, page, plain, report
from kernel import Answer
from evaluator import library_files

needs_algebra = unittest.skipUnless("algebra.py" in [path.name for path in library_files()],
                                    "needs the algebra library, which is not part of Fiker 1.0")
LAW = "كللُ بشرٍ جسمٌ", "'سقراط' بشرٌ"
SAMPLE = Path(__file__).resolve().parent / "misal.txt"


def rows(*lines):
    return report("\n".join(lines)).rows


def last(*lines):
    return rows(*lines)[-1]


def words(*lines):
    return [row.word for row in rows(*lines)]


class Reader(HTMLParser):
    """صفحہ ویسے پڑھتا ہے جیسے براؤزر: کون سے خانے، کون سے پتے، اور آنکھ کو کیا دکھتا ہے"""
    EMPTY = {"meta", "br"}

    def __init__(self, text):
        super().__init__()
        self.open, self.tags, self.links, self.ids, self.seen, self.under = [], [], [], [], [], []
        self.feed(text)
        self.close()
        assert not self.open, self.open

    def handle_starttag(self, tag, attrs):
        attrs = dict(attrs)
        self.tags.append(tag)
        self.links += [attrs[name] for name in ("href", "src") if name in attrs]
        self.ids += [attrs["id"]] if "id" in attrs else []
        if tag not in self.EMPTY:
            self.open.append(tag)

    def handle_endtag(self, tag):
        assert self.open.pop() == tag, tag

    def handle_data(self, data):
        if "style" not in self.open:
            self.seen.append(data)
        if "u" in self.open:
            self.under.append(data)

    @property
    def text(self):
        return " ".join(" ".join(self.seen).split())


def read(*lines, title="فکر"):
    return Reader(page(report("\n".join(lines)), title))


# ================================================================ ہر سطر کا لفظ


class Words(unittest.TestCase):
    def test_accepted(self):
        self.assertEqual(words("بشرٌ : جسمٌ + نطقٌ", "كللُ حجرٍ جسمٌ", "ا : 5", "فرضٌ س بشرٌ"), ["قبول"] * 4)

    def test_not_accepted(self):
        """اوپر کی سطر سے ٹکرائے یا غلط لکھی ہو تو «قبول» نہیں آتا"""
        self.assertEqual(words("'زيد' بشرٌ", "'زيد' ليسَ بشرً"), ["قبول", ERROR])
        self.assertEqual(words("بشرٌ جسمٌ", "ا = = 5"), [ERROR, ERROR])

    def test_proved_and_refused(self):
        self.assertEqual(last(*LAW, "إذنْ 'سقراط' جسمٌ").word, "ثابت")
        self.assertEqual(last(*LAW, "إذنْ 'زيد' جسمٌ").word, "رد")
        self.assertEqual(last("كللُ بشرٍ جسمٌ", "'زيد' جسمٌ", "إذنْ 'زيد' بشرٌ").word, "رد")

    def test_questions(self):
        self.assertEqual(words(*LAW, "'سقراط' جسمٌ ؟", "'سقراط' ليسَ جسمً ؟", "'زيد' جسمٌ ؟"),
                         ["قبول", "قبول", "ہاں", "نہیں", "معلوم نہیں"])

    @needs_algebra
    def test_left_for_later(self):
        """جو لائبریری بھی حل نہ کرے اس پر نہ «رد» آتا ہے نہ «معلوم نہیں»، وجہ آتی ہے"""
        for lines in (["فرضٌ س³ = 8", "س ؟"], ["فرضٌ س³ = 8", "إذنْ س = 2"], ["ا³ = 8", "ا = 2 ؟"]):
            row = last(*lines)
            self.assertEqual((row.word, row.steps, row.errors), ("ابھی طے نہیں", (), ()))
            self.assertIn("اس سے بڑی قوت والی نہیں", row.notes[0])

    def test_role(self):
        self.assertEqual([row.role for row in rows("بشرٌ : جسمٌ + نطقٌ", "ا : 5", "'زيد' بشرٌ", "'زيد' جسمٌ ؟", "فرضٌ س بشرٌ",
                                                   "إذنْ س جسمٌ")], ["تعریف", "قیمت", "حکم", "سوال", "فرض", "نتیجہ"])
        self.assertEqual(last("بشرٌ جسمٌ").role, "")        # سطر پڑھی ہی نہیں گئی، قسم معلوم نہیں

    def test_every_word_of_the_kernel_has_a_colour(self):
        self.assertLessEqual({answer.value for answer in Answer}, set(COLOURS))


# ================================================================ دلیل اور وجہ


class Reasons(unittest.TestCase):
    def test_proof_has_lines_and_rules(self):
        row = last(*LAW, "إذنْ 'سقراط' جسمٌ")
        self.assertEqual(row.steps, (("'سقراط' بشر ہے", "سطر 2"),
                                     ("اگر 'سقراط' بشر ہے تو 'سقراط' جسم ہے", "سطر 1، قاعدہ 1"),
                                     ("'سقراط' جسم ہے", "قاعدہ 2، قدم 1 اور 2")))
        self.assertEqual((row.notes, row.errors), ((), ()))

    def test_brackets_in_a_step_are_kept(self):
        """نسبت خود بریکٹ میں آتی ہے، دلیل والے بریکٹ سے نہیں ملتی"""
        self.assertEqual(last("'زيد' (أبوٌ) 'حسن'", "'زيد' (أبوٌ) 'حسن' ؟").steps, (("'زيد' (أبو) 'حسن' ہے", "سطر 1"),))

    def test_refused_has_a_reason_once(self):
        row = last(*LAW, "إذنْ 'زيد' جسمٌ")
        self.assertEqual((row.steps, row.errors), ((), ()))
        self.assertIn("مثال: 'زيد' جسم نہیں، بشر نہیں", row.notes[0])
        for shown in (plain(report("\n".join((*LAW, "إذنْ 'زيد' جسمٌ")))), read(*LAW, "إذنْ 'زيد' جسمٌ").text):
            self.assertEqual(shown.count("ہو سکتا ہے کہ اوپر کی سب سطریں سچ ہوں"), 1)

    def test_refused_by_the_opposite(self):
        """الٹ ثابت ہو تو اس کے قدم آتے ہیں، اور صاف لکھا ہوتا ہے کہ یہ الٹ کی دلیل ہے"""
        lines = *LAW, "إذنْ 'سقراط' ليسَ جسمً"
        self.assertEqual(last(*lines).steps[-1][0], "'سقراط' جسم ہے")
        self.assertIn("الٹ کی دلیل، 3 قدم", read(*lines).text)
        self.assertNotIn("الٹ کی دلیل", read(*LAW, "إذنْ 'سقراط' جسمٌ").text)

    def test_question_stays_a_question(self):
        """«نہیں» کے نیچے بات حکم کی شکل میں آئے تو جواب الٹا سمجھا جائے گا"""
        self.assertEqual(last(*LAW, "'سقراط' ليسَ جسمً ؟").means, "کیا 'سقراط' جسم نہیں ہے؟")
        self.assertEqual(last(*LAW, "إذنْ 'سقراط' جسمٌ").means, "یعنی 'سقراط' جسم ہے")

    def test_figure(self):
        """چار شکلوں والی دلیل کے ساتھ شکل اور ضرب کا نام، قدموں سے پہلے، سادہ لکھائی اور صفحے دونوں میں"""
        lines = *LAW, "إذنْ 'سقراط' جسمٌ"
        name = "پہلی شکل، پہلی ضرب (صغریٰ سطر 2، کبریٰ سطر 1)"
        self.assertEqual((last(*lines).figure, last(*lines).notes), (name, ()))
        for shown in (plain(report("\n".join(lines))), read(*lines).text):
            self.assertEqual(shown.count(name), 1)
            self.assertLess(shown.index(name), shown.index("'سقراط' بشر ہے"))

    def test_no_figure(self):
        """جس جواب کی دلیل چار شکلوں میں سے نہیں، یا دلیل ہے ہی نہیں، وہاں نام نہیں آتا"""
        for lines in ((*LAW, "إذنْ 'زيد' جسمٌ"), ("'زيد' بشرٌ أوْ حجرٌ", "'زيد' ليسَ حجرً", "إذنْ 'زيد' بشرٌ"), ("2 + 3 = 5 ؟",), LAW):
            self.assertEqual(last(*lines).figure, "")
            self.assertNotIn("ضرب", plain(report("\n".join(lines))))

    def test_and_or(self):
        """پلان والی مثالیں"""
        row = last("'زيد' بشرٌ أوْ حجرٌ", "'زيد' ليسَ حجرً", "إذنْ 'زيد' بشرٌ")
        self.assertEqual((row.word, row.steps[0]), ("ثابت", ("'زيد' بشر ہے یا 'زيد' حجر ہے", "سطر 1")))
        self.assertEqual(words("'زيد' بشرٌ وَ كتبٌ", "'زيد' بشرٌ ؟", "'زيد' كتبٌ ؟"), ["قبول", "ہاں", "ہاں"])
        self.assertEqual(last("'زيد' بشرٌ أوْ حجرٌ", "'زيد' بشرٌ ؟").word, "معلوم نہیں")
        self.assertEqual(last("'زيد' بشرٌ وَ 'عمر' حجرٌ أوْ 'زيد' حجرٌ").word, ERROR)

    def test_end_of_proof(self):
        lines = "كللُ بشرٍ جسمٌ", "فرضٌ س بشرٌ", "إذنْ س جسمٌ"
        self.assertEqual(last(*lines).general, "ہر س: اگر س بشر ہے تو س جسم ہے")
        self.assertEqual(last(*LAW, "إذنْ 'سقراط' جسمٌ").general, "")
        self.assertIn("ثبوت ختم۔ اب ثابت ہے: ہر س", read(*lines).text)

    def test_note_on_an_accepted_line(self):
        row = last("'زيد' بشرٌ", "فرضٌ 'زيد' ليسَ بشرً")
        self.assertEqual(row.word, "قبول")
        self.assertIn("یہ غلطی نہیں", row.notes[0])


# ================================================================ قیمت


class Values(unittest.TestCase):
    def test_exact(self):
        row = last("2 + 3 × 4 ؟")
        self.assertEqual((row.word, row.value.text, row.value.approx), ("قیمت", "14", None))
        self.assertIn("سطر 1، سوال: قیمت\n  2 + 3 × 4 ؟\n  14\n  1. 2 + 3 × 4 = 14 (حساب)", plain(report("2 + 3 × 4 ؟")))
        self.assertNotIn("تقریباً", read("2 + 3 × 4 ؟").text)

    def test_about(self):
        """کسر پوری رہتی ہے، قریب کی قیمت ساتھ آتی ہے"""
        self.assertIn("  10/3، تقریباً 3.3333\n", plain(report("10 ÷ 3 ؟")))
        self.assertIn("10/3 تقریباً 3.3333", read("10 ÷ 3 ؟").text)
        self.assertEqual(plain(report("10 ÷ 3 ؟")).count("3.3333"), 1)

    def test_pi_and_places(self):
        self.assertIn("  10 × π، تقریباً 31.4159\n", plain(report("2 × π × 5 ؟")))
        self.assertIn("(4، 6)", read("(3، 4) + (1، 2) ؟").text)
        self.assertEqual(last("'ا' = (3، 4)", "'ا' ؟").value.text, "(3، 4)")

    def test_no_value(self):
        """قیمت لکھی ہی نہ ہو تو وجہ آتی ہے، قیمت نہیں"""
        row = last("ا + 1 ؟")
        self.assertEqual((row.word, row.role, row.means, row.value), ("معلوم نہیں", "سوال", "", None))
        self.assertIn("ا کی قیمت معلوم نہیں", row.notes[0])
        self.assertEqual(last("ا : 5", "ا + 1 ؟").value.text, "6")

    @needs_algebra
    def test_left_to_right(self):
        """−2 اور 10/3 صفحے پر الٹے نہ دکھیں۔ دو قیمتوں میں ہر ایک الگ، ورنہ «یا» کے دونوں طرف جگہ بدل جاتی ہے"""
        self.assertIn('<span class="value"><bdi dir="ltr">−2</bdi></span>', page(report("3 − 5 ؟")))
        made = page(report("فرضٌ س² = 2\nس ؟"))
        self.assertIn('<span class="value"><bdi dir="ltr">√2</bdi> یا <bdi dir="ltr">−√2</bdi></span>', made)
        self.assertIn('<small>تقریباً <bdi dir="ltr">1.4142</bdi> یا <bdi dir="ltr">−1.4142</bdi></small>', made)

    @needs_algebra
    def test_unknown(self):
        """«س ؟»: ایک قیمت، دو قیمتیں، یا کوئی عدد نہیں، اور ہر ایک کے ساتھ حل کے قدم"""
        for line, value in (("س + 3 = 7", "4"), ("س² = 9", "3 یا −3"), ("س + 1 = س", "کوئی عدد نہیں")):
            row = last(f"فرضٌ {line}", "س ؟")
            self.assertEqual((row.word, row.role, row.value.text, row.value.approx), ("قیمت", "سوال", value, None))
            self.assertIn(f"\n  {value}\n", plain(report(f"فرضٌ {line}\nس ؟")))
            self.assertIn(value, read(f"فرضٌ {line}", "س ؟").text)
        self.assertEqual(last("فرضٌ س + 3 = 7", "س ؟").steps, (
            ("س + 3 = 7", "سطر 1"), ("س = 7 − 3", "الجبرا: دونوں طرف سے 3 گھٹایا، قدم 1"), ("س = 4", "حساب، قدم 2")))
        self.assertIn("\n  √2 یا −√2، تقریباً 1.4142 یا −1.4142\n", plain(report("فرضٌ س² = 2\nس ؟")))
        self.assertIn('<bdi>کوئی عدد نہیں</bdi>', page(report("فرضٌ س + 1 = س\nس ؟")))

    def test_new_signs(self):
        self.assertEqual(words("7 > 3 ؟", "7 < 3 ؟", "5² = 25 ؟", "√25 = 5 ؟", "√25 = 6"), ["ہاں", "نہیں", "ہاں", "ہاں", ERROR])

    def test_sums_are_settled(self):
        self.assertEqual(words("2 + 3 = 5 ؟", "2 + 3 = 6 ؟", "2 + 3 = 5", "إذنْ 2 × 3 = 6"), ["ہاں", "نہیں", "قبول", "ثابت"])

    def test_wrong(self):
        self.assertEqual(words("2 + 3 = 6", "5 ÷ 0 ؟"), [ERROR, ERROR])
        self.assertEqual([row.value for row in rows("2 + 3 = 6", "5 ÷ 0 ؟", "2 + 3 = 5 ؟")], [None] * 3)
        self.assertIn("صفر", last("5 ÷ 0 ؟").errors[0])


# ================================================================ ایرر


class Errors(unittest.TestCase):
    def test_from_every_stage(self):
        for line, stage, part in (("كلّ بشرٍ جسمٌ", "Lexer", "تشدید"), ("بشرٌ جسمٌ", "Parser", "كللُ بشرٍ لکھیں"),
                                  ("بشرٌ : بشرٌ + نطقٌ", "Resolver", "بشر"), ("'سقراط' ليسَ بشرً", "Kernel", "سطر 1")):
            with self.subTest(stage):
                row = last("'سقراط' بشرٌ", line)
                self.assertEqual((row.line, row.word, bool(row.errors)), (2, ERROR, True))
                self.assertIn(part, row.errors[0])
        self.assertEqual(last("'سقراط' بشرٌ", "'سقراط' جسمٌ").errors, ())

    def test_line_number_is_not_repeated(self):
        """نمبر سطر کے ساتھ لکھا ہی ہوتا ہے"""
        self.assertTrue(last("بشرٌ جسمٌ").errors[0].startswith("ٹکڑا 1: «بشرٌ»"))
        self.assertTrue(last("'زيد'").errors[0].startswith("سطر کے آخر میں: "))
        self.assertTrue(last("'زيد' بشرٌ", "'زيد' ليسَ بشرً").errors[0].startswith("یہ حکم سطر 1 کے خلاف ہے"))

    def test_wrong_piece_is_underlined(self):
        self.assertEqual(read("كللُ بشرٍ جسمٌ", "   بشرٌ جسمٌ").under, ["بشرٌ"])
        self.assertEqual(read("گلٌ كلّ @").under, ["گلٌ", "كلّ", "@"])

    def test_whole_line_is_not_underlined(self):
        self.assertEqual(read("'زيد' بشرٌ", "'زيد' ليسَ بشرً").under, [])
        self.assertEqual(read("'زيد'", "'زيد' بشرٌ").under, [])

    def test_other_lines_go_on(self):
        self.assertEqual(words(LAW[0], "بشرٌ جسمٌ", LAW[1], "إذنْ 'سقراط' جسمٌ"), ["قبول", ERROR, "قبول", "ثابت"])


# ================================================================ سطریں، خلاصہ اور نام


class Whole(unittest.TestCase):
    def test_every_line_once_in_order(self):
        found = rows("", "'زيد' بشرٌ", "   ", "بشرٌ جسمٌ", "\u200f", "\t'زيد' بشرٌ ؟  ")
        self.assertEqual([(row.line, row.source) for row in found],
                         [(2, "'زيد' بشرٌ"), (4, "بشرٌ جسمٌ"), (6, "'زيد' بشرٌ ؟")])

    def test_empty(self):
        for source in ("", "\n\n", " \u200f \n"):
            self.assertEqual(report(source).rows, [])
            self.assertEqual(plain(report(source)), "کوئی سطر نہیں لکھی گئی۔")
            self.assertIn("کوئی سطر نہیں لکھی گئی۔", Reader(page(report(source))).text)

    def test_headline(self):
        def headline(*lines):
            return report("\n".join(lines)).headline()

        self.assertEqual(headline(*LAW), "کوئی ایرر نہیں۔")
        self.assertEqual(headline(*LAW, "'زيد' جسمٌ ؟"), "کوئی ایرر نہیں۔")       # «معلوم نہیں» غلطی نہیں
        self.assertEqual(headline("بشرٌ جسمٌ"), "سطر 1 ٹھیک نہیں۔")
        self.assertEqual(headline("بشرٌ جسمٌ", *LAW, "إذنْ 'سقراط' ليسَ جسمً"), "سطر 1 اور 4 ٹھیک نہیں۔")
        self.assertEqual(headline(*["بشرٌ جسمٌ"] * 8), "8 سطریں ٹھیک نہیں: 1، 2، 3، 4، 5، 6، اور 2 اور۔")

    def test_count(self):
        result = report("\n".join((*LAW, "إذنْ 'سقراط' جسمٌ", "بشرٌ جسمٌ")))
        self.assertEqual(result.count(), [("قبول", 2), ("ثابت", 1), (ERROR, 1)])
        self.assertIn("4 سطریں: 2 قبول، 1 ثابت، 1 ایرر", plain(result))
        self.assertIn("1 سطر: 1 قبول", plain(report("'زيد' بشرٌ")))

    def test_names(self):
        names = report("بشرٌ : جسمٌ + نطقٌ\n'زيد' (أبوٌ) 'عمر'").names
        self.assertIn("جسم: نوع، بنیادی لفظ", names)
        self.assertIn("بشر: نوع، تعریف سطر 1 میں (جسم، نطق سے)", names)
        self.assertNotIn("بشر: نوع، بنیادی لفظ", names)
        for shown in (plain(report("كللُ بشرٍ جسمٌ")), read("كللُ بشرٍ جسمٌ").text):
            self.assertIn("جسم: نوع، بنیادی لفظ", shown)

    def test_constant_with_equals(self):
        """«:» قیمت رکھتا ہے۔ صرف «=» لکھا ہو تو فہرست وہی سطر دکھاتی ہے، «قیمت نہیں رکھی» نہیں کہتی"""
        def names(*lines):
            return report("\n".join(lines)).names

        self.assertEqual(names("ا = 5", "ب = ا + 3", "ب = 8 ؟"), ["ا: کانسٹنٹ، سطر 1 میں ا = 5", "ب: کانسٹنٹ، سطر 2 میں ب = ا + 3"])
        self.assertEqual(names("ا : 5", "ا = 5"), ["ا: کانسٹنٹ، قیمت سطر 1 میں"])
        self.assertEqual(names("ا = 5 ؟"), ["ا: کانسٹنٹ، قیمت نہیں رکھی"])         # پوچھا ہے، کہا نہیں
        self.assertEqual(names("ا + 3 = 7"), ["ا: کانسٹنٹ، قیمت نہیں رکھی"])       # خود ا کے بارے میں کچھ نہیں لکھا


# ================================================================ صفحہ


class Page(unittest.TestCase):
    LINES = *LAW, "إذنْ 'سقراط' جسمٌ", "'سقراط' حجرٌ ؟", "بشرٌ جسمٌ", "إذنْ 'سقراط' ليسَ جسمً"

    def test_says_what_plain_says(self):
        result = report("\n".join(self.LINES))
        seen = Reader(page(result)).text
        for row in result.rows:
            for part in (row.word, row.role, row.means, row.figure, *row.notes, *row.errors, row.general, *(fact for fact, _ in row.steps),
                         *(why for _, why in row.steps)):
                self.assertIn(part, seen)
                self.assertIn(part, plain(result))

    def test_links_go_to_the_wrong_lines(self):
        seen = read(*self.LINES)
        self.assertEqual(seen.links, ["#line-5", "#line-6"])
        self.assertLessEqual({link[1:] for link in seen.links}, set(seen.ids))
        self.assertEqual(read(*LAW).links, [])

    def test_opens_without_internet(self):
        text = page(report("\n".join(self.LINES)))
        for outside in ("http", "url(", "@import", "<script", "<link", "<img"):
            self.assertNotIn(outside, text)
        self.assertIn('<html lang="ur" dir="rtl">', text)
        self.assertIn("width=device-width", text)

    def test_nothing_written_runs(self):
        """نام یا غلط سطر میں HTML ہو تو وہ لکھائی بن کر دکھتا ہے، چلتا نہیں"""
        lines = "'<script>alert(1)</script>' بشرٌ", "<b> & \"x\"", "'<i>' بشرٌ ؟"
        seen = read(*lines, title="<h2>نام & \"")
        self.assertFalse({"script", "i", "h2"} & set(seen.tags))
        for part in ("'<script>alert(1)</script>' بشرٌ", "'<i>' بشرٌ ؟", "<h2>نام & \""):
            self.assertIn(part, seen.text)
        self.assertEqual(rows(*lines)[1].word, ERROR)

    def test_proof_is_open(self):
        self.assertIn("<details open><summary>دلیل، 3 قدم</summary>", page(report("\n".join(self.LINES))))
        self.assertNotIn("<details open>", page(report("\n".join(LAW))))


# ================================================================ ساتوں مرحلے ایک ساتھ


class SevenStages(unittest.TestCase):
    """نمونے کی فائل میں ہر قسم کی سطر ہے"""

    @classmethod
    def setUpClass(cls):
        cls.result = report(SAMPLE.read_text(encoding="utf-8"))
        cls.row = {row.line: row for row in cls.result.rows}

    def test_every_line(self):
        self.assertEqual({line: row.word for line, row in self.row.items()}, {
            1: "قبول", 2: "قبول", 3: "قبول", 5: "قبول", 6: "ثابت", 8: "ہاں", 9: "نہیں", 10: "معلوم نہیں",
            12: "قبول", 13: "رد", 15: "قبول", 16: "ثابت", 17: "ثابت", 18: "ہاں", 20: "قیمت", 21: "قیمت", 22: "ہاں",
            24: ERROR, 25: ERROR, 27: "قبول", 28: "ہاں", 29: "قبول", 30: "قبول", 31: "ثابت"})
        self.assertEqual({line for line, row in self.row.items() if row.figure}, {16, 17, 18})
        self.assertEqual(self.result.headline(), "سطر 13، 24 اور 25 ٹھیک نہیں۔")

    def test_every_answer_has_its_reason(self):
        """ثابت، ہاں اور نہیں دلیل کے ساتھ، باقی جواب وجہ کے ساتھ، اور ایرر اپنی عبارت کے ساتھ"""
        for row in self.result.rows:
            with self.subTest(row.line):
                if row.word in ("ثابت", "ہاں", "نہیں"):
                    self.assertTrue(row.steps)
                elif row.word in ("رد", "معلوم نہیں"):
                    self.assertTrue(row.notes)
                elif row.word == ERROR:
                    self.assertTrue(row.errors)

    def test_page(self):
        """نمونے کا رکھا ہوا صفحہ وہی ہے جو کوڈ ابھی بناتا ہے"""
        made = SAMPLE.with_name("misal.output.html").read_text(encoding="utf-8")
        self.assertEqual(made, page(self.result, "misal"))
        self.assertEqual(Reader(made).under, ["بشرٌ"])


class FirstGoal(unittest.TestCase):
    """مقصد 1: سادہ ثبوت جانچ لے، غلط رد کرے، وجہ بتائے"""

    def test_accepts_a_simple_proof(self):
        row = last("كللُ بشرٍ جسمٌ", "فرضٌ س بشرٌ", "إذنْ س جسمٌ")
        self.assertEqual((row.word, len(row.steps)), ("ثابت", 3))

    def test_refuses_a_wrong_one(self):
        """نتیجہ الٹا کر دیا، یا بیچ کی بات چھوڑ دی"""
        self.assertEqual(last("كللُ بشرٍ جسمٌ", "فرضٌ س جسمٌ", "إذنْ س بشرٌ").word, "رد")
        self.assertEqual(last("كللُ بشرٍ حييٌ", "فرضٌ س بشرٌ", "إذنْ س جسمٌ").word, "رد")
        self.assertEqual(last("كللُ بشرٍ جسمٌ", "فرضٌ س بشرٌ", "إذنْ س ليسَ جسمً").word, "رد")

    def test_gives_the_reason(self):
        row = last("كللُ بشرٍ جسمٌ", "فرضٌ س جسمٌ", "إذنْ س بشرٌ")
        self.assertIn("مثال: س بشر نہیں، جسم ہے", row.notes[0])
        self.assertIn(row.notes[0], read("كللُ بشرٍ جسمٌ", "فرضٌ س جسمٌ", "إذنْ س بشرٌ").text)

    def test_sums_too(self):
        self.assertEqual(words("2 + 3 = 5", "2 + 3 = 6"), ["قبول", ERROR])


# ================================================================ فائل چلانا


class Running(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.folder = Path(folder.name)

    def run_main(self, *arguments, typed=()):
        out = io.StringIO()
        with patch.object(sys, "argv", ["output.py", *map(str, arguments)]), redirect_stdout(out), \
                patch("builtins.input", side_effect=[*typed, EOFError]):
            main()
        return out.getvalue()

    def refused(self, path):
        with self.assertRaises(SystemExit) as stop:
            self.run_main(path)
        return stop.exception.code

    def test_file(self):
        path = self.folder / "misal.txt"
        for mark in ("", "\ufeff"):                     # Windows کی فائل کے شروع میں چھپا ہوا نشان
            path.write_text(mark + "\n".join(LAW), encoding="utf-8")
            before = path.read_bytes()
            shown = self.run_main(path)
            made = self.folder / "misal.output.html"
            self.assertIn("سطر 1، حکم: قبول", shown)
            self.assertIn(str(made), shown)
            self.assertIn("كللُ بشرٍ جسمٌ", Reader(made.read_text(encoding="utf-8")).text)
            self.assertEqual(path.read_bytes(), before)
        self.assertEqual(len(list(self.folder.iterdir())), 2)       # دوبارہ چلانے پر وہی صفحہ

    def test_no_file(self):
        self.assertIn("نہیں ملی", self.refused(self.folder / "nahi.txt"))
        self.assertIn("نہیں کھلی", self.refused(self.folder))
        self.assertEqual(list(self.folder.iterdir()), [])

    def test_not_text(self):
        path = self.folder / "misal.docx"
        path.write_bytes("كللُ".encode("utf-16"))
        self.assertIn("سادہ عبارت کی فائل نہیں", self.refused(path))

    def test_page_cannot_be_written(self):
        """صفحہ نہ بنے تو بھی جواب آتا ہے"""
        path = self.folder / "misal.txt"
        path.write_text("'زيد' بشرٌ", encoding="utf-8")
        (self.folder / "misal.output.html").mkdir()
        shown = self.run_main(path)
        self.assertIn("سطر 1، حکم: قبول", shown)
        self.assertIn("صفحہ نہیں بنا", shown)

    def test_typed(self):
        shown = self.run_main(typed=[*LAW, "إذنْ 'سقراط' جسمٌ", "", "بشرٌ جسمٌ", "", ""])
        self.assertIn("سطر 3، نتیجہ: ثابت", shown)
        self.assertIn("سطر 1 ٹھیک نہیں۔", shown)
        self.assertNotIn("سطر", self.run_main(typed=[""]).replace("سطریں لکھیں۔ خالی سطر", "").replace("خالی سطر چھوڑیں", ""))


if __name__ == "__main__":
    unittest.main()
