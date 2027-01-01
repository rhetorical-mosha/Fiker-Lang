"""Lexer کی جانچ: python3 -m unittest discover -s tests -p test_lexer.py"""

import itertools
import random
import unicodedata
import unittest

from lexer import (ALIF, LETTERS, MARKS, PESH, SAKIN, TANWIN, TANWIN_PESH, TANWIN_ZABAR,
                   TANWIN_ZER, ZABAR, ZER, Kind, tokenize)

K = Kind


def read(line):
    """ایک درست سطر کے ٹوکن (قسم، قدر)، آخر کے دو ٹوکن چھوڑ کر۔"""
    tokens, errors = tokenize(line)
    assert not errors, [str(e) for e in errors]
    assert [t.kind for t in tokens[-2:]] == [K.END_LINE, K.END_FILE]
    return [(t.kind, t.value) for t in tokens[:-2]]


def one(text):
    (token,) = read(text)
    return token


def problem(text):
    tokens, errors = tokenize(text)
    assert len(errors) == 1, (text, [str(e) for e in errors], tokens)
    return errors[0].message


class Sentences(unittest.TestCase):
    """پلان کی فائل والی مثالیں"""

    def test_every(self):
        self.assertEqual(read("كللُ بشرٍ جسمٌ"),
                         [(K.KEYWORD, "EVERY"), (K.WORD, "بشر"), (K.WORD, "جسم")])
        tokens, _ = tokenize("كللُ بشرٍ جسمٌ")
        self.assertEqual([t.last_mark for t in tokens[:3]], [PESH, TANWIN_ZER, TANWIN_PESH])

    def test_if_then(self):
        self.assertEqual(read("إنْ 'سقراط' بشرٌ فَ 'سقراط' جسمٌ"),
                         [(K.KEYWORD, "IF"), (K.INDIVIDUAL, "سقراط"), (K.WORD, "بشر"),
                          (K.KEYWORD, "THEN"), (K.INDIVIDUAL, "سقراط"), (K.WORD, "جسم")])

    def test_question(self):
        self.assertEqual(read("'سقراط' جسمٌ ؟"),
                         [(K.INDIVIDUAL, "سقراط"), (K.WORD, "جسم"), (K.SYMBOL, "QUESTION")])

    def test_definition(self):
        self.assertEqual(read("بشرٌ : جسمٌ + نطقٌ"),
                         [(K.WORD, "بشر"), (K.SYMBOL, "DEFINE"), (K.WORD, "جسم"),
                          (K.SYMBOL, "PLUS"), (K.WORD, "نطق")])

    def test_no(self):
        self.assertEqual(read("لا شيءَ بشرٍ حجرٌ"),
                         [(K.KEYWORD, "NOT"), (K.KEYWORD, "THING"), (K.WORD, "بشر"), (K.WORD, "حجر")])

    def test_some_and_some_not(self):
        self.assertEqual(read("بعضُ حييٍ بشرٌ"), [(K.KEYWORD, "SOME"), (K.WORD, "حيي"), (K.WORD, "بشر")])
        self.assertEqual(read("بعضُ حييٍ لا بشرٌ"),
                         [(K.KEYWORD, "SOME"), (K.WORD, "حيي"), (K.KEYWORD, "NOT"), (K.WORD, "بشر")])

    def test_not_one(self):
        self.assertEqual(read("'زيد' لا حجرٌ"), [(K.INDIVIDUAL, "زيد"), (K.KEYWORD, "NOT"), (K.WORD, "حجر")])
        self.assertEqual(read("إنْ 'زيد' لا طلبٌ فَ 'زيد' رسبٌ"),
                         [(K.KEYWORD, "IF"), (K.INDIVIDUAL, "زيد"), (K.KEYWORD, "NOT"), (K.WORD, "طلب"),
                          (K.KEYWORD, "THEN"), (K.INDIVIDUAL, "زيد"), (K.WORD, "رسب")])
        self.assertEqual(read("لا س = 5")[0], (K.KEYWORD, "NOT"))

    def test_not_equals(self):
        self.assertEqual(read("س ≠ 5"), [(K.LETTER, "س"), (K.SYMBOL, "NOT_EQUALS"), (K.NUMBER, "5")])
        self.assertEqual(read("س≠5"), read("س ≠ 5"))

    def test_multiply_definition(self):
        self.assertEqual(read("بشرٌ : حييٌ × نطقٌ"),
                         [(K.WORD, "بشر"), (K.SYMBOL, "DEFINE"), (K.WORD, "حيي"),
                          (K.SYMBOL, "TIMES"), (K.WORD, "نطق")])

    def test_relation(self):
        self.assertEqual(read("كتبٌ (ملكٌ) 'زيد'"),
                         [(K.WORD, "كتب"), (K.SYMBOL, "LEFT_PAREN"), (K.WORD, "ملك"),
                          (K.SYMBOL, "RIGHT_PAREN"), (K.INDIVIDUAL, "زيد")])

    def test_arithmetic(self):
        self.assertEqual(read("س + 2 = 5"),
                         [(K.LETTER, "س"), (K.SYMBOL, "PLUS"), (K.NUMBER, "2"),
                          (K.SYMBOL, "EQUALS"), (K.NUMBER, "5")])

    def test_no_spaces_around_symbols(self):
        self.assertEqual(read("س+2=5"), read("س + 2 = 5"))
        self.assertEqual(read("كتبٌ(ملكٌ)'زيد'"), read("كتبٌ (ملكٌ) 'زيد'"))


class LettersAndWords(unittest.TestCase):
    def test_29_letters(self):
        self.assertEqual(len(LETTERS), 29)

    def test_every_allowed_word_and_nothing_else(self):
        """تین حرف کی ہر ممکن لکھائی: 24,389 مادے، ہر ایک کے اندر کے سب اعراب۔"""
        good = with_inner_marks = 0
        for a, b, c in itertools.product(sorted(LETTERS), repeat=3):
            for m1, m2 in itertools.product(("", ZABAR, ZER, PESH), ("", ZABAR, ZER, PESH, SAKIN)):
                if (a == ALIF and m1) or (b == ALIF and m2):
                    continue
                tokens, errors = tokenize(a + m1 + b + m2 + c + TANWIN_PESH)
                allowed = c != ALIF and not (a == ALIF and b == ALIF)
                if errors and allowed:
                    # صرف مقرر آخری اعراب والا إذنْ اور ہٹایا گیا ليسَ
                    self.assertIn(a + b + c, ("ليس", "ءذن"))
                    self.assertIn("خاص لفظ" if a + b + c == "ءذن" else "لا لکھیں", errors[0].message)
                else:
                    self.assertEqual(not errors, allowed, a + m1 + b + m2 + c)
                if allowed:
                    good += 1
                    with_inner_marks += bool((m1 or a == ALIF) and (m2 or b == ALIF))
        self.assertEqual(with_inner_marks, 268_912)     # پلان میں لکھی گنتی

    def test_longer_words(self):
        for text, letters in {"تباينُ": "تباين", "ممكنٌ": "ممكن", "دائمٌ": "داءم", "ضروريٌ": "ضروري",
                              "تساويُ": "تساوي", "كاتبٌ": "كاتب", "فَرسخٌ": "فرسخ", "وَالدٌ": "والد"}.items():
            self.assertEqual(one(text), (K.WORD, letters), text)
        # حد: «فَ» عام لفظ سے جڑ جائے تو لمبا لفظ بن جاتا ہے، یہ تعارف والا مرحلہ پکڑے گا
        self.assertEqual(one("فَبشرٌ"), (K.WORD, "فبشر"))

    def test_same_letter_from_other_keyboards(self):
        self.assertEqual(one("کتبٌ"), one("كتبٌ"))
        self.assertEqual(one("یدنٌ"), one("يدنٌ"))
        self.assertEqual(one("ہجرٌ"), one("هجرٌ"))
        self.assertEqual(one("سنةٌ"), (K.WORD, "سنت"))
        self.assertEqual(one("رأسٌ"), (K.WORD, "رءس"))
        self.assertEqual(one("آبٌ"), (K.WORD, "ءاب"))
        self.assertEqual(one("آبٌ"), one("\u0627\u0653بٌ"))

    def test_invisible_characters(self):
        self.assertEqual(read("\ufeff\u200fكللُ\u200e بش\u200cرٍ جسمٌ\u202c"), read("كللُ بشرٍ جسمٌ"))
        self.assertEqual(read("كللُ \u200f بشرٍ جسمٌ"), read("كللُ بشرٍ جسمٌ"))

    def test_inner_marks_are_kept(self):
        kateb, _ = tokenize("كَتِبٌ")
        kitab, _ = tokenize("كِتَبٌ")
        self.assertEqual(kateb[0].value, kitab[0].value)
        self.assertEqual(kateb[0].marks, (ZABAR, ZER, TANWIN_PESH))
        self.assertEqual(kitab[0].marks, (ZER, ZABAR, TANWIN_PESH))


class Keywords(unittest.TestCase):
    def test_all(self):
        for text, name in {"كللُ": "EVERY", "كللَ": "EVERY", "كُلْلِ": "EVERY", "لا": "NOT", "لَا": "NOT",
                           "بعضُ": "SOME", "بعضِ": "SOME", "بَعْضُ": "SOME", "بعضٌ": "SOME",
                           "شيءٌ": "THING", "شيءَ": "THING", "شَيْءٍ": "THING", "شیءَ": "THING",
                           "إنْ": "IF", "إِنْ": "IF", "فَ": "THEN", "إذنْ": "THEREFORE", "إِذَنْ": "THEREFORE",
                           "فرضٌ": "ASSUME", "وَ": "AND", "أوْ": "OR", "أَوْ": "OR"}.items():
            self.assertEqual(one(text), (K.KEYWORD, name), text)

    def test_look_alikes_are_words(self):
        self.assertEqual(one("أذنٌ"), (K.WORD, "ءذن"))      # کان، لہٰذا نہیں
        self.assertEqual(one("فَرَضٍ"), (K.WORD, "فرض"))
        self.assertEqual(one("فرسٌ"), (K.WORD, "فرس"))      # گھوڑا، «تو» اور رس نہیں
        self.assertEqual(one("وردٌ"), (K.WORD, "ورد"))
        self.assertEqual(one("إنْنَ"), (K.WORD, "ءنن"))
        self.assertEqual(one("بَعَضٌ"), (K.WORD, "بعض"))
        self.assertEqual(one("لَيِسٌ"), (K.WORD, "ليس"))
        self.assertEqual(one("ل"), (K.LETTER, "ل"))

    def test_removed_not(self):
        for text in ("ليسَ", "لَيْسَ", "ليسُ", "ليسٌ", "ليس"):
            self.assertIn("لا لکھیں", problem(text), text)

    def test_fixed_ending(self):
        self.assertIn("فَ", problem("ف"))
        self.assertIn("وَ", problem("و"))
        self.assertIn("إنْ", problem("إن"))
        for word in ("كلل", "بعض", "شيء"):
            self.assertIn("آخری", problem(word))

    def test_not_wrong(self):
        for text in ("لاَ", "لاً"):
            self.assertIn("الف پر اعراب", problem(text), text)
        self.assertIn("2 حرف", problem("لِا"))

    def test_joined(self):
        for text in ("فَلا", "وَلا", "فَبعضُ", "وَكللُ", "فَشيءَ"):
            self.assertIn("الگ لکھیں", problem(text), text)
        self.assertIn("لا الگ لکھیں", problem("لاشيءَ"))


class NamesNumbersSymbols(unittest.TestCase):
    def test_names(self):
        self.assertEqual(one("'M8'"), (K.INDIVIDUAL, "M8"))
        self.assertEqual(one("'گلگت'"), (K.INDIVIDUAL, "گلگت"))
        self.assertEqual(one("‘زيد’"), (K.INDIVIDUAL, "زيد"))
        self.assertEqual(one("'زید'"), one("'زيد'"))
        self.assertEqual(one("'زيدٌ'"), one("'زيدٍ'"))
        self.assertNotEqual(one("'عُمر'"), one("'عمر'"))
        self.assertEqual(one("'عبد الله'"), (K.INDIVIDUAL, "عبد الله"))

    def test_numbers(self):
        for text in ("25", "۲۵", "٢٥"):
            self.assertEqual(one(text), (K.NUMBER, "25"))
        for text in ("3.14", "۳.۱۴", "٣٫١٤"):
            self.assertEqual(one(text), (K.NUMBER, "3.14"))

    def test_symbols(self):
        for text, name in {"=": "EQUALS", ":": "DEFINE", "+": "PLUS", "−": "MINUS", "-": "MINUS",
                           "×": "TIMES", "*": "TIMES", "÷": "DIVIDE", "/": "DIVIDE", "(": "LEFT_PAREN",
                           ")": "RIGHT_PAREN", "،": "COMMA", ",": "COMMA", "؟": "QUESTION", "?": "QUESTION",
                           "<": "LESS", ">": "MORE", "^": "POWER", "√": "ROOT", "π": "PI"}.items():
            self.assertEqual(one(text), (K.SYMBOL, name))

    def test_pi(self):
        """π حرف نہیں، نشان ہے: عدد یا لفظ سے جڑ جائے تو بھی الگ ٹکڑا رہتا ہے"""
        tokens, errors = tokenize("2 × π 2π π² سπ")
        self.assertEqual([(t.kind, t.value) for t in tokens if t.text],
                         [(K.NUMBER, "2"), (K.SYMBOL, "TIMES"), (K.SYMBOL, "PI"), (K.NUMBER, "2"), (K.SYMBOL, "PI"),
                          (K.SYMBOL, "PI"), (K.POWER, "2"), (K.LETTER, "س"), (K.SYMBOL, "PI")])
        self.assertEqual(errors, [])

    def test_powers(self):
        for text, value in {"²": "2", "³": "3", "¹²": "12", "¹⁰⁰": "100", "⁰": "0"}.items():
            self.assertEqual(one(text), (K.POWER, value))
        tokens, errors = tokenize("5² س³ 5^2")                 # قوت عدد اور حرف کے ساتھ جڑی ہو تو بھی الگ ٹکڑا ہے
        self.assertEqual([(t.kind, t.value) for t in tokens if t.text],
                         [(K.NUMBER, "5"), (K.POWER, "2"), (K.LETTER, "س"), (K.POWER, "3"),
                          (K.NUMBER, "5"), (K.SYMBOL, "POWER"), (K.NUMBER, "2")])
        self.assertEqual(errors, [])


class Errors(unittest.TestCase):
    def test_messages(self):
        for text, part in {
            "گلبٌ": "29 حرفوں", "Aبٌ": "29 حرفوں", "كلُّ": "تشدید", "بشـرٌ": "کشیدہ", "منْ": "2 حرف",
            "عصا": "آخر میں الف", "باَبٌ": "الف پر اعراب", "بشر": "آخری حرف پر اعراب نہیں", "بشٌرٌ": "تنوین اندر",
            "حجرًا": "آخر میں الف", "حجراً": "الف پر اعراب", "هدى": "ي لکھیں", "بْشرٌ": "پہلا حرف ساکن",
            "بَِشرٌ": "دو اعراب", "إَبلٌ": "دو اعراب", "ااسٌ": "ایک سے زیادہ الف",
            "شئ": "2 حرف", "ٌ": "پہلے کوئی حرف نہیں", "'سقراط": "نام بند نہیں", "''": "نام خالی", "' '": "نام خالی",
            "3.1.4": "ایک ہی نقطہ", "3.": "نقطے کے بعد", "≤": "أوْ سے لکھیں", "≥": "أوْ سے لکھیں",
            '"': "' '", "۔": "سطر پر ختم", "@": "شامل نہیں", "45°": "زاویہ سادہ عدد ہے",
        }.items():
            self.assertIn(part, problem(text), text)

    def test_place_and_recovery(self):
        tokens, errors = tokenize("كللُ بشرٍ جسمٌ\n\nكللُ منْ جسمٌ عصا\nبشرٌ")
        self.assertEqual([(e.line, e.piece, e.text) for e in errors], [(3, 2, "منْ"), (3, 4, "عصا")])
        self.assertEqual(sum(t.kind is K.END_LINE for t in tokens), 3)
        self.assertEqual(tokens[-2].line, 4)
        line = "كللُ منْ جسمٌ عصا"
        for e in errors:
            self.assertTrue(line[e.column - 1:].startswith(e.text))

    def test_empty(self):
        for text in ("", "\n\n", "   \n"):
            tokens, errors = tokenize(text)
            self.assertEqual(([t.kind for t in tokens], errors), ([K.END_FILE], []))


class RandomText(unittest.TestCase):
    """بے ترتیب عبارت پر Lexer نہ رکے، نہ کچھ چپکے سے چھوڑے۔"""

    def test_nothing_is_lost(self):
        rng = random.Random(1)
        pool = sorted(LETTERS) + sorted(MARKS) * 3 + list("کیہأإآةىپگAz0159۲٣.٫'’=:+-*/(),،؟?<>²¹^√≤≠۔\"\u0651\u0640\u0670\u200f  \n\t")
        for _ in range(60_000):
            text = "".join(rng.choices(pool, k=rng.randint(0, 14)))
            tokens, errors = tokenize(text)
            self.assertIs(tokens[-1].kind, K.END_FILE)
            pieces = sorted([(t.line, t.column, t.text) for t in tokens if t.text]
                            + [(e.line, e.column, e.text) for e in errors])
            # ٹوکن اور غلطیاں ملا کر پوری عبارت واپس بننی چاہیے، صرف خالی جگہ کم ہو
            joined = "".join(p[2] for p in pieces).replace("\u200f", "")
            wanted = unicodedata.normalize("NFC", text).replace("\u200f", "")
            strip = lambda s: "".join(s.split())
            self.assertEqual(strip(joined), strip(wanted), repr(text))


if __name__ == "__main__":
    unittest.main()
