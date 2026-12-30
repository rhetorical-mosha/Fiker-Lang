"""Parser کی جانچ: python3 -m unittest discover -s tests -p test_parser.py"""

import operator
import random
import unittest
from fractions import Fraction

from parser import (CONSTANTS, VARIABLES, And, Arithmetic, Assume, Claim, Compare, Constant, Equal, Every, If,
                    Individual, Is, Listed, Negative, Not, Number, Or, Pi, Place, Question, Relation,
                    RelationDefinition, Root, Therefore, ValueDefinition, ValueQuestion, Variable, Word,
                    WordDefinition, draw, parse)

HERE = Place("", 0, 0, 0)                 # جگہ برابری میں نہیں دیکھی جاتی


def w(letters, first="", second=""):
    return Word(letters, (first, second), HERE)


def ind(name):
    return Individual(name, HERE)


def num(digits):
    return Number(digits, HERE)


def let(letter):
    return (Constant if letter in CONSTANTS else Variable)(letter, HERE)


def read(text):
    lines, errors = parse(text)
    assert not errors, (text, [str(e) for e in errors])
    (line,) = lines
    return line


def said(text):
    """ایک عام حکم کا ڈھانچہ۔"""
    line = read(text)
    assert isinstance(line, Claim), line
    return line.statement


def problem(text):
    lines, errors = parse(text)
    assert not lines and len(errors) == 1, (text, lines, [str(e) for e in errors])
    return errors[0]


class Checks(unittest.TestCase):
    def wrong(self, text, piece, words):
        """غلطی اسی ٹکڑے پر آئے اور پیغام میں یہ الفاظ ہوں۔ piece صفر ہو تو سطر کے آخر میں۔"""
        error = problem(text)
        self.assertIn(words, error.message, text)
        if piece:
            self.assertEqual(error.piece, piece, (text, str(error)))
        else:
            self.assertEqual(error.text, "", (text, str(error)))


class Lines(Checks):
    """سطر کی چھ قسمیں"""

    def test_kinds(self):
        man = Is(let("س"), w("بشر"))
        self.assertEqual(read("س بشرٌ"), Claim(man, 1))
        self.assertEqual(read("فرضٌ س بشرٌ"), Assume(man, 1))
        self.assertEqual(read("إذنْ س بشرٌ"), Therefore(man, 1))
        self.assertEqual(read("س بشرٌ ؟"), Question(man, 1))
        self.assertIsInstance(read("بشرٌ : جسمٌ + نطقٌ"), WordDefinition)

    def test_question_only_after_claim(self):
        for text, piece in (("إذنْ س بشرٌ ؟", 4), ("فرضٌ س بشرٌ ؟", 4), ("بشرٌ : جسمٌ + نطقٌ ؟", 6)):
            self.wrong(text, piece, "صرف حکم یا حساب کے آخر میں")
        self.wrong("'سقراط' ؟ بشرٌ", 2, "صرف حکم یا حساب کے آخر میں")
        self.wrong("س بشرٌ ؟ ؟", 4, "صرف حکم یا حساب کے آخر میں")

    def test_only_at_start(self):
        self.wrong("س بشرٌ إذنْ", 3, "سطر کے شروع میں")
        self.wrong("س فرضٌ بشرٌ", 2, "سطر کے شروع میں")

    def test_line_numbers(self):
        lines, errors = parse("س بشرٌ\n\nبشرٌ جسمٌ\nص بشرٌ")
        self.assertEqual([l.line for l in lines], [1, 4])
        self.assertEqual([(e.line, e.piece) for e in errors], [(3, 1)])

    def test_lexer_error_reported_once(self):
        lines, errors = parse("كللُ گلبٍ جسمٌ\nس بشرٌ")
        self.assertEqual(len(lines), 1)
        self.assertEqual([e.line for e in errors], [1])
        self.assertIn("29", errors[0].message)

    def test_empty(self):
        self.assertEqual(parse(""), ([], []))
        self.assertEqual(parse("\n  \n"), ([], []))


class Statements(Checks):
    """حکم کی چھ قسمیں"""

    def test_every(self):
        self.assertEqual(said("كللُ بشرٍ جسمٌ"), Is(Every(w("بشر")), w("جسم")))
        self.wrong("بشرٌ جسمٌ", 1, "سے پہلے كللُ نہیں")
        self.wrong("كللُ 'سقراط' جسمٌ", 2, "نوع کا لفظ")
        self.wrong("كللُ", 0, "نوع کا لفظ")
        self.wrong("كللُ بشرٍ", 0, "حکم نہیں لکھا")

    def test_individual(self):
        self.assertEqual(said("'سقراط' بشرٌ"), Is(ind("سقراط"), w("بشر")))
        self.assertEqual(said("ا نقطٌ"), Is(let("ا"), w("نقط")))
        self.wrong("'سقراط'", 0, "حکم نہیں لکھا")
        self.wrong("'سقراط' بشرٌ جسمٌ", 3, "پوری ہو چکی")

    def test_not(self):
        self.assertEqual(said("'سقراط' ليسَ حجرً"), Is(ind("سقراط"), w("حجر"), denied=True))
        self.wrong("'سقراط' ليسَ ليسَ حجرً", 3, "دو نفی")
        self.wrong("ليسَ ليسَ س حجرً", 2, "دو نفی")
        self.wrong("'سقراط' حجرٌ ليسَ", 3, "حکم سے پہلے")

    def test_not_has_two_places(self):
        no_man = said("كللُ بشرٍ ليسَ كتبً")
        not_all = said("ليسَ كللُ بشرٍ كتبً")
        self.assertEqual(no_man, Is(Every(w("بشر")), w("كتب"), denied=True))
        self.assertEqual(not_all, Not(Is(Every(w("بشر")), w("كتب"))))
        self.assertEqual(said("ليسَ كللُ بشرٍ ليسَ كتبً"), Not(no_man))
        self.assertEqual(said("ليسَ س = 5"), Not(Equal(let("س"), num("5"))))
        self.wrong("س ليسَ = 5", 3, "سطر کے شروع میں")

    def test_if(self):
        a, b, c = (Is(let(x), w("بشر")) for x in "سصع")
        self.assertEqual(said("إنْ س بشرٌ فَ ص بشرٌ"), If(a, b))
        self.assertEqual(said("إنْ س بشرٌ فَ إنْ ص بشرٌ فَ ع بشرٌ"), If(a, If(b, c)))
        self.assertEqual(said("إنْ إنْ س بشرٌ فَ ص بشرٌ فَ ع بشرٌ"), If(If(a, b), c))
        self.assertEqual(said("ليسَ إنْ س بشرٌ فَ ص بشرٌ"), Not(If(a, b)))
        self.wrong("إنْ س بشرٌ", 0, "فَ نہیں آیا")
        self.wrong("إنْ س بشرٌ ص بشرٌ", 4, "فَ نہیں آیا")
        self.wrong("إنْ س بشرٌ فَ", 0, "ادھوری")
        self.wrong("فَ س بشرٌ", 1, "إنْ والی شرط نہیں")
        self.wrong("س بشرٌ فَ ص بشرٌ", 3, "إنْ والی شرط نہیں")

    def test_relation(self):
        father = w("ءبو")
        self.assertEqual(said("'زيد' (أبوٌ) 'عمر'"), Relation(father, (ind("زيد"), ind("عمر"))))
        self.assertEqual(said("'زيد' ليسَ (أبوً) 'عمر'"),
                         Relation(father, (ind("زيد"), ind("عمر")), denied=True))
        self.assertEqual(said("س (وسطٌ) ص ، ع"), Relation(w("وسط"), (let("س"), let("ص"), let("ع"))))
        self.assertEqual(said("كللُ بشرٍ (حبب\u064C) كللُ كتبٍ"),
                         Relation(w("حبب"), (Every(w("بشر")), Every(w("كتب")))))
        self.wrong("'زيد' 'عمر'", 2, "نسبت نہیں لکھی")
        self.wrong("(أبوٌ) 'زيد' 'عمر'", 2, "پہلا فریق نہیں")
        self.wrong("'زيد' (أبوٌ)", 0, "دوسرا فریق")
        self.wrong("'زيد' () 'عمر'", 3, "تین حرف والا لفظ")
        self.wrong("'زيد' (أبوٌ 'عمر'", 4, "بریکٹ بند نہیں")
        self.wrong("'زيد' (أبوٌ جسمٌ) 'عمر'", 4, "ایک ہی لفظ")
        self.wrong("س (وسطٌ) ص ع", 6, "پوری ہو چکی")
        self.wrong("س ، ص (وسطٌ) ع", 2, "دوسرے فریق کے بعد")

    def test_equal(self):
        self.assertEqual(said("س = 5"), Equal(let("س"), num("5")))
        self.assertEqual(said("'زيد' = 'عمر'"), Equal(ind("زيد"), ind("عمر")))
        self.wrong("س = ص = 5", 4, "ایک ہی =")
        self.wrong("س =", 0, "ادھوری")
        self.wrong("كللُ بشرٍ = 5", 3, "كلل نہیں آتا")
        self.wrong("5 = كللُ بشرٍ", 3, "برابری میں نہیں")
        self.wrong("س = بشرٌ", 3, "برابری میں عدد")
        self.wrong("بشرٌ = جسمٌ + نطقٌ", 1, "تعریف کے لیے :")


class AndOr(Checks):
    """وَ اور أوْ"""

    A, B, C = (Is(let(letter), w(word)) for letter, word in zip("سصع", ("بشر", "حجر", "جسم")))

    def test_two_statements(self):
        self.assertEqual(said("س بشرٌ وَ ص حجرٌ"), And((self.A, self.B)))
        self.assertEqual(said("س بشرٌ أوْ ص حجرٌ"), Or((self.A, self.B)))
        self.assertEqual(said("س (كبرٌ) ص أوْ س = ص"),
                         Or((Relation(w("كبر"), (let("س"), let("ص"))), Equal(let("س"), let("ص")))))

    def test_more_than_two(self):
        self.assertEqual(said("س بشرٌ وَ ص حجرٌ وَ ع جسمٌ"), And((self.A, self.B, self.C)))
        self.assertEqual(said("س بشرٌ أوْ ص حجرٌ أوْ ع جسمٌ"), Or((self.A, self.B, self.C)))

    def test_every_line(self):
        """حکم، فرض، نتیجہ، سوال، اور نسبت کی تعریف کا مطلب"""
        both = And((self.A, self.B))
        self.assertEqual(read("فرضٌ س بشرٌ وَ ص حجرٌ"), Assume(both, 1))
        self.assertEqual(read("إذنْ س بشرٌ وَ ص حجرٌ"), Therefore(both, 1))
        self.assertEqual(read("س بشرٌ وَ ص حجرٌ ؟"), Question(both, 1))
        self.assertEqual(read("س (رأسٌ) ص : س بشرٌ وَ ص حجرٌ").meaning, both)

    def test_inside_condition(self):
        self.assertEqual(said("إنْ س بشرٌ وَ ص حجرٌ فَ ع جسمٌ"), If(And((self.A, self.B)), self.C))
        self.assertEqual(said("إنْ س بشرٌ فَ ص حجرٌ أوْ ع جسمٌ"), If(self.A, Or((self.B, self.C))))
        self.assertEqual(said("ليسَ إنْ س بشرٌ فَ ص حجرٌ وَ ع جسمٌ"), Not(If(self.A, And((self.B, self.C)))))

    def test_no_condition_after(self):
        for text, piece in (("س بشرٌ وَ إنْ ص حجرٌ فَ ع جسمٌ", 4), ("س بشرٌ أوْ ليسَ إنْ ص حجرٌ فَ ع جسمٌ", 5)):
            self.wrong(text, piece, "کے بعد شرط نہیں آتی")

    def test_no_mixing(self):
        self.wrong("س بشرٌ وَ ص حجرٌ أوْ ع جسمٌ", 6, "یا وَ آتا ہے یا أوْ")
        self.wrong("س بشرٌ أوْ حجرٌ وَ جسمٌ", 5, "یا وَ آتا ہے یا أوْ")
        self.assertEqual(said("إنْ س بشرٌ وَ ص حجرٌ فَ س بشرٌ أوْ ع جسمٌ"), If(And((self.A, self.B)), Or((self.A, self.C))))

    def test_not_is_for_one_part(self):
        """شروع کا ليسَ صرف اپنے حصے کی نفی کرتا ہے"""
        self.assertEqual(said("ليسَ س بشرً وَ ص حجرٌ"), And((Not(self.A), self.B)))
        self.assertEqual(said("س بشرٌ أوْ ليسَ ص حجرً"), Or((self.A, Not(self.B))))
        self.wrong("س بشرٌ وَ ليسَ ليسَ ص حجرً", 5, "دو نفی")

    def test_same_subject(self):
        """مختصر لکھائی: اکیلا لفظ اسی چیز کا حکم ہے"""
        zaid = lambda word, denied=False: Is(ind("زيد"), w(word), denied)
        self.assertEqual(said("'زيد' بشرٌ أوْ حجرٌ"), Or((zaid("بشر"), zaid("حجر"))))
        self.assertEqual(said("'زيد' بشرٌ وَ ليسَ حجرً"), And((zaid("بشر"), zaid("حجر", True))))
        self.assertEqual(said("'زيد' بشرٌ وَ كتبٌ وَ 'عمر' بشرٌ وَ حجرٌ"),
                         And((zaid("بشر"), zaid("كتب"), Is(ind("عمر"), w("بشر")), Is(ind("عمر"), w("حجر")))))

    def test_same_subject_must_be_known(self):
        self.wrong("'زيد' (كبرٌ) 'عمر' وَ بشرٌ", 7, "پچھلا حصہ نسبت ہے")
        self.wrong("ا = 5 أوْ بشرٌ", 5, "پچھلا حصہ برابری ہے")
        self.wrong("ليسَ س بشرً أوْ حجرٌ", 5, "پچھلا حصہ ليسَ سے شروع ہوا ہے")

    def test_not_is_repeated(self):
        """ليسَ اگلے لفظ تک خود نہیں جاتا، زبر بھول کی نشانی ہے"""
        self.wrong("'زيد' ليسَ بشرً وَ حجرً", 5, "ليسَ حجرً لکھیں، نہیں ہے تو حجرٌ")
        self.assertEqual(said("'زيد' ليسَ بشرً وَ حجرٌ"), And((Is(ind("زيد"), w("بشر"), True), Is(ind("زيد"), w("حجر")))))

    def test_every(self):
        """كللُ کے ساتھ: وَ دو پورے حکم بناتا ہے، أوْ میں «ہر» ایک ہی رہتا ہے"""
        number, even, odd = Every(w("عدد")), w("زوج"), w("فرد")
        two = Is(number, even), Is(number, odd)
        self.assertEqual(said("كللُ عددٍ زوجٌ وَ فردٌ"), And(two))
        self.assertEqual(said("كللُ عددٍ زوجٌ أوْ فردٌ"), Or(two, number))
        self.assertEqual(said("كللُ عددٍ زوجٌ أوْ كللُ عددٍ فردٌ"), Or(two))
        self.assertEqual(said("كللُ عددٍ زوجٌ أوْ ليسَ فردً"), Or((two[0], Is(number, odd, True)), number))
        self.wrong("كللُ عددٍ زوجٌ وَ عددٍ فردٌ", 5, "كللُ")

    def test_place(self):
        for text, piece in (("وَ س بشرٌ", 1), ("س وَ ص بشرٌ", 2), ("س بشرٌ وَ وَ ص حجرٌ", 4)):
            self.wrong(text, piece, "دو حکموں کے بیچ میں")
        self.wrong("س بشرٌ أوْ", 0, "")
        self.wrong("بشرٌ : جسمٌ وَ نطقٌ", 4, "جنس اور فصل + سے جڑتے ہیں")

    def test_drawn(self):
        for text, part in (("س بشرٌ وَ ص حجرٌ", "سب سچ ہیں (وَ)"), ("كللُ عددٍ زوجٌ أوْ ليسَ فردً", "کم از کم ایک سچ ہے (أوْ)")):
            self.assertIn(part, draw(read(text)))


class Sums(Checks):
    """حساب کی ترتیب"""

    def test_order(self):
        s, two, three = let("س"), num("2"), num("3")
        self.assertEqual(said("س + 2 × 3 = 8").left, Arithmetic("+", s, Arithmetic("×", two, three)))
        self.assertEqual(said("(س + 2) × 3 = 8").left, Arithmetic("×", Arithmetic("+", s, two), three))
        self.assertEqual(said("س − 2 − 3 = 8").left, Arithmetic("−", Arithmetic("−", s, two), three))
        self.assertEqual(said("س = −3").right, Negative(three))
        self.assertEqual(said("2 × −3 = س").left, Arithmetic("×", two, Negative(three)))

    def test_bracket_is_relation_or_group(self):
        self.assertEqual(said("س + 1 (كبرٌ) (ص + 2)"),
                         Relation(w("كبر"), (Arithmetic("+", let("س"), num("1")),
                                             Arithmetic("+", let("ص"), num("2")))))

    def test_wrong(self):
        self.wrong("2 س = 4", 2, "ضرب ہو تو ×")
        self.wrong("2 (س) = 4", 3, "ضرب ہو تو")
        self.wrong("س + = 4", 3, "ادھوری")
        self.wrong("س +", 0, "ادھوری")
        self.wrong("+ س = 4", 1, "ادھوری")
        self.wrong("(س + 2 = 4", 5, "بریکٹ بند نہیں")
        self.wrong("() = 4", 2, "ادھوری")
        self.wrong("س = (2 + 3", 0, "بریکٹ بند نہیں")
        self.wrong("س + 2) = 4", 4, "بریکٹ کھلا نہیں")
        self.wrong("س + بشرٌ = 4", 3, "لفظ ہے")
        self.wrong("2 + كللُ بشرٍ = 4", 3, "حساب میں نہیں")

    def test_same_value_as_python(self):
        """بے ترتیب حساب Python کے جواب سے ملایا جاتا ہے۔"""
        work = {"+": operator.add, "−": operator.sub, "×": operator.mul, "÷": operator.truediv,
                "^": lambda base, times: base ** int(times)}

        def value(node):
            if isinstance(node, Number):
                return Fraction(node.digits)
            if isinstance(node, Negative):
                return -value(node.value)
            return work[node.sign](value(node.left), value(node.right))

        def make(depth):
            if depth == 0 or rng.random() < 0.2:
                return str(rng.randint(1, 9))
            kind = rng.random()
            if kind < 0.15:
                return "−" + make(0)
            if kind < 0.35:
                return "(" + make(depth - 1) + ")" + rng.choice(("", "", "²", "^2", "³"))
            if kind < 0.45:
                return make(0) + rng.choice("²³")
            return make(depth - 1) + f" {rng.choice('+−×÷')} " + make(depth - 1)

        rng, compared = random.Random(1), 0
        for _ in range(3000):
            text = make(4)
            python = text.replace("−", "-").replace("×", "*").replace("÷", "/")
            python = python.replace("^2", "²").replace("²", "**two").replace("³", "**three")
            python = "".join(f"F({c})" if c.isdigit() else c for c in python)
            try:
                expected = eval(python, {"F": Fraction, "two": 2, "three": 3})
            except ZeroDivisionError:
                continue
            self.assertEqual(value(said(text + " = 1").left), expected, text)
            compared += 1
        self.assertGreater(compared, 2500)


class Values(Checks):
    """قیمت کا سوال: پوری سطر ایک حساب، پھر ؟"""

    def test_right(self):
        two, three = num("2"), num("3")
        self.assertEqual(read("2 + 3 ؟"), ValueQuestion(Arithmetic("+", two, three), 1))
        self.assertEqual(read("(ا + 2) × 3 ؟"),
                         ValueQuestion(Arithmetic("×", Arithmetic("+", let("ا"), two), three), 1))
        self.assertEqual(read("ا ؟"), ValueQuestion(let("ا"), 1))
        self.assertEqual(read("−3 ؟"), ValueQuestion(Negative(three), 1))
        self.assertEqual(draw(read("2 + 3 ؟")), "قیمت کا سوال\n  +\n    2\n    3")

    def test_claim_is_still_a_question(self):
        self.assertIsInstance(read("2 + 3 = 5 ؟"), Question)
        self.assertIsInstance(read("2 + 3 (كبرٌ) 4 ؟"), Question)
        self.assertIsInstance(read("(2 + 3) نقطٌ ؟"), Question)

    def test_named_size(self):
        """نام کے پیچھے ناپ ہو سکتا ہے، اس لیے وہ ہر حساب میں آتا ہے۔ ناپ لکھا ہے یا نہیں، یہ Evaluator دیکھے گا۔"""
        name = ind("موٹائي")
        self.assertEqual(read("√'موٹائی' ؟"), ValueQuestion(Root(name), 1))
        self.assertEqual(read("2 ÷ 'موٹائی' ؟"), ValueQuestion(Arithmetic("÷", num("2"), name), 1))
        self.assertEqual(read("'موٹائی'² ؟"), ValueQuestion(Arithmetic("^", name, num("2")), 1))
        self.assertEqual(said("'موٹائی' < 30"), Compare("<", name, num("30")))
        self.wrong("√(3، 4) ؟", 2, "فہرست شروع ہوتی ہے، یہاں صرف عدد اور نام")

    def test_unknown(self):
        """نامعلوم کی قیمت بھی پوچھی جا سکتی ہے۔ اوپر مساوات ہے یا نہیں، یہ Evaluator دیکھے گا۔"""
        self.assertEqual(read("س ؟"), ValueQuestion(let("س"), 1))
        self.assertEqual(read("2 × س ؟"), ValueQuestion(Arithmetic("×", num("2"), let("س")), 1))

    def test_wrong(self):
        self.wrong("؟", 1, "حکم یا حساب کے آخر میں")
        self.wrong("2 + 3", 0, "حکم نہیں لکھا")         # ؟ کے بغیر
        self.wrong("2 + 3 ؟ ؟", 4, "حکم یا حساب کے آخر میں")
        self.wrong("2 + ؟", 3, "حکم یا حساب کے آخر میں")
        self.wrong("(2 + 3 ؟", 5, "بریکٹ بند نہیں")
        self.wrong("كللُ بشرٍ ؟", 3, "حکم یا حساب کے آخر میں")
        self.wrong("فرضٌ 2 + 3 ؟", 5, "حکم یا حساب کے آخر میں")
        self.wrong("إذنْ 2 + 3 ؟", 5, "حکم یا حساب کے آخر میں")
        self.wrong("ليسَ 2 + 3 ؟", 5, "حکم یا حساب کے آخر میں")


PI = Pi(HERE)


def lst(*parts):
    return Listed(parts, HERE)


class PiAndLists(Checks):
    """π اور (3، 4)"""

    def test_pi(self):
        self.assertEqual(said("س = π"), Equal(let("س"), PI))
        self.assertEqual(said("س = 2 × π"), Equal(let("س"), Arithmetic("×", num("2"), PI)))
        self.assertEqual(read("π² ÷ −π ؟").value, Arithmetic("÷", Arithmetic("^", PI, num("2")), Negative(PI)))
        self.assertEqual(read("√π ؟").value, Root(PI))

    def test_pi_wrong(self):
        self.wrong("2 π ؟", 2, "×")                             # ضرب کا نشان لازم ہے
        self.wrong("π : 3", 2, "نام کے فوراً بعد")

    def test_list(self):
        self.assertEqual(said("'ا' = (3، 4)"), Equal(ind("ا"), lst(num("3"), num("4"))))
        self.assertEqual(read("(3، 4، 5) ؟").value, lst(*map(num, "345")))
        self.assertEqual(read("(ا + 1، −2) ؟").value, lst(Arithmetic("+", let("ا"), num("1")), Negative(num("2"))))
        self.assertEqual(said("'ج' (خططٌ) ((0، 0)، (1، 0))").sides[1], lst(lst(num("0"), num("0")), lst(num("1"), num("0"))))
        self.assertEqual(said("'ج' (خططٌ) ('ا'، 'ب'، 3)").sides[1], lst(ind("ا"), ind("ب"), num("3")))

        self.assertEqual(read("ا : (3، 4)").value, lst(num("3"), num("4")))

    def test_one_thing_is_a_bracket(self):
        """کوما نہ ہو تو یہ پہلے جیسا بریکٹ ہے"""
        self.assertEqual(read("(3) ؟").value, num("3"))
        self.assertEqual(read("((3، 4)) ؟").value, lst(num("3"), num("4")))

    def test_side_comma_stays(self):
        """نسبت کے فریقوں کا کوما فہرست نہیں بناتا"""
        self.assertEqual(said("'خ' (ثقبٌ) (110، 110)، 22").sides, (ind("خ"), lst(num("110"), num("110")), num("22")))

    def test_sums(self):
        self.assertEqual(said("'ب' = 'ا' + (2، 1)"), Equal(ind("ب"), Arithmetic("+", ind("ا"), lst(num("2"), num("1")))))
        self.assertEqual(read("2 × 'ب' − (1، 1) ؟").value,
                         Arithmetic("−", Arithmetic("×", num("2"), ind("ب")), lst(num("1"), num("1"))))
        self.assertEqual(read("−'ا' ؟").value, Negative(ind("ا")))
        self.assertEqual(read("'ا' ؟").value, ind("ا"))          # جگہ لکھی ہے یا نہیں، یہ Evaluator دیکھے گا

    def test_list_wrong(self):
        self.wrong("(3، 4 ؟", 5, "بریکٹ بند نہیں")
        self.wrong("(3، ) ؟", 4, "اگلی چیز نہیں")
        self.wrong("(، 3) ؟", 2, "")
        self.wrong("√(3، 4) ؟", 2, "فہرست شروع ہوتی ہے")
        self.wrong("5 ÷ (3، 4) ؟", 3, "فہرست شروع ہوتی ہے")
        self.wrong("(3، 4)² ؟", 1, "فہرست شروع ہوتی ہے")
        self.wrong("(3، 4) < 5", 1, "فہرست شروع ہوتی ہے")
        self.wrong("(3، بشرٌ) ؟", 4, "")


class PowersAndRoots(Checks):
    """قوت اور جذر"""

    def test_power(self):
        square = Arithmetic("^", num("5"), num("2"))
        for text in ("5² = 1", "5^2 = 1", "5 ^ 2 = 1", "5^02 = 1"):
            self.assertEqual(said(text).left, square, text)
        self.assertEqual(said("س¹² = 1").left, Arithmetic("^", let("س"), num("12")))
        self.assertEqual(said("−5² = 1").left, Negative(square))                              # منفی بعد میں
        self.assertEqual(said("(−5)² = 1").left, Arithmetic("^", Negative(num("5")), num("2")))
        self.assertEqual(said("2 × 5² = 1").left, Arithmetic("×", num("2"), square))
        self.assertEqual(said("(5²)³ = 1").left, Arithmetic("^", square, num("3")))
        self.assertEqual(draw(read("5² ؟")), "قیمت کا سوال\n  قوت\n    5\n    2")

    def test_wrong_power(self):
        for text, piece in {"2^0 = 1": 3, "2⁰ = 1": 2, "2^س = 1": 3, "2^2.5 = 1": 3, "2^−1 = 1": 3, "2^(3) = 1": 3}.items():
            self.wrong(text, piece, "1 یا اس سے بڑا لکھا ہوا پورا عدد")
        self.wrong("2 = 2^", 0, "قوت ادھوری")
        self.wrong("س²^3 = 1", 3, "سے پہلے بھی قوت ہے")
        self.wrong("² = 4", 1, "بات ادھوری ہے")
        self.wrong("كللُ بشرٍ² جسمٌ", 3, "قوت عدد، حرف یا بریکٹ کے ساتھ")

    def test_root(self):
        self.assertEqual(said("√25 = 5"), Equal(Root(num("25")), num("5")))
        self.assertEqual(said("√(9 + 16) = 5").left, Root(Arithmetic("+", num("9"), num("16"))))
        self.assertEqual(said("√√16 = 2").left, Root(Root(num("16"))))
        self.assertEqual(said("2 × √س = 1").left, Arithmetic("×", num("2"), Root(let("س"))))
        self.assertEqual(said("−√4 = 1").left, Negative(Root(num("4"))))
        self.assertEqual(said("(√4)² = 4").left, Arithmetic("^", Root(num("4")), num("2")))
        self.assertEqual(draw(read("√25 ؟")), "قیمت کا سوال\n  جذر\n    25")

    def test_wrong_root(self):
        self.wrong("√4² = 4", 3, "√(4²) یا (√4)²")
        self.wrong("√−4 = 2", 2, "بریکٹ لگائیں")
        self.wrong("2 = √", 0, "√ کے بعد عدد")
        self.wrong("√ = 5", 2, "بات ادھوری")
        self.wrong("2 √3 = 5", 2, "× لکھیں")


class Comparing(Checks):
    """چھوٹا اور بڑا"""

    def test_right(self):
        self.assertEqual(said("3 < 5"), Compare("<", num("3"), num("5")))
        self.assertEqual(said("5 > 3"), Compare(">", num("5"), num("3")))
        self.assertEqual(said("س + 1 > 2 × س"),
                         Compare(">", Arithmetic("+", let("س"), num("1")), Arithmetic("×", num("2"), let("س"))))
        self.assertEqual(said("ليسَ 5 < 3"), Not(Compare("<", num("5"), num("3"))))
        self.assertEqual(said("1 < س وَ س < 5"),
                         And((Compare("<", num("1"), let("س")), Compare("<", let("س"), num("5")))))
        self.assertEqual(said("إنْ س > 3 فَ س > 2"), If(Compare(">", let("س"), num("3")), Compare(">", let("س"), num("2"))))
        self.assertIsInstance(read("5 > 3 ؟"), Question)
        self.assertEqual(read("س (صغرٌ) ص : س < ص").meaning, Compare("<", let("س"), let("ص")))
        self.assertEqual(draw(read("5 > 3")), "حکم\n  بڑا ہے (>)\n    5\n    3")
        self.assertEqual(draw(read("3 < 5")), "حکم\n  چھوٹا ہے (<)\n    3\n    5")

    def test_one_sign(self):
        self.wrong("1 < س < 5", 4, "وَ سے جوڑیں")
        self.wrong("1 < س = 5", 4, "وَ سے جوڑیں")
        self.wrong("1 = س < 5", 4, "وَ سے جوڑیں")
        self.wrong("س <= 5", 3, "س < 5 أوْ س = 5")
        self.wrong("س => 5", 3, "س > 5 أوْ س = 5")

    def test_numbers_only(self):
        self.wrong("كللُ بشرٍ < 5", 3, "صرف عددوں میں")
        self.wrong("5 > كللُ بشرٍ", 3, "صرف عددوں میں")
        self.wrong("5 > بشرٌ", 3, "صرف عددوں میں")

    def test_elsewhere(self):
        self.wrong("ا ليسَ < 5", 3, "ليسَ سطر کے شروع میں")
        self.wrong("< 5", 1, "بات ادھوری")
        self.wrong("5 <", 0, "بات ادھوری")
        self.wrong("5 < 6 7", 4, "پوری ہو چکی")
        self.wrong("س > 0 وَ بشرٌ", 5, "چھوٹے بڑے کی بات ہے")
        self.wrong("'زيد' بشرٌ < 5", 3, "دو عددوں یا حساب کے بیچ میں")


class Definitions(Checks):
    """تعریف کی تین قسمیں"""

    def test_word(self):
        self.assertEqual(read("بشرٌ : جسمٌ + نطقٌ"),
                         WordDefinition(w("بشر"), w("جسم"), (w("نطق"),), 1))
        self.assertEqual(read("بشرٌ : جسمٌ + حسسٌ + نطقٌ").differences, (w("حسس"), w("نطق")))
        self.wrong("بشرٌ : جسمٌ", 0, "فصل بھی چاہیے")
        self.wrong("بشرٌ :", 0, "ادھوری")
        self.wrong(": جسمٌ + نطقٌ", 1, "نام نہیں لکھا")
        self.wrong("بشرٌ جسمٌ : نطقٌ", 2, "ایک ہی لفظ")
        self.wrong("بشرٌ : جسمٌ نطقٌ", 4, "پہلے + نہیں")
        self.wrong("بشرٌ : 5", 3, "جنس یا فصل")
        self.wrong("كللُ بشرٍ : جسمٌ + نطقٌ", 1, "تعریف میں نہیں آتا")
        self.wrong("'سقراط' : بشرٌ + نطقٌ", 1, "فرد کی تعریف نہیں")
        self.wrong("إذنْ بشرٌ : جسمٌ + نطقٌ", 2, "الگ سطر")
        self.wrong("بشرٌ : جسمٌ : نطقٌ", 4, "ایک ہی بار")

    def test_relation(self):
        s, c = let("س"), let("ص")
        self.assertEqual(read("س (صغرٌ) ص : ص (كبرٌ) س"),
                         RelationDefinition(w("صغر"), (s, c), Relation(w("كبر"), (c, s)), 1))
        self.wrong("ا (صغرٌ) ب : ب (كبرٌ) ا", 1, "ویری ایبل لکھیں")
        self.wrong("س (صغرٌ) 'زيد' : 'زيد' (كبرٌ) س", 5, "ویری ایبل لکھیں")
        self.wrong("س (صغرٌ) س : س (كبرٌ) س", 5, "دو بار")
        self.wrong("س ليسَ (صغرً) ص : ص (كبرٌ) س", 1, "نئی نسبت")
        self.wrong("س بشرٌ : س جسمٌ", 1, "نئی نسبت")
        self.wrong("س (صغرٌ) ص :", 0, "ادھوری")

    def test_value(self):
        self.assertEqual(read("ا : 5"), ValueDefinition(let("ا"), num("5"), 1))
        self.assertEqual(read("ب : ا × 2").value, Arithmetic("×", let("ا"), num("2")))
        self.wrong("س : 5", 1, "ویری ایبل ہے")
        self.wrong("ا : س + 2", 3, "نامعلوم")
        self.wrong("ا : 'زيد'", 3, "فرد ہے")
        self.wrong("5 : 5", 1, "عدد کی تعریف")
        self.wrong("ا :", 0, "ادھوری")


class Letters(Checks):
    def test_groups(self):
        for letter in "ابجده":
            self.assertEqual(said(f"{letter} = 1").left, Constant(letter, HERE))
        for letter in "سصعشضغ":
            self.assertEqual(said(f"{letter} = 1").left, Variable(letter, HERE))
        self.assertEqual(said("ہ = 1").left, let("ه"))

    def test_free_letters(self):
        free = set("ءبتثجحخدذرزسشصضطظعغقكلمنهيا") - set(CONSTANTS + VARIABLES)
        self.assertEqual(len(free), 16)
        for letter in free - {"ء"}:
            self.wrong(f"{letter} = 1", 1, "خالی رکھا گیا")
        self.wrong("أ = 1", 1, "ہمزہ ہے")


class Endings(Checks):
    def test_after_every(self):
        self.wrong("كللُ بشرٌ جسمٌ", 2, "تنوین زیر آتی ہے: بشرٍ")
        self.wrong("كللُ بشرً جسمٌ", 2, "تنوین زیر آتی ہے: بشرٍ")

    def test_after_not(self):
        self.wrong("'سقراط' ليسَ حجرٌ", 3, "تنوین زبر آتی ہے: حجرً")
        self.wrong("ليسَ كللُ بشرٍ كتبٌ", 4, "تنوین زبر آتی ہے: كتبً")
        self.wrong("'زيد' ليسَ (أبوٌ) 'عمر'", 4, "تنوین زبر آتی ہے: أبوً")

    def test_elsewhere(self):
        self.wrong("'سقراط' حجرً", 2, "تنوین پیش آتی ہے: حجرٌ")
        self.wrong("كللُ بشرٍ جسمٍ", 3, "تنوین پیش آتی ہے: جسمٌ")
        self.wrong("'زيد' (أبوٍ) 'عمر'", 3, "تنوین پیش آتی ہے: أبوٌ")
        self.wrong("بشرً : جسمٌ + نطقٌ", 1, "تنوین پیش آتی ہے: بشرٌ")
        self.wrong("بشرٌ : جسمٌ + نطقٍ", 5, "تنوین پیش آتی ہے: نطقٌ")
        self.wrong("'سقراط' بشرْ", 2, "تنوین پیش آتی ہے: بشرٌ")

    def test_joined_word(self):
        self.wrong("'سقراط' بشرُ", 2, "یہاں بشرٌ لکھیں")
        self.wrong("كللُ بشرِ جسمٌ", 2, "یہاں بشرٍ لکھیں")
        self.wrong("كتبُ 'زيد'", 1, "مقصد 9")

    def test_every_itself(self):
        for mark in "\u064C\u0650\u064E":
            self.wrong(f"كلل{mark} بشرٍ جسمٌ", 1, "ہمیشہ كللُ")

    def test_names(self):
        for name in ("'زيد'", "'زيدٌ'", "'زيدُ'"):
            self.assertEqual(said(f"{name} بشرٌ").subject, ind("زيد"))
        self.assertEqual(said("سٌ بشرٌ").subject, let("س"))
        self.wrong("'زيدً' بشرٌ", 1, "نام پر پیش")
        self.wrong("سٍ بشرٌ", 1, "نام پر پیش")

    def test_inner_marks_kept(self):
        self.assertEqual(said("س كَتِبٌ").kind, w("كتب", "\u064E", "\u0650"))
        self.assertNotEqual(said("س كَتِبٌ").kind, said("س كِتَبٌ").kind)


class Everything(unittest.TestCase):
    """بے ترتیب جملے"""

    WORDS = "بشر جسم نطق حجر كتب كبر باب".split()

    def test_built_sentences_come_back(self):
        """ڈھانچہ پہلے بنتا ہے، پھر اس کا جملہ لکھ کر پڑھا جاتا ہے، دونوں ایک ہونے چاہییں۔"""
        rng = random.Random(2)

        def name():
            letter = rng.choice(CONSTANTS + VARIABLES)
            return rng.choice([("'زيد'", ind("زيد")), ("'M8'", ind("M8")), (letter, let(letter))])

        def side():
            if rng.random() < 0.4:
                k = rng.choice(self.WORDS)
                return f"كللُ {k}ٍ", Every(w(k))
            return name()

        def number(depth):
            if depth == 0 or rng.random() < 0.3:
                d, letter = str(rng.randint(0, 99)), rng.choice(CONSTANTS + VARIABLES)
                return rng.choice([(d, num(d)), (letter, let(letter))])
            (lt, ln), (rt, rn) = number(depth - 1), number(depth - 1)
            sign = rng.choice("+−×÷")
            return f"({lt}) {sign} ({rt})", Arithmetic(sign, ln, rn)

        def simple(outer):
            denied = rng.random() < 0.3
            end = "ً" if denied or outer else "ٌ"
            middle, k = " ليسَ " if denied else " ", rng.choice(self.WORDS)
            kind = rng.randrange(3)
            if kind == 0:
                t, n = side()
                return f"{t}{middle}{k}{end}", Is(n, w(k), denied)
            if kind == 1:
                sides = [side() for _ in range(rng.randint(2, 4))]
                rest = " ، ".join(t for t, _ in sides[1:])
                return (f"{sides[0][0]}{middle}({k}{end}) {rest}",
                        Relation(w(k), tuple(n for _, n in sides), denied))
            (lt, ln), (rt, rn) = number(2), number(2)
            return f"{lt} = {rt}", Equal(ln, rn)

        def several():
            """وَ یا أوْ سے جڑے ہوئے حصے، ہر حصہ پورا یا مختصر"""
            sign, kind = rng.choice((("وَ", And), ("أوْ", Or)))
            text, node = simple(False)
            nodes, texts = [node], [text]
            for _ in range(rng.randint(1, 3)):
                if isinstance(nodes[-1], Is) and not isinstance(nodes[-1].subject, Every) and rng.random() < 0.5:
                    denied, k = rng.random() < 0.3, rng.choice(self.WORDS)
                    texts.append(f"ليسَ {k}ً" if denied else f"{k}ٌ")
                    nodes.append(Is(nodes[-1].subject, w(k), denied))
                else:
                    outer = rng.random() < 0.2
                    text, node = simple(outer)
                    texts.append(f"ليسَ {text}" if outer else text)
                    nodes.append(Not(node) if outer else node)
            return f" {sign} ".join(texts), kind(tuple(nodes))

        def statement(depth):
            kind = rng.random()
            if kind > 0.8:
                return several()
            if depth and kind < 0.35:
                (ct, cn), (rt, rn) = statement(depth - 1), statement(depth - 1)
                text, node = f"إنْ {ct} فَ {rt}", If(cn, rn)
                return (f"ليسَ {text}", Not(node)) if rng.random() < 0.2 else (text, node)
            if kind < 0.5:
                t, n = simple(True)
                return f"ليسَ {t}", Not(n)
            return simple(False)

        for _ in range(5000):
            text, node = statement(3)
            before, after, line = rng.choice([("", "", Claim), ("فرضٌ ", "", Assume),
                                              ("إذنْ ", "", Therefore), ("", " ؟", Question)])
            result = read(before + text + after)
            self.assertEqual(result, line(node, 1), text)
            draw(result)

    def test_never_breaks(self):
        """بے ترتیب ٹکڑے: یا ڈھانچہ بنے یا ایک صاف غلطی آئے، پروگرام بند نہ ہو۔"""
        rng = random.Random(3)
        pieces = ("كللُ ليسَ إنْ فَ إذنْ فرضٌ وَ أوْ بشرٌ بشرٍ بشرً بشرُ جسمٌ 'زيد' س ص ا ن أ 5 3.5 "
                  "= : + − × ÷ ( ) ، ؟").split()
        good = 0
        for _ in range(60000):
            text = " ".join(rng.choice(pieces) for _ in range(rng.randint(1, 8)))
            lines, errors = parse(text)
            self.assertEqual(len(lines) + len(errors), 1, text)
            if lines:
                draw(lines[0])
                good += 1
            else:
                self.assertTrue(str(errors[0]))
        self.assertGreater(good, 100)

    def test_value_or_question(self):
        """بے ترتیب حساب کے بعد ؟ قیمت کا سوال ہے، اور وہی حساب = کے ساتھ عام سوال۔"""
        rng = random.Random(4)

        def make(depth):
            if depth == 0 or rng.random() < 0.3:
                return rng.choice([str(rng.randint(0, 99)), rng.choice(CONSTANTS)])
            return f"({make(depth - 1)}) {rng.choice('+−×÷')} {make(depth - 1)}"

        for _ in range(1000):
            text = make(3)
            left = said(text + " = 1").left
            self.assertEqual(read(text + " ؟"), ValueQuestion(left, 1), text)
            self.assertEqual(read(text + " = 1 ؟"), Question(Equal(left, num("1")), 1), text)

    def test_too_deep(self):
        lines, errors = parse("س = " + "(" * 20000 + "1" + ")" * 20000 + "\nس بشرٌ")
        self.assertEqual(len(lines), 1)
        self.assertIn("بہت زیادہ", errors[0].message)

    def test_direction_marks_ignored(self):
        self.assertEqual(said("\u200Fكللُ بشرٍ جسمٌ\u200F"), said("كللُ بشرٍ جسمٌ"))
        self.assertEqual(problem("\u200Fكللُ بشرٌ\u200F جسمٌ\u200F").text, "بشرٌ")


if __name__ == "__main__":
    unittest.main()
