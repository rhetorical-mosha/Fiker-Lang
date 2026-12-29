"""فکر لینگ کا Parser

Lexer کے ٹوکنوں سے ہر سطر کا ڈھانچہ (درخت) بناتا ہے اور جملے کی ترتیب جانچتا ہے۔
لفظ کی تعریف ڈھونڈنا Resolver کا کام ہے، اور بات کا سچ ہونا Kernel کا۔

    python3 parser.py            خود سطریں لکھ کر آزمائیں
    python3 parser.py فائل.txt   پوری فائل پڑھیں

lexer.py اسی فولڈر میں ہو، یا ساتھ والے lexer نام کے فولڈر میں۔
"""

import sys
from dataclasses import dataclass, field
from pathlib import Path

for _name in ("lexer", "Lexer"):
    sys.path.append(str(Path(__file__).resolve().parent.parent / _name))

from lexer import (HAMZA, INVISIBLE, MARK_NAMES, MARKS, PESH, TANWIN, TANWIN_PESH, TANWIN_ZABAR,
                   TANWIN_ZER, ZABAR, ZER, Kind, LexError, tokenize)

# ---------------------------------------------------------------- حروف کے گروہ

CONSTANTS = "ابجده"            # قیمت ایک بار طے ہوتی ہے
VARIABLES = "سصعشضغ"           # کوئی بھی، یا نامعلوم

# ---------------------------------------------------------------- لفظ کی حالت

# ہر حالت میں آخری حرف پر کون سی تنوین آتی ہے
TANWIN_OF = {PESH: TANWIN_PESH, ZER: TANWIN_ZER, ZABAR: TANWIN_ZABAR}
WHERE = {PESH: "یہاں", ZER: "كللُ کے بعد", ZABAR: "ليسَ کے ساتھ"}

# ---------------------------------------------------------------- ڈھانچے کے حصے


@dataclass(frozen=True)
class Place:
    """کوئی حصہ کہاں لکھا گیا تھا، تاکہ اگلے مرحلے بھی غلطی کی جگہ بتا سکیں۔"""
    text: str
    line: int
    column: int
    piece: int


def _place():
    return field(compare=False, repr=False)     # ایک ہی لفظ دو جگہ ہو تو برابر مانا جائے


@dataclass(frozen=True)
class Word:
    """تین حرف کا لفظ: نوع، جنس، فصل یا نسبت کا نام۔"""
    letters: str
    marks: tuple                                # پہلے دو حرفوں کا اعراب
    place: Place = _place()


@dataclass(frozen=True)
class Individual:
    name: str
    place: Place = _place()


@dataclass(frozen=True)
class Constant:
    letter: str
    place: Place = _place()


@dataclass(frozen=True)
class Variable:
    letter: str
    place: Place = _place()


@dataclass(frozen=True)
class Number:
    digits: str
    place: Place = _place()


@dataclass(frozen=True)
class Pi:
    """π، دائرے کے گھیرے اور قطر کی نسبت"""
    place: Place = _place()


@dataclass(frozen=True)
class Listed:
    """(3، 4)، بریکٹ میں کوما والی فہرست، ایک ہی چیز۔ عددوں کی ہو تو جگہ یا سمت ہے، فہرستوں کی ہو تو کونے۔"""
    parts: tuple                                # دو یا زیادہ
    place: Place = _place()


@dataclass(frozen=True)
class Every:
    """كللُ بشرٍ"""
    kind: Word


@dataclass(frozen=True)
class Negative:
    """−3"""
    value: object


@dataclass(frozen=True)
class Arithmetic:
    """دو چیزوں کا حساب، sign ان میں سے ایک ہے: + − × ÷ ^۔ قوت میں right ہمیشہ لکھا ہوا پورا عدد ہے۔"""
    sign: str
    left: object
    right: object


@dataclass(frozen=True)
class Root:
    """√25"""
    value: object


# حکم


@dataclass(frozen=True)
class Is:
    """'سقراط' بشرٌ"""
    subject: object
    kind: Word
    denied: bool = False                        # ليسَ درمیان میں تھا


@dataclass(frozen=True)
class Relation:
    """'زيد' (أبوٌ) 'عمر'"""
    name: Word
    sides: tuple                                # دو یا زیادہ فریق
    denied: bool = False


@dataclass(frozen=True)
class Equal:
    left: object
    right: object


@dataclass(frozen=True)
class Compare:
    """3 < 5 یا 5 > 3"""
    sign: str                                   # < یا >
    left: object
    right: object


@dataclass(frozen=True)
class If:
    condition: object
    result: object


@dataclass(frozen=True)
class Not:
    """ليسَ شروع میں تھا، پوری بات کی نفی"""
    statement: object


@dataclass(frozen=True)
class And:
    """'زيد' بشرٌ وَ 'زيد' كتبٌ، سب حصے سچ ہیں"""
    parts: tuple                                # دو یا زیادہ حکم


@dataclass(frozen=True)
class Or:
    """'زيد' بشرٌ أوْ 'زيد' حجرٌ، کم از کم ایک حصہ سچ ہے، سب بھی ہو سکتے ہیں"""
    parts: tuple
    every: Every = None                         # كللُ عددٍ زوجٌ أوْ فردٌ میں كللُ عددٍ: «ہر» ایک ہی بار لگتا ہے


# سطر


@dataclass(frozen=True)
class WordDefinition:
    word: Word
    genus: Word
    differences: tuple
    line: int


@dataclass(frozen=True)
class RelationDefinition:
    name: Word
    sides: tuple
    meaning: object
    line: int


@dataclass(frozen=True)
class ValueDefinition:
    constant: Constant
    value: object
    line: int


@dataclass(frozen=True)
class Claim:
    statement: object
    line: int


@dataclass(frozen=True)
class Assume:
    statement: object
    line: int


@dataclass(frozen=True)
class Therefore:
    statement: object
    line: int


@dataclass(frozen=True)
class Question:
    statement: object
    line: int


@dataclass(frozen=True)
class ValueQuestion:
    """2 + 3 ؟ یا س ؟ یعنی قیمت پوچھی گئی، حکم نہیں ہے۔"""
    value: object
    line: int


# ---------------------------------------------------------------- غلطی


@dataclass(frozen=True)
class ParseError(LexError):
    """Lexer کی غلطی جیسی ہی، صرف سطر کے آخر والی غلطی الگ لکھی جاتی ہے۔"""

    def __str__(self):
        if not self.text:
            return f"سطر {self.line} کے آخر میں: {self.message}"
        return super().__str__()


class _Stop(Exception):
    """سطر میں غلطی ملی، Parser اسے لکھ کر اگلی سطر پر چلا جاتا ہے۔"""


# ---------------------------------------------------------------- ایک سطر


SIGNS = {"PLUS": "+", "MINUS": "−", "TIMES": "×", "DIVIDE": "÷"}
COMPARES = {"LESS": "<", "MORE": ">"}


def _clean(text):
    return "".join(c for c in text if c not in INVISIBLE)


def _with_mark(text, mark):
    """لفظ کا آخری اعراب بدل کر، جیسے بشرٌ سے بشرٍ۔ mark خالی ہو تو اعراب ہٹ جاتا ہے۔"""
    return (text[:-1] if text[-1] in MARKS else text) + mark


class LineParser:
    """ایک سطر کے ٹوکن پڑھتا ہے۔ آخری ٹوکن ہمیشہ «سطر ختم» ہوتا ہے۔"""

    def __init__(self, tokens):
        self.tokens = tokens
        self.at = 0

    # ٹوکن دیکھنا اور لینا

    @property
    def token(self):
        return self.tokens[self.at]

    def sees(self, value):
        return self.token.kind in (Kind.KEYWORD, Kind.SYMBOL) and self.token.value == value

    def accept(self, value):
        """یہی ٹوکن ہو تو آگے بڑھتا ہے۔"""
        if self.sees(value):
            self.at += 1
            return True
        return False

    def place(self):
        t = self.token
        return Place(_clean(t.text), t.line, t.column, self.at + 1)

    def fail(self, message, place=None):
        p = place or self.place()
        raise _Stop(ParseError(message, p.text, p.line, p.column, p.piece))

    # سطر کی قسم

    def read(self):
        line = self.token.line
        if self.accept("ASSUME"):
            result = Assume(self.statement(), line)
        elif self.accept("THEREFORE"):
            result = Therefore(self.statement(), line)
        elif any(t.kind is Kind.SYMBOL and t.value == "DEFINE" for t in self.tokens):
            result = self.definition(line)
        elif self.asks_value():
            result = self.value_question(line)
        else:
            statement = self.statement()
            result = (Question if self.accept("QUESTION") else Claim)(statement, line)
        if self.token.kind is not Kind.END_LINE:
            self.unexpected()
        return result

    # قیمت کا سوال

    def asks_value(self):
        """پوری سطر ایک حساب اور اس کے بعد ؟ ہے۔ آزما کر دیکھتا ہے، پھر سطر کے شروع میں لوٹ آتا ہے۔"""
        try:
            self.sum()
            return self.accept("QUESTION") and self.token.kind is Kind.END_LINE
        except _Stop:
            return False                # غلطی کی وجہ عام راستہ بتائے گا
        finally:
            self.at = 0

    def value_question(self, line):
        value = self.sum()                          # «'ب' ؟» میں 'ب' کی جگہ پوچھی گئی ہے، ملے یا نہیں یہ Evaluator دیکھتا ہے
        self.accept("QUESTION")
        return ValueQuestion(value, line)

    # حکم

    def statement(self):
        if self.accept("IF"):
            condition = self.statement()
            if not self.accept("THEN"):
                self.fail("إنْ والی شرط کے بعد فَ نہیں آیا" if self.token.kind is Kind.END_LINE
                          else "سے پہلے فَ نہیں آیا، إنْ والی شرط کے بعد فَ لازم ہے")
            return If(condition, self.statement())
        if self.sees("NOT") and self.tokens[self.at + 1].value == "IF":
            self.at += 1
            return Not(self.statement())
        return self.joined()

    def joined(self):
        """وَ یا أوْ سے جڑے ہوئے حکم، یا اکیلا حکم۔"""
        parts = [self.one()]
        if not (self.sees("AND") or self.sees("OR")):
            return parts[0]
        sign, word = self.token.value, self.place().text
        while self.accept(sign):
            for token in self.tokens[self.at:self.at + 2]:
                if token.kind is Kind.KEYWORD and token.value == "IF":
                    self.at = self.tokens.index(token, self.at)
                    self.fail(f"یہاں نہیں آ سکتا، {word} کے بعد شرط نہیں آتی، وہ الگ سطر میں لکھیں۔ "
                              f"شرط کے اندر {word} آ سکتا ہے، جیسے إنْ … {word} … فَ …")
            if self.token.kind is Kind.WORD or self.sees("NOT") and self.tokens[self.at + 1].kind is Kind.WORD:
                self.same_subject(parts, sign, word)
            else:
                parts.append(self.one())
        if self.sees("AND") or self.sees("OR"):
            self.fail(f"سے پہلے اسی حکم میں {word} آ چکا ہے۔ ایک حکم میں یا وَ آتا ہے یا أوْ، دو الگ سطریں لکھیں")
        return parts[0] if len(parts) == 1 else (And if sign == "AND" else Or)(tuple(parts))

    def same_subject(self, parts, sign, word):
        """مختصر لکھائی: 'زيد' بشرٌ أوْ حجرٌ۔ اکیلا لفظ اسی چیز کا حکم ہے جس کی بات پچھلے حصے میں تھی۔"""
        before = parts[-1]
        last = before.parts[-1] if isinstance(before, Or) else before
        if not isinstance(last, Is):
            reason = {Not: "پچھلا حصہ ليسَ سے شروع ہوا ہے", Relation: "پچھلا حصہ نسبت ہے", Equal: "پچھلا حصہ برابری ہے",
                      Compare: "پچھلا حصہ چھوٹے بڑے کی بات ہے"}
            self.fail(f"سے پہلے یہ نہیں لکھا کہ بات کس کی ہے۔ {reason[type(last)]}، اس لیے {word} کے بعد پورا حکم لکھیں")
        denied = self.accept("NOT")
        if self.token.last_mark == TANWIN_ZER:
            self.bare_word()                    # كللُ بشرٍ جسمٌ وَ حجرٍ جسمٌ: زیر والا لفظ كللُ مانگتا ہے
        if not denied and last.denied and self.token.last_mark == TANWIN_ZABAR:
            text = self.place().text
            self.fail(f"سے پہلے ليسَ نہیں ہے۔ اس کی بھی نفی ہے تو ليسَ {text} لکھیں، نہیں ہے تو {_with_mark(text, TANWIN_PESH)}")
        here = Is(last.subject, self.word(ZABAR if denied else PESH), denied)
        if sign == "AND" or not isinstance(last.subject, Every):
            parts.append(here)
        elif isinstance(before, Or):
            parts[-1] = Or((*before.parts, here), before.every)
        else:
            parts[-1] = Or((before, here), last.subject)

    def one(self):
        """وَ اور أوْ کے بیچ کا ایک حکم۔"""
        if self.accept("NOT"):
            if self.sees("NOT"):
                self.fail("دو بار آیا ہے، ایک ساتھ دو نفی نہیں آتیں")
            return Not(self.simple(ZABAR))
        return self.simple(PESH)

    def simple(self, case):
        """شرط کے بغیر حکم۔ case بتاتا ہے کہ حکم والے لفظ پر کون سا اعراب آئے گا۔"""
        subject_place = self.place()
        subject = self.side()
        if self.sees("EQUALS"):
            if isinstance(subject, Every):
                self.fail("سے پہلے كللُ والی بات ہے، برابری میں كلل نہیں آتا")
            self.at += 1
            self.not_mixed()
            equal = Equal(subject, self.side(after_equals=True))
            if self.sees_compare():
                self.fail(f"یہاں نہیں آ سکتا، ایک حکم میں = کے ساتھ {self.place().text} نہیں آتا۔ "
                          "دو باتیں ہوں تو وَ سے جوڑیں، جیسے س = 3 وَ س < 5")
            return equal
        if self.sees_compare():
            return self.compare(subject, subject_place)
        denied = self.accept("NOT")
        if denied:
            case = ZABAR
        if self.sees("LEFT_PAREN"):
            return self.relation(subject, case, denied)
        if self.token.kind is Kind.WORD:
            return Is(subject, self.word(case), denied)
        self.no_statement(subject, subject_place, denied)

    def sees_compare(self):
        return self.token.kind is Kind.SYMBOL and self.token.value in COMPARES

    def not_mixed(self):
        """<= اور => جیسی لکھائی: دو نشان ساتھ ساتھ"""
        if self.sees("EQUALS") or self.sees_compare():
            pair = {self.tokens[self.at - 1].value, self.token.value}
            sign = next((sign for name, sign in COMPARES.items() if name in pair), None)
            if sign and "EQUALS" in pair:
                self.fail(f"یہاں نہیں آ سکتا، {sign} اور = ساتھ نہیں آتے۔ أوْ سے لکھیں، جیسے س {sign} 5 أوْ س = 5")

    def compare(self, left, left_place):
        """چھوٹا یا بڑا۔ دونوں طرف عدد، نام یا حساب۔"""
        sign = COMPARES[self.token.value]
        if isinstance(left, Every):
            self.fail("سے پہلے كللُ والی بات ہے، چھوٹا بڑا صرف عددوں میں ہوتا ہے")
        self.at += 1
        self.not_mixed()
        if self.sees("EVERY") or self.token.kind is Kind.WORD:
            self.fail("یہاں نہیں آ سکتا، چھوٹا بڑا صرف عددوں میں ہوتا ہے")
        right_place = self.place()
        right = self.sum()
        for value, place in ((left, left_place), (right, right_place)):
            if isinstance(value, Listed):
                self.fail("سے فہرست شروع ہوتی ہے، چھوٹا بڑا صرف عددوں میں ہوتا ہے", place)
        if self.sees_compare() or self.sees("EQUALS"):
            self.fail("یہاں نہیں آ سکتا، ایک حکم میں چھوٹے بڑے کا ایک ہی نشان آتا ہے۔ "
                      "دو باتیں ہوں تو وَ سے جوڑیں، جیسے 1 < س وَ س < 5")
        return Compare(sign, left, right)

    def relation(self, first, case, denied):
        self.at += 1
        if self.token.kind is not Kind.WORD:
            self.fail("بریکٹ میں نسبت کا تین حرف والا لفظ آتا ہے۔ ضرب ہو تو بریکٹ سے پہلے × لکھیں"
                      if self.token.kind is not Kind.END_LINE else "بریکٹ میں نسبت نہیں لکھی")
        name = self.word(case)
        if not self.accept("RIGHT_PAREN"):
            self.fail("سے پہلے بریکٹ بند نہیں ہوا، بریکٹ میں ایک ہی لفظ آتا ہے"
                      if self.token.kind is not Kind.END_LINE else "بریکٹ بند نہیں ہوا")
        if self.token.kind is Kind.END_LINE:
            self.fail("نسبت کا دوسرا فریق نہیں لکھا")
        sides = [first, self.side()]
        while self.accept("COMMA"):
            sides.append(self.side())
        return Relation(name, tuple(sides), denied)

    def side(self, after_equals=False):
        """جس کے بارے میں بات ہے: كللُ بشرٍ، فرد، ایک حرف، یا حساب۔"""
        if self.sees("EVERY"):
            if after_equals:
                self.fail("برابری میں نہیں آتا")
            return self.every()
        if self.token.kind is Kind.WORD:
            if after_equals:
                self.fail("لفظ ہے، برابری میں عدد، ایک حرف والے نام یا فرد آتے ہیں")
            self.bare_word()
        return self.sum()

    def every(self):
        mark = self.token.last_mark
        if mark != PESH:
            self.fail(f"کے آخر میں {MARK_NAMES[mark]} ہے، اسے ہمیشہ كللُ لکھیں")
        self.at += 1
        if self.token.kind is Kind.END_LINE:
            self.fail("كللُ کے بعد نوع کا لفظ نہیں لکھا، جیسے كللُ بشرٍ")
        if self.token.kind is not Kind.WORD:
            self.fail("كللُ کے بعد آیا ہے، وہاں نوع کا لفظ آتا ہے، جیسے كللُ بشرٍ")
        return Every(self.word(ZER))

    # لفظ اور نام

    def word(self, case):
        token, place = self.token, self.place()
        mark, right = token.last_mark, TANWIN_OF[case]
        if mark != right:
            fixed = _with_mark(place.text, right)
            if mark == case:
                self.fail(f"پر تنوین نہیں، یعنی یہ اگلے لفظ سے جڑا ہے۔ ایسے مرکب مقصد 9 میں آئیں گے، یہاں {fixed} لکھیں")
            self.fail(f"کے آخر میں {MARK_NAMES[mark]} ہے، {WHERE[case]} {MARK_NAMES[right]} آتی ہے: {fixed}")
        self.at += 1
        return Word(token.value, token.marks[:-1], place)

    def check_name_mark(self):
        """فرد اور ایک حرف پر اعراب لکھنا ضروری نہیں، لکھا ہو تو پیش۔"""
        mark = self.token.last_mark
        if mark and mark not in (PESH, TANWIN_PESH):
            self.fail(f"کے آخر میں {MARK_NAMES[mark]} ہے، نام پر پیش آتا ہے یا کچھ نہیں")

    def letter(self):
        letter, place = self.token.value, self.place()
        if letter == HAMZA:
            self.fail("ہمزہ ہے، الف چاہیے تو ا لکھیں")
        if letter not in CONSTANTS + VARIABLES:
            self.fail(f"ابھی خالی رکھا گیا حرف ہے۔ کانسٹنٹ {_names(CONSTANTS)} ہیں اور ویری ایبل {_names(VARIABLES)}")
        self.check_name_mark()
        self.at += 1
        return (Constant if letter in CONSTANTS else Variable)(letter, place)

    # حساب: پہلے بریکٹ اور جذر، پھر قوت، پھر منفی، پھر × ÷، پھر + −

    def sum(self):
        return self.chain(self.product, ("PLUS", "MINUS"))

    def product(self):
        return self.chain(self.atom, ("TIMES", "DIVIDE"))

    def chain(self, read, signs):
        start = self.place()
        left = read()
        while self.token.kind is Kind.SYMBOL and self.token.value in signs:
            sign = SIGNS[self.token.value]
            self.at += 1
            right_start = self.place()
            right = read()
            if sign == "÷":
                self.countable(right, right_start)
            left = Arithmetic(sign, left, right)
        return left

    def countable(self, value, place):
        """جس حساب میں جگہ نہیں آ سکتی وہاں فہرست بھی نہیں آتی۔ نام آ سکتا ہے، اس کے پیچھے ناپ ہو سکتا ہے۔"""
        if isinstance(value, Listed):
            self.fail("سے فہرست شروع ہوتی ہے، یہاں صرف عدد اور نام آتے ہیں", place)

    def atom(self):
        if self.accept("MINUS"):
            return Negative(self.atom())
        return self.power()

    def power(self):
        """قوت منفی سے پہلے لگتی ہے: −5² کا مطلب −(5²) ہے۔"""
        root, start = self.sees("ROOT"), self.place()
        base = self.base()
        if not self.sees_power():
            return base
        self.countable(base, start)
        if root:
            self.fail("سے پہلے جذر ہے، بریکٹ لگا کر بتائیں کہ پہلے کیا ہوگا، جیسے √(4²) یا (√4)²")
        written = self.token.kind is Kind.POWER
        if not written:
            self.at += 1
        if self.token.kind is not (Kind.POWER if written else Kind.NUMBER) or not self.token.value.strip("0").isdigit():
            self.fail("قوت ادھوری ہے، ^ کے بعد عدد چاہیے، جیسے 5^2" if self.token.kind is Kind.END_LINE else
                      "یہاں قوت نہیں ہو سکتی، قوت صرف 1 یا اس سے بڑا لکھا ہوا پورا عدد ہوتی ہے، جیسے 5²")
        exponent = Number(self.token.value.lstrip("0"), self.place())
        self.at += 1
        if self.sees_power():
            self.fail("سے پہلے بھی قوت ہے، بریکٹ لگا کر بتائیں کہ پہلے کون سی لگے گی، جیسے (2²)³")
        return Arithmetic("^", base, exponent)

    def sees_power(self):
        return self.token.kind is Kind.POWER or self.sees("POWER")

    def root(self):
        if self.sees("MINUS"):
            self.fail("سے پہلے جذر ہے، جذر کے اندر منفی ہو تو بریکٹ لگائیں، جیسے √(9 − 5)")
        if self.token.kind is Kind.END_LINE:
            self.fail("بات ادھوری ہے، √ کے بعد عدد، حرف یا بریکٹ چاہیے، جیسے √25")
        start = self.place()
        value = self.base()
        self.countable(value, start)
        return Root(value)

    def base(self):
        token, place = self.token, self.place()
        if token.kind is Kind.NUMBER:
            self.at += 1
            return Number(token.value, place)
        if token.kind is Kind.LETTER:
            return self.letter()
        if token.kind is Kind.INDIVIDUAL:
            self.check_name_mark()
            self.at += 1
            return Individual(token.value, place)
        if self.accept("PI"):
            return Pi(place)
        if self.accept("ROOT"):
            return self.root()
        if self.accept("LEFT_PAREN"):
            if self.token.kind is Kind.WORD:
                self.fail("نسبت ہے، مگر اس سے پہلے پہلا فریق نہیں لکھا")
            parts = [self.sum()]
            while self.accept("COMMA"):
                if self.sees("RIGHT_PAREN") or self.token.kind is Kind.END_LINE:
                    self.fail("سے پہلے کوما ہے، اس کے بعد فہرست کی اگلی چیز نہیں لکھی" if self.sees("RIGHT_PAREN") else
                              "فہرست ادھوری ہے، کوما کے بعد اگلی چیز نہیں لکھی")
                parts.append(self.sum())
            value = parts[0] if len(parts) == 1 else Listed(tuple(parts), place)
            if not self.accept("RIGHT_PAREN"):
                self.fail("بریکٹ بند نہیں ہوا" if self.token.kind is Kind.END_LINE else "سے پہلے بریکٹ بند نہیں ہوا")
            return value
        if token.kind is Kind.WORD:
            self.fail("لفظ ہے، حساب میں صرف عدد اور ایک حرف والے نام آتے ہیں")
        if self.sees("EVERY"):
            self.fail("حساب میں نہیں آتا")
        if token.kind is Kind.POWER or token.kind is Kind.SYMBOL and token.value != "QUESTION":
            self.fail("سے پہلے بات ادھوری ہے، یہاں عدد، حرف یا نام آنا تھا")
        self.unexpected("بات ادھوری ہے")

    # تعریف

    def definition(self, line):
        if self.sees("DEFINE"):
            self.fail("سے پہلے وہ نام نہیں لکھا جس کی تعریف ہے")
        if self.sees("EVERY"):
            self.fail("تعریف میں نہیں آتا، صرف لفظ لکھیں، جیسے بشرٌ : جسمٌ + نطقٌ")
        next_is_define = self.tokens[1].value == "DEFINE"
        if self.token.kind is Kind.WORD:
            return self.word_definition(line)
        if self.token.kind is Kind.LETTER and next_is_define:
            return self.value_definition(line)
        if self.token.kind is Kind.INDIVIDUAL and next_is_define:
            self.fail("فرد ہے، فرد کی تعریف نہیں ہوتی۔ اس پر حکم لکھیں، جیسے 'سقراط' بشرٌ")
        if self.token.kind is Kind.NUMBER and next_is_define:
            self.fail("عدد ہے، عدد کی تعریف نہیں ہوتی")
        return self.relation_definition(line)

    def word_definition(self, line):
        word = self.word(PESH)
        if not self.accept("DEFINE"):
            self.fail("سے پہلے : نہیں آیا، تعریف میں : سے پہلے ایک ہی لفظ آتا ہے")
        parts = [self.part()]
        while self.accept("PLUS"):
            parts.append(self.part())
        if self.sees("AND") or self.sees("OR"):
            self.fail("لفظ کی تعریف میں نہیں آتا، جنس اور فصل + سے جڑتے ہیں، جیسے جسمٌ + نطقٌ")
        if len(parts) == 1:
            self.unexpected("تعریف میں جنس کے ساتھ فصل بھی چاہیے، جیسے جسمٌ + نطقٌ",
                            "سے پہلے + نہیں ہے، جنس اور فصل + سے جڑتے ہیں")
        return WordDefinition(word, parts[0], tuple(parts[1:]), line)

    def part(self):
        if self.token.kind is not Kind.WORD:
            self.unexpected("تعریف ادھوری ہے، یہاں جنس یا فصل کا لفظ آتا ہے",
                            "لفظ کی تعریف میں نہیں آتا، یہاں جنس یا فصل کا لفظ چاہیے")
        return self.word(PESH)

    def value_definition(self, line):
        name = self.letter()
        if isinstance(name, Variable):
            self.fail(f"ویری ایبل ہے، اس کی قیمت پہلے سے نہیں رکھی جاتی۔ قیمت کانسٹنٹ کی ہوتی ہے: {_names(CONSTANTS)}",
                      name.place)
        self.at += 1
        start = self.place()
        value = self.sum()
        if isinstance(value, Individual):
            self.fail("فرد ہے، یہاں صرف عدد اور ایک حرف والے نام آتے ہیں", start)
        for part in _parts(value):
            if isinstance(part, Variable):
                self.fail("ویری ایبل ہے، کانسٹنٹ کی قیمت میں نامعلوم چیز نہیں آ سکتی", part.place)
        return ValueDefinition(name, value, line)

    def relation_definition(self, line):
        start = self.place()
        new = self.statement()
        if not isinstance(new, Relation) or new.denied:
            self.fail("سے شروع ہونے والی تعریف ٹھیک نہیں۔ : سے پہلے لفظ، کانسٹنٹ، یا نئی نسبت آتی ہے، جیسے س (صغرٌ) ص", start)
        seen = set()
        for side in new.sides:
            if not isinstance(side, Variable):
                place = next((p.place for p in _parts(side) if hasattr(p, "place")), start)
                self.fail(f"نسبت کی تعریف میں نہیں آ سکتا۔ وہاں «کوئی بھی» مراد ہوتا ہے، اس لیے ویری ایبل لکھیں: {_names(VARIABLES)}",
                          place)
            if side in seen:
                self.fail("دو بار آیا ہے، نسبت کی تعریف میں ہر فریق کا حرف الگ ہوتا ہے", side.place)
            seen.add(side)
        if not self.accept("DEFINE"):
            self.unexpected()
        return RelationDefinition(new.name, new.sides, self.statement(), line)

    # غلطیاں

    def bare_word(self):
        """لفظ وہاں آیا جہاں كللُ بشرٍ، فرد یا حرف چاہیے تھا۔"""
        word, following = _with_mark(self.place().text, TANWIN_ZER), self.tokens[self.at + 1].value
        if following == "EQUALS":
            self.fail("کے بعد = ہے، تعریف کے لیے : لکھیں۔ = صرف برابری کے لیے ہے")
        if following == "DEFINE":
            self.fail("کی تعریف یہاں نہیں آ سکتی، تعریف الگ سطر میں لکھی جاتی ہے")
        if self.token.last_mark not in TANWIN:
            self.fail("پر تنوین نہیں، یعنی یہ اگلے لفظ سے جڑا ہے۔ ایسے مرکب مقصد 9 میں آئیں گے")
        self.fail(f"سے پہلے كللُ نہیں ہے۔ پوری نوع کی بات ہے تو كللُ {word} لکھیں، ایک کی ہے تو اس کا نام")

    def no_statement(self, subject, place, denied):
        """پہلا فریق مل گیا مگر اس پر کوئی حکم نہیں ملا۔"""
        if self.token.kind is Kind.END_LINE:
            self.fail("بات پوری نہیں ہوئی، حکم نہیں لکھا")
        if denied and self.sees("NOT"):
            self.fail("دو بار آیا ہے، ایک ساتھ دو نفی نہیں آتیں")
        if denied and self.sees("EQUALS"):
            self.fail("سے پہلے ليسَ ہے، برابری کی نفی کے لیے ليسَ سطر کے شروع میں لکھیں")
        if denied and (self.sees("LESS") or self.sees("MORE")):
            self.fail("سے پہلے ليسَ ہے، چھوٹے بڑے کی نفی کے لیے ليسَ سطر کے شروع میں لکھیں، جیسے ليسَ 5 < 3")
        named = isinstance(subject, (Individual, Every)) or self.token.kind is Kind.INDIVIDUAL
        if self.token.kind in (Kind.INDIVIDUAL, Kind.LETTER, Kind.NUMBER) or self.sees("EVERY"):
            if named:
                self.fail("سے پہلے نسبت نہیں لکھی، پتہ نہیں چلتا کہ دونوں کا تعلق کیا ہے۔ نسبت بیچ میں لکھیں، جیسے (أبوٌ)")
            self.fail("سے پہلے کوئی نشان یا نسبت نہیں۔ ضرب ہو تو × لکھیں، نسبت ہو تو بریکٹ میں")
        self.unexpected()

    def unexpected(self, at_end="بات پوری نہیں ہوئی", otherwise=None):
        """جو ٹوکن یہاں نہیں آ سکتا، اس کی وجہ بتاتا ہے۔"""
        t = self.token
        if t.kind is Kind.END_LINE:
            self.fail(at_end)
        reasons = {
            "THEN": "سے پہلے إنْ والی شرط نہیں ہے",
            "IF": "شرط یہاں نہیں آ سکتی، إنْ بات کے شروع میں آتا ہے",
            "NOT": "یہاں نہیں آ سکتا، ليسَ حکم سے پہلے آتا ہے",
            "ASSUME": "صرف سطر کے شروع میں آتا ہے",
            "THEREFORE": "صرف سطر کے شروع میں آتا ہے",
            "DEFINE": "یہاں نہیں آ سکتا، تعریف کی سطر میں : ایک ہی بار آتا ہے، نام کے فوراً بعد",
            "EQUALS": "یہاں نہیں آ سکتا، ایک حکم میں ایک ہی = آتا ہے",
            "AND": "یہاں نہیں آ سکتا، یہ دو حکموں کے بیچ میں آتا ہے، جیسے 'زيد' بشرٌ وَ 'عمر' بشرٌ",
            "OR": "یہاں نہیں آ سکتا، یہ دو حکموں کے بیچ میں آتا ہے، جیسے 'زيد' بشرٌ أوْ 'عمر' بشرٌ",
            "QUESTION": "صرف حکم یا حساب کے آخر میں آتا ہے",
            "RIGHT_PAREN": "سے پہلے بریکٹ کھلا نہیں ہے",
            "COMMA": "یہاں نہیں آ سکتا، یہ نسبت کے دوسرے فریق کے بعد یا بریکٹ کی فہرست میں آتا ہے، جیسے (3، 4)",
            "LESS": "یہاں نہیں آ سکتا، یہ دو عددوں یا حساب کے بیچ میں آتا ہے، جیسے 3 < 5",
            "MORE": "یہاں نہیں آ سکتا، یہ دو عددوں یا حساب کے بیچ میں آتا ہے، جیسے 5 > 3",
            "ROOT": "سے پہلے کوئی نشان نہیں۔ ضرب ہو تو × لکھیں، جیسے 2 × √3",
            "PI": "سے پہلے کوئی نشان نہیں۔ ضرب ہو تو × لکھیں، جیسے 2 × π",
        }
        if t.kind is Kind.POWER or t.value == "POWER" and t.kind is Kind.SYMBOL:
            self.fail("یہاں نہیں آ سکتی، قوت عدد، حرف یا بریکٹ کے ساتھ آتی ہے، جیسے 5²")
        if t.kind in (Kind.KEYWORD, Kind.SYMBOL) and t.value in reasons:
            self.fail(reasons[t.value])
        self.fail(otherwise or "یہاں نہیں آ سکتا، بات اس سے پہلے پوری ہو چکی ہے")


# ---------------------------------------------------------------- پوری عبارت


def parse(source):
    """(سطریں، غلطیاں) واپس کرتا ہے۔ جس سطر میں غلطی ہو وہ چھوڑ دی جاتی ہے، باقی پڑھی جاتی ہیں۔"""
    tokens, errors = tokenize(source)
    broken = {e.line for e in errors}
    lines, current = [], []
    for token in tokens:
        current.append(token)
        if token.kind is not Kind.END_LINE:
            continue
        if token.line not in broken:
            try:
                lines.append(LineParser(current).read())
            except _Stop as stop:
                errors.append(stop.args[0])
            except RecursionError:
                errors.append(ParseError("بہت زیادہ بریکٹ یا شرطیں ایک دوسرے کے اندر ہیں", "", token.line, 1, 1))
        current = []
    return lines, sorted(errors, key=lambda e: (e.line, e.piece))


# ---------------------------------------------------------------- دکھانا


def _names(letters):
    return "، ".join(letters)


def _parts(value):
    """حساب کے اندر کے سب چھوٹے حصے۔"""
    if isinstance(value, Arithmetic):
        return _parts(value.left) + _parts(value.right)
    if isinstance(value, (Negative, Root)):
        return _parts(value.value)
    if isinstance(value, Listed):
        return [part for one in value.parts for part in _parts(one)]
    if isinstance(value, Every):
        return [value.kind]
    return [value]


def outline(node):
    """ڈھانچہ (عنوان، اندر کے حصے) کی شکل میں۔"""
    match node:
        case Word():
            return _with_mark(node.place.text, ""), []
        case Individual():
            return f"'{node.name}'", []
        case Constant():
            return f"{node.letter} (کانسٹنٹ)", []
        case Variable():
            return f"{node.letter} (ویری ایبل)", []
        case Number():
            return node.digits, []
        case Pi():
            return "π", []
        case Listed():
            return "فہرست", [outline(part) for part in node.parts]
        case Every():
            return f"ہر {outline(node.kind)[0]}", []
        case Negative():
            return "منفی", [outline(node.value)]
        case Root():
            return "جذر", [outline(node.value)]
        case Arithmetic():
            return ("قوت" if node.sign == "^" else node.sign), [outline(node.left), outline(node.right)]
        case Is():
            return ("نہیں ہے" if node.denied else "ہے"), [
                _under("کس پر", node.subject), _under("کیا", node.kind)]
        case Relation():
            numbers = ("پہلا", "دوسرا", "تیسرا", "چوتھا")
            return ("نسبت نہیں ہے: " if node.denied else "نسبت: ") + outline(node.name)[0], [
                _under(f"{numbers[i]} فریق" if i < len(numbers) else f"فریق {i + 1}", s)
                for i, s in enumerate(node.sides)]
        case Equal():
            return "برابری", [outline(node.left), outline(node.right)]
        case Compare():
            return ("چھوٹا ہے (<)" if node.sign == "<" else "بڑا ہے (>)"), [outline(node.left), outline(node.right)]
        case If():
            return "شرط", [("اگر", [outline(node.condition)]), ("تو", [outline(node.result)])]
        case Not():
            return "پوری بات کی نفی", [outline(node.statement)]
        case And():
            return "سب سچ ہیں (وَ)", [outline(part) for part in node.parts]
        case Or():
            if node.every:
                return f"{outline(node.every)[0]}: کم از کم ایک سچ ہے (أوْ)", [
                    _under("کیا نہیں" if part.denied else "کیا", part.kind) for part in node.parts]
            return "کم از کم ایک سچ ہے (أوْ)", [outline(part) for part in node.parts]
        case WordDefinition():
            return "تعریف", [_under("لفظ", node.word), _under("جنس", node.genus),
                             *(_under("فصل", d) for d in node.differences)]
        case RelationDefinition():
            return "نسبت کی تعریف", [outline(Relation(node.name, node.sides)), ("مطلب", [outline(node.meaning)])]
        case ValueDefinition():
            return "قیمت", [_under("نام", node.constant), _under("قیمت", node.value)]
        case Claim():
            return "حکم", [outline(node.statement)]
        case Assume():
            return "فرض", [outline(node.statement)]
        case Therefore():
            return "نتیجہ", [outline(node.statement)]
        case Question():
            return "سوال", [outline(node.statement)]
        case ValueQuestion():
            return "قیمت کا سوال", [outline(node.value)]


def _under(title, node):
    text, children = outline(node)
    return (f"{title}: {text}", children)


def draw(node):
    """ڈھانچے کی تصویر، ہر اندر والا حصہ دو خالی جگہ آگے۔"""
    rows = []

    def walk(item, depth):
        text, children = item
        rows.append("  " * depth + text)
        for child in children:
            walk(child, depth + 1)

    walk(outline(node), 0)
    return "\n".join(rows)


def show(source):
    lines, errors = parse(source)
    for line in lines:
        print(f"سطر {line.line}")
        print(draw(line))
    for error in errors:
        print("غلطی:", error)


def main():
    if len(sys.argv) > 1:
        with open(sys.argv[1], encoding="utf-8-sig") as f:
            show(f.read())
        return
    print("سطر لکھیں اور Enter دبائیں۔ بند کرنے کے لیے خالی سطر چھوڑیں۔")
    while True:
        try:
            line = input("> ")
        except (EOFError, KeyboardInterrupt):
            break
        if not line.strip():
            break
        show(line)


if __name__ == "__main__":
    main()
