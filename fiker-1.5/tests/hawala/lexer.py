"""فکر لینگ کا Lexer

لکھی ہوئی عبارت کو ٹوکنوں میں بدلتا ہے۔ جملے کا مطلب اور ترتیب Parser دیکھے گا۔

    python3 lexer.py            خود سطریں لکھ کر آزمائیں
    python3 lexer.py فائل.txt   پوری فائل پڑھیں
"""

import sys
import unicodedata
from dataclasses import dataclass
from enum import Enum

# ---------------------------------------------------------------- حروف

ALIF = "ا"
HAMZA = "ء"
LETTERS = frozenset("اءبتثجحخدذرزسشصضطظعغفقكلمنهوي")  # کل 29

# ایک ہی حرف کی مختلف لکھائی
SAME_LETTER = {
    "ک": "ك", "ڪ": "ك",
    "ی": "ي",
    "ہ": "ه", "ھ": "ه", "ە": "ه",
    "ٱ": ALIF,
    "أ": HAMZA, "ؤ": HAMZA, "ئ": HAMZA,
    "ة": "ت", "ۃ": "ت",
}

# ---------------------------------------------------------------- اعراب

ZABAR, ZER, PESH, SAKIN = "\u064E", "\u0650", "\u064F", "\u0652"
TANWIN_ZABAR, TANWIN_ZER, TANWIN_PESH = "\u064B", "\u064D", "\u064C"

MARK_NAMES = {
    ZABAR: "زبر", ZER: "زیر", PESH: "پیش", SAKIN: "ساکن",
    TANWIN_ZABAR: "تنوین زبر", TANWIN_ZER: "تنوین زیر", TANWIN_PESH: "تنوین پیش",
}
MARKS = frozenset(MARK_NAMES)
TANWIN = frozenset((TANWIN_ZABAR, TANWIN_ZER, TANWIN_PESH))

TASHDID = "\u0651"
KASHIDA = "\u0640"

# فون یہ نشان خود ڈال دیتا ہے، نظر نہیں آتے
INVISIBLE = frozenset(
    "\u200B\u200C\u200D\u200E\u200F\u202A\u202B\u202C\u202D\u202E"
    "\u2066\u2067\u2068\u2069\u061C\uFEFF\u00AD"
)

# ---------------------------------------------------------------- خاص الفاظ
#
# حروف: (نام، مطلب، اندر کا اعراب، آخری اعراب)
# اندر کا اعراب لکھا ہو تو یہی ہونا چاہیے، ورنہ وہ خاص لفظ نہیں، عام لفظ ہے۔
# آخری اعراب None ہو تو جملے کے ساتھ بدل سکتا ہے۔

# «لا» کے آخر میں الف ہے، الف پر اعراب نہیں آتا، اس لیے اس کا آخری اعراب "" (خالی) ہی ہوتا ہے

KEYWORDS = {
    "كلل": ("EVERY", "ہر", (PESH, SAKIN), None),
    "بعض": ("SOME", "بعض", (ZABAR, SAKIN), None),
    "شيء": ("THING", "چیز", (ZABAR, SAKIN), None),
    "لا": ("NOT", "نہیں", (ZABAR,), ""),
    "ءن": ("IF", "اگر", (ZER,), SAKIN),
    "ف": ("THEN", "تو", (), ZABAR),
    "ءذن": ("THEREFORE", "لہٰذا", (ZER, ZABAR), SAKIN),
    "فرض": ("ASSUME", "فرض کرو", (ZABAR, SAKIN), TANWIN_PESH),
    "و": ("AND", "اور", (), ZABAR),
    "ءو": ("OR", "یا", (ZABAR,), SAKIN),
}

# غلطی کے پیغام میں دکھانے کے لیے درست لکھائی
KEYWORD_SPELLING = {
    "IF": "إنْ", "THEN": "فَ", "NOT": "لا", "THEREFORE": "إذنْ",
    "ASSUME": "فرضٌ", "AND": "وَ", "OR": "أوْ", "EVERY": "كللُ",
    "SOME": "بعضُ", "THING": "شيءٌ",
}

# ---------------------------------------------------------------- نشان اور ہندسے

SYMBOLS = {
    "=": "EQUALS", "≠": "NOT_EQUALS", ":": "DEFINE",
    "+": "PLUS", "−": "MINUS", "×": "TIMES", "÷": "DIVIDE",
    "(": "LEFT_PAREN", ")": "RIGHT_PAREN",
    "<": "LESS", ">": "MORE", "^": "POWER", "√": "ROOT", "π": "PI",
    "،": "COMMA", "؟": "QUESTION",
}
SAME_SYMBOL = {"-": "−", "–": "−", "*": "×", "/": "÷", ",": "،", "?": "؟"}
QUOTES = frozenset("'‘’")

DIGITS = {c: str(i % 10) for i, c in enumerate("0123456789۰۱۲۳۴۵۶۷۸۹٠١٢٣٤٥٦٧٨٩")}
DECIMAL_POINTS = frozenset(".٫")
RAISED = {c: str(i) for i, c in enumerate("⁰¹²³⁴⁵⁶⁷⁸⁹")}       # اوپر لکھا عدد قوت ہے، جیسے 5²

HINTS = {
    "≤": "نشان نہیں آتا، أوْ سے لکھیں، جیسے س < 5 أوْ س = 5",
    "≥": "نشان نہیں آتا، أوْ سے لکھیں، جیسے س > 5 أوْ س = 5",
    '"': "فرد کے نام پر ' ' لگائیں، دوہرا نشان نہیں آتا",
    "۔": "۔ کی ضرورت نہیں، جملہ سطر پر ختم ہوتا ہے",
    "°": "نشان نہیں لکھا جاتا، زاویہ سادہ عدد ہے، جیسے 90",
}

# ---------------------------------------------------------------- ٹوکن اور غلطی


class Kind(Enum):
    KEYWORD = "خاص لفظ"
    WORD = "لفظ"
    LETTER = "ایک حرف والا نام"
    INDIVIDUAL = "فرد"
    NUMBER = "عدد"
    POWER = "قوت"
    SYMBOL = "نشان"
    END_LINE = "سطر ختم"
    END_FILE = "فائل ختم"


@dataclass(frozen=True)
class Token:
    kind: Kind
    text: str            # جیسا لکھا گیا تھا
    value: str           # ایک شکل میں لائے ہوئے حروف، عدد، یا خاص لفظ اور نشان کا نام
    marks: tuple         # ہر حرف کا اعراب، نہ لکھا ہو تو ""
    line: int
    column: int

    @property
    def last_mark(self):
        return self.marks[-1] if self.marks else ""


@dataclass(frozen=True)
class LexError:
    message: str
    text: str
    line: int
    column: int
    piece: int           # سطر کا کون سا ٹکڑا، آنکھ سے گننا آسان ہے

    def __str__(self):
        return f"سطر {self.line}، ٹکڑا {self.piece}: «{self.text}» {self.message}"


class _Bad(Exception):
    """ایک ٹکڑے کی غلطی، Lexer اسے لکھ کر اگلے ٹکڑے پر چلا جاتا ہے۔"""


# ---------------------------------------------------------------- لفظ کی جانچ


def _is_word_char(c):
    """حرف، اعراب یا کشیدہ۔ گ اور A بھی، تاکہ پورے لفظ پر ایک ہی غلطی آئے۔"""
    return c == KASHIDA or c in INVISIBLE or unicodedata.category(c)[0] in "LM"


def _split_letters(text):
    """لفظ کو حروف اور ان کے اعراب میں بانٹتا ہے۔"""
    letters, marks = [], []
    own_zer = False                        # پچھلا حرف إ تھا، زیر لکھی بھی جا سکتی ہے
    for c in text:
        if c in INVISIBLE:
            continue
        if c == TASHDID:
            raise _Bad("میں تشدید ہے، حرف دو بار لکھیں، جیسے كلّ کی جگہ كلل")
        if c == KASHIDA:
            raise _Bad("میں کشیدہ ہے، کشیدہ نہیں آتا")
        if c in MARKS:
            if not letters:
                raise _Bad("اعراب سے پہلے کوئی حرف نہیں")
            if letters[-1] == ALIF:
                raise _Bad("میں الف پر اعراب ہے، الف پر اعراب نہیں آتا")
            if marks[-1] and not (own_zer and c == ZER):
                raise _Bad("میں ایک حرف پر دو اعراب ہیں")
            marks[-1] = c
            own_zer = False
            continue
        own_zer = c == "إ"
        if c == "إ":                       # نیچے والا ہمزہ، زیر خود لگ جاتی ہے
            letters.append(HAMZA)
            marks.append(ZER)
        elif c == "آ":                     # ہمزہ اور الف، دو حرف
            letters += [HAMZA, ALIF]
            marks += ["", ""]
        elif c == "ى":
            raise _Bad("میں «ى» ہے جو الف ہے، ی والا حرف چاہیے تو ي لکھیں")
        else:
            letter = SAME_LETTER.get(c, c)
            if letter not in LETTERS:
                raise _Bad(f"میں «{c}» ہے جو عربی کے 29 حرفوں میں نہیں")
            letters.append(letter)
            marks.append("")
    return "".join(letters), tuple(marks)


def _as_keyword(letters, marks):
    """خاص لفظ ہو تو اس کا نام، ورنہ None۔"""
    if letters not in KEYWORDS:
        return None
    name, _, inner, last = KEYWORDS[letters]
    if name == "NOT" and marks[0] not in ("", ZABAR):
        return None
    hamza_ok = letters[0] != HAMZA or name == "OR" or marks[0] == ZER   # أن اور أذن الگ لفظ ہیں
    if not hamza_ok or any(m and m != want for m, want in zip(marks[:-1], inner)):
        return None
    if last is None and not marks[-1]:
        raise _Bad("کے آخری حرف پر اعراب نہیں، آخری اعراب لازم ہے")
    if last is not None and marks[-1] != last:
        raise _Bad(f"خاص لفظ ہے، اسے {KEYWORD_SPELLING[name]} لکھیں")
    return name


def _is_removed(letters, marks):
    """1.0 کا ليسَ۔ اندر کا اعراب کوئی اور لکھا ہو تو عام لفظ ہے۔"""
    return letters == "ليس" and all(m in ("", want) for m, want in zip(marks, (ZABAR, SAKIN)))


def _check_word(letters, marks):
    """حروف کی گنتی، الف اور اعراب کے قاعدے۔

    لفظ کم از کم تین حرف کا ہوتا ہے۔ تین سے لمبا لفظ لائبریری کا یا جہت کا ہوتا ہے (جیسے تباين، ممكن)۔
    کون سا لمبا لفظ درست ہے، یہ Lexer نہیں جانتا، اگلے مرحلے دیکھیں گے۔
    """
    # جڑا ہوا لکھ دیا: لاشيء، فَلا، وَبعضُ
    if letters == "لاشيء":
        raise _Bad("میں دو لفظ جڑے ہیں، لا الگ لکھیں، جیسے لا شيءَ")
    if letters[0] in "فو" and (letters[1:] == "لا" or len(letters) > 3 and letters[1:] in KEYWORDS):
        raise _Bad(f"میں دو لفظ جڑے ہیں، {letters[0]}َ الگ لکھیں")
    if len(letters) < 3:
        raise _Bad(f"میں {len(letters)} حرف ہیں، لفظ کم از کم تین حرف کا ہوتا ہے")
    if letters[-1] == ALIF:
        raise _Bad("کے آخر میں الف ہے، الف آخر میں نہیں آتا")
    if letters.count(ALIF) > 1:
        raise _Bad("میں ایک سے زیادہ الف ہیں")
    if marks[0] == SAKIN:
        raise _Bad("کا پہلا حرف ساکن ہے، پہلا حرف ساکن نہیں ہوتا")
    if any(m in TANWIN for m in marks[:-1]):
        raise _Bad("میں تنوین اندر ہے، تنوین صرف آخری حرف پر آتی ہے")


# ---------------------------------------------------------------- Lexer


class Lexer:
    def __init__(self, source):
        self.lines = unicodedata.normalize("NFC", source).splitlines()
        self.tokens = []
        self.errors = []

    def run(self):
        for number, line in enumerate(self.lines, 1):
            self._read_line(line, number)
        self._add(Kind.END_FILE, "", "", (), len(self.lines) + 1, 1)
        return self.tokens, self.errors

    def _add(self, kind, text, value, marks, line, column):
        self.tokens.append(Token(kind, text, value, marks, line, column))

    def _read_line(self, line, number):
        i, piece, before = 0, 0, len(self.tokens)
        while i < len(line):
            c = line[i]
            if c.isspace() or c in INVISIBLE:
                i += 1
                continue
            if c in QUOTES:
                read, end = self._individual, self._quote_end(line, i)
            elif c in DIGITS:
                read, end = self._number, self._number_end(line, i)
            elif c in RAISED:
                read, end = self._power, self._power_end(line, i)
            elif _is_word_char(c) and c not in SYMBOLS:         # π یونانی حرف ہے مگر یہاں عدد کا نشان ہے
                read, end = self._word, self._word_end(line, i)
            else:
                read, end = self._symbol, i + 1
            text = line[i:end]
            piece += 1
            try:
                kind, value, marks = read(text)
                self._add(kind, text, value, marks, number, i + 1)
            except _Bad as problem:
                self.errors.append(LexError(str(problem), text, number, i + 1, piece))
            i = end
        if len(self.tokens) > before:
            self._add(Kind.END_LINE, "", "", (), number, len(line) + 1)

    # ہر ٹکڑا کہاں ختم ہوتا ہے

    @staticmethod
    def _quote_end(line, i):
        for j in range(i + 1, len(line)):
            if line[j] in QUOTES:
                return j + 1
        return len(line)

    @staticmethod
    def _number_end(line, i):
        while i < len(line) and (line[i] in DIGITS or line[i] in DECIMAL_POINTS):
            i += 1
        return i

    @staticmethod
    def _power_end(line, i):
        while i < len(line) and line[i] in RAISED:
            i += 1
        return i

    @staticmethod
    def _word_end(line, i):
        while i < len(line) and _is_word_char(line[i]) and line[i] not in SYMBOLS:
            i += 1
        return i

    # ہر ٹکڑا کیا ہے

    @staticmethod
    def _individual(text):
        if len(text) < 2 or text[-1] not in QUOTES:
            raise _Bad("نام بند نہیں ہوا، آخر میں ' لگائیں")
        name = "".join(c for c in text[1:-1] if c not in INVISIBLE).strip()
        last = ""
        if name and name[-1] in MARKS:     # آخری اعراب نام کا حصہ نہیں، نام وہی رہتا ہے
            name, last = name[:-1], name[-1]
        name = "".join(SAME_LETTER.get(c, c) if c in "کڪیہە" else c for c in name)
        if not name:
            raise _Bad("نام خالی ہے")
        return Kind.INDIVIDUAL, name, (last,)

    @staticmethod
    def _number(text):
        points = sum(c in DECIMAL_POINTS for c in text)
        if points > 1:
            raise _Bad("عدد ٹھیک نہیں، ایک ہی نقطہ آ سکتا ہے")
        if text[-1] in DECIMAL_POINTS:
            raise _Bad("عدد ٹھیک نہیں، نقطے کے بعد ہندسہ چاہیے")
        return Kind.NUMBER, "".join(DIGITS.get(c, ".") for c in text), ()

    @staticmethod
    def _power(text):
        return Kind.POWER, "".join(RAISED[c] for c in text), ()

    @staticmethod
    def _word(text):
        letters, marks = _split_letters(text)
        keyword = _as_keyword(letters, marks)
        if keyword:
            return Kind.KEYWORD, keyword, marks
        if _is_removed(letters, marks):
            raise _Bad("اب زبان میں نہیں، اس کی جگہ لا لکھیں، جیسے لا شيءَ بشرٍ حجرٌ یا 'زيد' لا حجرٌ")
        if len(letters) == 1:
            return Kind.LETTER, letters, marks
        _check_word(letters, marks)
        if not marks[-1]:
            raise _Bad("کے آخری حرف پر اعراب نہیں، آخری اعراب لازم ہے")
        return Kind.WORD, letters, marks

    @staticmethod
    def _symbol(text):
        symbol = SAME_SYMBOL.get(text, text)
        if symbol in SYMBOLS:
            return Kind.SYMBOL, SYMBOLS[symbol], ()
        raise _Bad(HINTS.get(text, "نشان زبان میں شامل نہیں"))


def tokenize(source):
    """(ٹوکن، غلطیاں) واپس کرتا ہے۔ غلطی ہو تو باقی عبارت پھر بھی پڑھی جاتی ہے۔"""
    return Lexer(source).run()


# ---------------------------------------------------------------- دکھانا

MEANINGS = {name: meaning for name, meaning, _, _ in KEYWORDS.values()}


def describe(token):
    parts = [token.kind.value]
    if token.kind is Kind.KEYWORD:
        parts.append(MEANINGS[token.value])
    if token.kind is Kind.WORD:
        parts.append(" ".join(token.value))
    if token.last_mark:
        parts.append("آخری اعراب " + MARK_NAMES[token.last_mark])
    return f"{token.text}\t" + "، ".join(parts) if token.text else parts[0]


def show(source):
    tokens, errors = tokenize(source)
    for token in tokens:
        if token.kind is not Kind.END_FILE:
            print(describe(token))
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
