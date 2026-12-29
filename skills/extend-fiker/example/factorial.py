"""Example library for Fiker: one new word, (عملٌ), factorial.

    120 (عملٌ) 5        120 is the factorial of 5

A definition cannot say this, because a word may not appear in its own definition. So it is a library: three laws written in
Fiker, and code that chooses which law to use next. Fiker checks every step, so a mistake in the code can never prove a false
line. A false law can, because laws are taken as given: Fiker only tries them on a few numbers.
"""

from kernel import Given, change, inside
from elaborator import Holds, Same, _term as shown
from parser import Arithmetic, Number, Variable

LIBRARY = "فیکٹوریل"

LAWS = {
    "شروع": "1 (عملٌ) 0",
    "اگلا": "إنْ س (عملٌ) ص فَ س × (ص + 1) (عملٌ) ص + 1",
    "ایک ہی جواب": "إنْ س (عملٌ) ص وَ ع (عملٌ) ص فَ س = ع",
}

WORDS = {
    "عمل": 2,
}

MOST = 50


def digit(number):
    return Number(str(number), None)


def whole(term):
    """0, 1, 2 ... up to MOST as a Python number, otherwise None"""
    return int(term.digits) if isinstance(term, Number) and term.digits.isdigit() and int(term.digits) <= MOST else None


class Factorial:
    """The library inside one program. names: our words that this program uses, as {text: Name}. It can be empty."""

    def __init__(self, court, library, names):
        self.name, self.word = library.name, names.get("عمل")
        self.laws = {title: Given(given.library, title, change(given.fact, self.ours)) for title, given in library.laws.items()}

    def ours(self, part, _):
        """The laws were read before the program, so their word is replaced by the program's own Name."""
        return Holds(self.word, part.sides, part.turned) if self.word and isinstance(part, Holds) and part.name.text == "عمل" else None

    def speaks(self, part):
        return isinstance(part, Holds) and part.name == self.word

    def help(self, book, known, goal):
        """known: {fact: its step number}. goal: the fact to prove, or None while looking for a clash. Returns new step numbers."""
        said = [part for fact in (*known, *filter(None, (goal,))) for part, _ in inside(fact) if self.speaks(part)]
        proved = {size: self.prove(book, size) for size in {whole(part.sides[1]) for part in said} - {None}}
        found = list(proved.values())
        for fact, at in known.items():
            right = proved.get(whole(fact.sides[1])) if self.speaks(fact) else None
            if right is not None and fact != book[right]:
                law = book.law("ایک ہی جواب", fact.sides[0], fact.sides[1], book[right].sides[0])
                found.append(book.result(law, book.both(at, right), note="ایک عدد کا ایک ہی جواب ہے"))
        return found

    def prove(self, book, size):
        """1 (عملٌ) 0, then one law and two sums for each number up to size"""
        at, worth = book.law("شروع"), 1
        for number in range(size):
            step = book.result(book.law("اگلا", digit(worth), digit(number)), at)
            product, after = book[step].sides
            worth *= number + 1
            for term, answer in ((product, worth), (after, number + 1)):
                if term != digit(answer):
                    fact = book[step]
                    sides = tuple(digit(answer) if side == term else side for side in fact.sides)
                    step = book.equal(book.sum(Same(term, digit(answer))), step, Holds(self.word, sides, fact.turned),
                                      note=f"{number + 1} تک" if term == after else "")
            at = step
        return at

    def reason(self, facts, every):
        """Why a line stayed undecided, or empty when the reason is not ours"""
        ours = [part for fact in facts for part, _ in inside(fact) if self.speaks(part)]
        return f"فیکٹوریل صرف 0 سے {MOST} تک کے پورے عدد کا نکلتا ہے" if any(whole(part.sides[1]) is None for part in ours) else ""

    def trouble(self, meaning):
        """Why a line is wrong in itself, or None"""
        for fact in meaning.gates:
            for part, _ in inside(fact):
                if self.speaks(part) and isinstance(part.sides[1], Number) and not part.sides[1].digits.isdigit():
                    return f"{shown(part.sides[1])} کا فیکٹوریل نہیں ہوتا، پورا عدد لکھیں جیسے 5"
        return None

    def because(self, fact):
        """The right answer when a line was refused, or empty"""
        return ""

    def about(self, asked):
        """Words for an approximate value, or empty"""
        return ""


def begin(court, library, names):
    return Factorial(court, library, names)
