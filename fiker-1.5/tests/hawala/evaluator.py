"""فکر لینگ کا Evaluator

حساب اور فیصلہ سب Kernel میں ہے۔ یہاں صرف دو کام ہیں: لائبریریاں جوڑنا، اور جواب کے لفظ، یعنی بات غلط یا ادھوری
کیوں رہی، اور «2 + 3 ؟» جیسے سوال کی قیمت۔

    python3 evaluator.py            خود سطریں لکھ کر آزمائیں
    python3 evaluator.py فائل.txt   پوری فائل پڑھیں

kernel.py اور اس سے پہلے کی فائلیں اسی فولڈر میں ہوں، یا ساتھ والے اپنے اپنے فولڈروں میں۔
"""

import importlib.util
import re
import sys
from dataclasses import (dataclass, field, replace as updated)
from fractions import (Fraction)
from functools import (lru_cache)
from itertools import (islice, product)
from pathlib import (Path)

for _name in ("kernel", "Kernel"):
    sys.path.append(str(Path(__file__).resolve().parent.parent / _name))

from kernel import (Answer, COUNTED, Form, Given, Group, Judge, Kinds, LONGEST, Library, Measure, Mixed, NAMES,
    NO_NUMBER, NoAnswer, Rule, Undecided, Witness, ZeroOne, between, calc, count, count_in, counts, exact,
    has_names, inside, is_number, main, near, near_between, number, numbers, opened, plain, put, related, text, tidy,
    unfold, variables, whole, whole_fact, with_near, world_value, written)
from resolver import (Job, Name)
from elaborator import (ForAll, Holds, Nand, Role, Same, elaborate, less, opposite, _term as term_text, _together as
    together)
from parser import (Arithmetic, Constant, Individual, Listed, Number, Pi, Quantity, Root, Variable)

ZeroOneNumbers = ZeroOne             # پرانا نام: 1 اور 0 کا حساب اب ایک ہی ہے

# ---------------------------------------------------------------- لائبریری جوڑنا
#
# لائبریری ایک الگ Python فائل ہے جس میں یہ پہلی تین چیزیں ہوں، باقی ہوں تو اچھا ہے:
#
#   LIBRARY = "الجبرا"                  اس کا نام
#   LAWS = {"نام": "س + ص = ص + س"}     اس کے قانون، فکر لینگ میں لکھے ہوئے
#   help(book, known, goal)             اپنے قدم book میں لکھتی ہے (kernel.py کی کلاس Book) اور ان کے نمبر دیتی ہے
#   reason(facts, every)                بات طے نہ ہو تو وجہ کے لفظ
#   WORDS = {"بعد": 3}                  اس کے اپنے لفظ، ہر ایک کے فریقوں کی تعداد کے ساتھ
#   begin(court, library, names)        لفظ لانے والی لائبریری ہر پروگرام کے لیے نئے سرے سے شروع ہوتی ہے۔ یہ وہ چیز دیتی
#                                       ہے جس میں name، laws، help اور reason ہوں، اور یہ تین بھی:
#                                       trouble(meaning) سطر کے غلط ناپ کی وجہ، یا None
#                                       because(fact) بات غلط نکلی تو اصل ناپ کیا ہے، یا خالی
#                                       about(asked) جس چیز کی پوری قیمت نہ نکلے اس کی تقریبی قیمت کے لفظ، یا خالی
#
# فائل اسی فولڈر میں ہو یا ساتھ والے اپنے نام کے فولڈر میں، تو خود جڑ جاتی ہے۔ زبان اس پر بھروسا نہیں کرتی: قانون چند
# عددوں پر آزمائے جاتے ہیں، اور ہر قدم Kernel کی جانچ سے گزرتا ہے۔


class LibraryError(Exception):
    """لائبریری نہیں جڑی، ساتھ وجہ۔"""


def library_files(here=Path(__file__).resolve().parent):
    """لائبریری کی فائلیں: اسی فولڈر کی، اور ساتھ والے فولڈر کی وہ فائل جس کا نام فولڈر والا ہو۔"""
    beside = [folder / f"{folder.name.lower()}.py" for folder in sorted(here.parent.iterdir()) if folder != here]
    found = {}
    for path in (*sorted(here.glob("*.py")), *beside):
        try:
            if path.name not in found and path.is_file() and re.search(r"^LIBRARY = ", path.read_text(encoding="utf-8"), re.M):
                found[path.name] = path
        except (OSError, UnicodeDecodeError):       # ساتھ کی جو فائل یا فولڈر کھل نہ سکے وہ لائبریری نہیں
            continue
    return list(found.values())


@lru_cache(maxsize=None)
def load(path):
    """فائل سے جڑی ہوئی لائبریری۔ ایک فائل ایک ہی بار پڑھی جاتی ہے۔"""
    spec = importlib.util.spec_from_file_location(path.stem, path)
    module = importlib.util.module_from_spec(spec)
    try:
        spec.loader.exec_module(module)
    except Exception as error:
        raise LibraryError(f"{path.name} نہیں چلی ({type(error).__name__}: {error})") from error
    return attach(module)


def attach(module):
    """لائبریری کے قانون فکر لینگ سے پڑھ کر آزماتا ہے، اور Library دیتا ہے۔"""
    name = module.LIBRARY
    laws = {title: Given(name, title, law(name, title, text)) for title, text in module.LAWS.items()}
    return Library(name, laws, getattr(module, "help", None), getattr(module, "reason", lambda facts, every: ""),
                   getattr(module, "WORDS", {}), getattr(module, "begin", None))


@lru_cache(maxsize=None)
def words_in(path):
    """فائل کی لائبریری کے اپنے لفظ، فائل چلائے بغیر"""
    found = re.search(r"^WORDS = ({.*?^})", path.read_text(encoding="utf-8"), re.M | re.S)
    return dict(re.findall(r'"(\w+)": (\d+)', found[1])) if found else {}


SAMPLES = [calc(term) for term in (*map(Number, "2 0.5 −3 0 1 −1 7".split(), [None] * 7), Root(Number("2", None)))]


def law(library, title, text):
    """قانون کا مطلب، چند عددوں پر آزما کر۔ آزمائش ثبوت نہیں، صرف کھلی غلطی پکڑتی ہے۔"""
    bad = f"لائبریری «{library}» نہیں جڑی، اس کا قانون «{title}»"
    read = elaborate(text)
    if read.errors or len(read.lines) != 1 or read.lines[0].role is not Role.CLAIM:
        raise LibraryError(f"{bad} پڑھا نہیں گیا: {text}")
    fact = body = tidy(read.lines[0].gates[0])
    letters = 0
    while isinstance(body, ForAll):
        letters, body = letters + 1, body.body
    for things in product(SAMPLES[:8 if letters < 3 else 5 if letters < 5 else 3], repeat=letters):
        one = fact
        for thing in things:
            one = put(one.body, thing)
        if true(one) is False:
            raise LibraryError(f"{bad} {'، '.join(map(term_text, things))} پر غلط نکلتا ہے: {text}")
    return fact


def true(fact):
    """بغیر حرف والی بات سچ ہے یا نہیں۔ اس کا حساب نہ ہو سکے، جیسے 1 ÷ 0، تو None۔"""
    match fact:
        case Same(left, right):
            one, two = calc(left), calc(right)
            return None if one is None or two is None else one == two
        case Holds():
            return calc(fact) if counts(fact) else None
        case Nand(left, right):
            found = {true(part) for part in (left, right) if part is not None}
            return True if False in found else None if None in found else False
    return None


# ---------------------------------------------------------------- جواب


@dataclass(frozen=True)
class Value:
    """«2 + 3 ؟» کا جواب۔"""
    line: int
    written: str                        # جو پوچھا گیا
    exact: Fraction | None              # پورا عدد۔ جذر ہو، دو جواب ہوں یا کوئی نہ ہو تو None
    text: str                           # پورے عدد کی تحریر، جیسے 10/3، √2، یا «3 یا −3»
    approx: str | None                  # تقریبی عدد، جیسے 3.3333، یا None


@dataclass(frozen=True)
class Evaluated:
    """Kernel والے Judged میں values کا اضافہ۔"""
    verdicts: list
    names: list
    errors: list
    values: list = field(default_factory=list)


class Evaluator(Judge):
    """Kernel کا جج، لائبریریوں اور جواب کے لفظوں کے ساتھ۔ حساب اور فیصلہ سب Kernel کا ہے۔"""

    def __init__(self, elaborated, libraries=None):
        self.values = []
        self.given, self.unattached = libraries, []     # None: ملنے والی سب لائبریریاں، ضرورت پڑنے پر
        super().__init__(elaborated)

    @property
    def libraries(self):
        """جڑی ہوئی لائبریریاں۔ پہلی بار تب پڑھی جاتی ہیں جب کوئی بات حرفوں والے حساب پر ٹھہرے۔"""
        if self.given is None:
            self.given = self.loaded(path for path in library_files() if not words_in(path))
        return [*self.speaking, *(library for library in self.given if not library.words)]

    def loaded(self, paths):
        found = []
        for path in paths:
            try:
                found.append(load(path))
            except LibraryError as error:
                self.unattached.append(str(error))
        return found

    def begin(self, names, places=False):
        """جس لائبریری کا کوئی لفظ پروگرام میں اتنے ہی فریقوں کے ساتھ آیا ہو، اور پروگرام نے اس کی اپنی تعریف نہ لکھی ہو، وہ شروع
        ہو جاتی ہے۔ places: نقطے کے ساتھ حرف ہے، جیسے (س، 4) = (3، 4)، اس کا حساب بھی وہی لائبریری جانتی ہے۔"""
        names = {name.text: name for name in names if name.job is Job.RELATION and not name.defined}

        def used(words):
            return any(text in words and names[text].sides == int(words[text]) for text in names) or bool(places and words)
        if not names and not places:
            return []
        libraries = (self.loaded(path for path in library_files() if used(words_in(path))) if self.given is None else
                     [library for library in self.given if used(library.words)])
        return [library.begin(self, library, {text: name for text, name in names.items() if text in library.words})
                for library in libraries]

    def ask_words(self, meaning):
        """«2 بشرٌ + 3 فرسٌ ؟»، «بشرٌ ÷ حييٌ ؟»، «2 مترٌ + 30 سنمٌ ؟»"""
        line, asked = meaning.line, tidy(meaning.asked)
        notes, proof, whole_number, about = [], None, None, None
        try:
            found = self.value_of(asked)
            match found:
                case Group(counts_):
                    many, genus = self.total(found)
                    amount = number(many)
                    term = Quantity(amount, genus) if isinstance(amount, Number) else Arithmetic("×", amount, genus)
                    about = near(amount)
                    if len(counts_) > 1:
                        notes.append(f"الگ الگ: {'، '.join(self.shown(Group({k: n})) for k, n in counts_.items())}")
                        proof = self.all_of([*(plain(Form.ALL, kind, genus) for kind in counts_ if not genus.builtin),
                                             *self.count_overlap(list(counts_))])
                    about = about and f"{about} {genus.text}"
                case Kinds(parts):
                    term = self.name_kinds(parts)
                    match asked:
                        case Arithmetic("÷", Name() as kind, _):
                            proof = self.all_of([plain(Form.ALL, kind, part) for part, _ in inside(term)
                                                 if isinstance(part, Name) and not part.builtin])
                case Measure(amount, dims):
                    # «2 مترٌ ؟» کا جواب لکھی ہوئی اکائی ہی میں
                    term = self.measure_term(found, asked.kind if isinstance(asked, Quantity) else self.preferred(asked))
                    if not dims:
                        whole_number, about = exact(term), near(term)
                    elif isinstance(term, Quantity):
                        about = near(term.count) and f"{near(term.count)} {term.kind.text}"
        except Undecided as why:
            return self.verdict(meaning, answer=Answer.UNKNOWN, notes=(str(why),))
        except (Mixed, NoAnswer) as why:
            return self.verdict(meaning, answer=Answer.LATER, notes=(str(why) or "یہ حساب نہیں نکلا",))
        self.values.append(Value(line, term_text(meaning.asked), whole_number, term_text(term), about))
        if about:
            notes.append(f"تقریباً {about}")
        modality = self.modality_of(self.bases(proof.lines)) if proof else ""
        return updated(self.verdict(meaning, answer=Answer.FOUND, proof=proof, notes=tuple(notes), modality=modality),
                       facts=(Same(asked, term),))

    # غلط بات کی وجہ، عددوں کے ساتھ

    def because(self, meaning, lines, proof):
        """بات غلط نکلی: کون سا حساب کتنا بنتا ہے۔ برابری کی بات نہ ہو تو خالی۔"""
        match meaning.gates[0]:
            case Same(left, right):
                lightest = self.settled(lines, tidy(left), tidy(right))
                return self.not_equal(left, right, lightest(left), lightest(right))
            case Nand(Same(left, right), None):
                answer = self.settled(lines, tidy(left), tidy(right))(left)
                if is_number(answer, calc):
                    left = right if is_number(tidy(left), calc) else left
                    return f"{self.name(left, answer)} {with_near(answer)} ہی ہے"
            case Holds() | Nand(Holds(), None) if why := next(filter(None, (
                    library.because(meaning.gates[0]) for library in self.speaking)), None):
                return why
            case (Holds() as node) | Nand(Holds() as node, None) if counts(node):
                lightest = self.settled(lines, *map(tidy, node.sides))
                return self.compared(*(node.sides[::-1] if node.turned else node.sides), lightest)
            case ForAll() as node if any(isinstance(part, Same) or counts(part) for part, _ in inside(node)):
                letters, body = [], node
                while isinstance(body, ForAll):
                    letters.append(body.variable.letter)
                    body = body.body
                for things in islice(chosen_things(tidy(node), proof), 3):
                    if any(isinstance(thing, Witness) for thing in things):
                        continue                    # «بعض» کی مثالی چیز عدد نہیں
                    things = [Number("1", None) if isinstance(thing, Variable) else thing for thing in things]   # «ہر» پر ثابت تو 1 پر بھی
                    one = tidy(node)
                    for thing in things:
                        one = put(one.body, thing)
                    if len(things) == len(letters) and self.decide(lines, opposite(one)).proof:
                        chosen = "، ".join(f"{letter} = {term_text(thing)}" for letter, thing in zip(letters, things))
                        return f"اس کا مطلب ہے کہ ہر {'، '.join(letters)} کے لیے یہی ہو، مگر {chosen} پر یہ غلط ہے"
                return f"اس کا مطلب ہے کہ ہر {'، '.join(letters)} کے لیے یہی ہو، اور یہ نہیں ہو سکتا"
        return ""

    def not_equal(self, left, right, one, two):
        if not (is_number(one, calc) and is_number(two, calc)):
            return ""
        fixed = is_number(tidy(left), calc), is_number(tidy(right), calc)
        if all(fixed):
            return f"{term_text(one)} اور {term_text(two)} ایک {'جگہ' if isinstance(one, Listed) else 'عدد'} نہیں"
        if fixed[0]:
            left, right, one, two = right, left, two, one
        if any(fixed):
            return f"{self.name(left, one)} {with_near(one)} ہے، {term_text(two)} نہیں"
        return f"{self.name(left, one)} {with_near(one)} ہے اور {self.name(right, two)} {with_near(two)}"

    def compared(self, left, right, lightest):
        """2 + 3 < 4 پر: «2 + 3 کا جواب 5 ہے اور 5، 4 سے بڑا ہے»"""
        one, two = lightest(left), lightest(right)
        if not (is_number(one, calc) and is_number(two, calc)):
            return ""
        said = [f"{self.name(side, answer)} {with_near(answer)} ہے" for side, answer in ((left, one), (right, two)) if tidy(side) != answer]
        how = "کے برابر" if one == two else "سے چھوٹا" if calc(less(one, two)) else "سے بڑا"
        return " اور ".join(filter(None, ("، ".join(said), f"{term_text(one)}، {term_text(two)} {how} ہے")))

    @staticmethod
    def name(term, answer):
        return f"{term_text(term)} {'کی جگہ' if isinstance(answer, Listed) and isinstance(term, Individual) else 'کی قیمت' if isinstance(term, NAMES) else 'کا جواب'}"

    def against(self, meaning, proof):
        because = self.because(meaning, self.closed, proof)
        if not because:
            return super().against(meaning, proof)
        lines = self.bases(proof.lines)
        hint = "۔ کسی ایک نامعلوم کی بات ہو تو شروع میں فرضٌ لکھیں" if isinstance(meaning.gates[0], ForAll) else ""
        return f"حساب غلط ہے: {f'سطر {numbers(lines)} سے ' if lines else ''}{because}{hint}"

    def why_not(self, line, fact, above, found):
        answer, notes, against = super().why_not(line, fact, above, found)
        because = self.because(self.now, above, against) if against else ""
        return answer, (because,) if because else notes, against

    def question(self, meaning):
        if words := self.statement_of(self.facts[meaning.line][0]):
            return self.question_words(meaning, *words)
        found = super().question(meaning)
        if found.answer is Answer.LATER and (idle := self.idle()):
            whole_book, self.closed = self.closed, {line: facts for line, facts in self.closed.items() if line not in idle}
            found, self.closed = super().question(meaning), whole_book
        if found.answer is Answer.NO and (because := self.because(meaning, self.closed, found.proof)):
            return updated(found, notes=(because, *found.notes))
        if found.answer is Answer.UNKNOWN and (missing := self.missing(meaning)) and not self.hints(
                meaning.line, *self.facts[meaning.line], self.closed):
            return updated(found, notes=missing + self.dropped_above(meaning.line))
        if found.answer is Answer.LATER:
            return updated(found, notes=found.notes + self.dropped_above(meaning.line))
        return found

    def idle(self):
        """وہ سطریں جو بغیر کسی اور سطر کے ثابت ہیں، جیسے س + ص = ص + س۔ ان سے کوئی نئی خبر نہیں ملتی، اس لیے جواب نہیں روکتیں۔"""
        return {line for line, facts in self.closed.items() if any(counts(part) for fact in facts for part, _ in inside(fact))
                and all(self.decide({}, fact).proof for fact in facts)}

    # قیمت نہ ملے تو وجہ

    def missing(self, meaning):
        """جن کانسٹنٹ کی قیمت معلوم نہیں، ان کی خبر۔"""
        nodes = [meaning.asked] if meaning.asked else [
            node for fact in self.facts[meaning.line] for node, _ in inside(unfold(fact, self.meanings))
            if isinstance(node, Same) and any(isinstance(part, (*COUNTED, Number)) for part, _ in inside(node))]
        letters = self.unknown(nodes)
        if not letters:
            return ()
        opened = self.settled({**self.closed, **self.open}, *letters)
        return tuple(
            f"{letter.letter} کی قیمت صرف فرضٌ میں ہے، سوال کا جواب فرض سے نہیں دیا جاتا" if is_number(opened(letter), calc)
            else f"{letter.letter} عدد نہیں، {term_text(opened(letter))} ہے" if isinstance(opened(letter), Individual)
            else f"{letter.letter} کی ایک قیمت طے نہیں، {' یا '.join(map(term_text, both))} ہے" if (both := self.answers(self.closed, letter))
            else f"{letter.letter} کی قیمت معلوم نہیں۔ اوپر لکھیں، جیسے {letter.letter} = 5" for letter in letters)

    def unknown(self, nodes):
        """وہ کانسٹنٹ جن کی قیمت لکھنے سے nodes کی قیمت نکل آئے۔ ا = ب + 1 ہو تو ا کے لیے ب چاہیے۔"""
        def constants(node):
            return list(dict.fromkeys(part for part, _ in inside(node) if isinstance(part, Constant)))
        first = list(dict.fromkeys(letter for node in nodes for letter in constants(node)))
        if not first:
            return []
        equal = [(one, other) for fact, *_ in self.closed.values() if isinstance(fact, Same)
                 for one, other in ((fact.left, fact.right), (fact.right, fact.left))]
        waiting, seen, found = list(first), set(), []
        while waiting:
            letter = waiting.pop(0)
            if letter in seen:
                continue
            seen.add(letter)
            if is_number(self.settled(self.closed, letter)(letter), calc):
                continue
            behind = [part for one, other in equal if one == letter and letter not in constants(other) for part in constants(other)]
            if behind:
                waiting = behind + waiting
            else:
                found.append(letter)
        return found or [letter for letter in first if not is_number(self.settled(self.closed, letter)(letter), calc)]

    def later(self, line, fact, above):
        """طے نہ ہونے کی وجہ۔ وہ حساب اسی سطر کا ہے یا اوپر کی کسی سطر کا۔"""
        facts = {line: (fact,), **self.base(related(above, fact))}
        if self.speaks(facts) and (why := next(filter(None, (
                library.reason([fact for facts in facts.values() for fact in facts], not whole_fact(fact))
                for library in self.speaking)), None)):
            return why,
        sums = [(at, part) for at, facts in facts.items() for one in facts
                for part, _ in inside(count_in(unfold(one, self.meanings), calc)) if counts(part) and not has_names(part)]
        letters = dict.fromkeys(part.letter for _, one in sums for part, _ in inside(one)
                                if whole(one) and isinstance(part, (Constant, Variable)))
        if letters or any(not whole(part) for _, part in sums):
            asked = f"{' اور '.join(letters)} کی قیمت معلوم ہوئے بغیر یہ حساب طے نہیں ہوا" if letters else "یہ حساب ہر عدد کے بارے میں ہے"
            if self.unattached and not self.libraries:
                return f"{asked}۔ {self.unattached[0]}",
            if not self.libraries:
                return f"{asked}۔ اس کے لیے الجبرا کی لائبریری چاہیے: algebra.py کو باقی فائلوں کے ساتھ رکھیں",
            return f"{asked}۔ {self.reason(facts, not whole_fact(fact)) or 'لائبریری بھی اسے طے نہیں کر سکی'}",
        for at, part in sums:
            where = "یہ حساب" if at == line else f"سطر {at} کا حساب"
            if nested(part):
                return f"{where} جذر کے اندر جذر کا ہے، یہ ابھی نہیں نکلتا",
            if any(isinstance(one, Pi) for one, _ in inside(part)):
                return f"{where} π والے جوڑ سے تقسیم یا اس کے جذر کا ہے، جیسے 1 ÷ (1 + π)، یہ ابھی نہیں نکلتا",
            if calc(part) is not None:
                continue
            return f"{where} بہت بڑے عدد تک جاتا ہے۔ {LONGEST} سے زیادہ ہندسوں کا حساب نہیں ہوتا",
        return "حساب کی وجہ سے نہ یہ بات ثابت ہوئی نہ اس کا الٹ",

    def reason(self, facts, every=False):
        """لائبریری سے پوچھنا کہ ان باتوں سے بات طے کیوں نہ ہوئی۔ اسے بھی پتا نہ ہو تو خالی۔"""
        said = [opened(one) for facts in facts.values() for one in facts]
        return next(filter(None, (library.reason(said, every) for library in self.libraries)), "")

    def ask(self, meaning):
        """قیمت کا سوال۔ «س ؟» میں س وہی نامعلوم ہے جو فرضٌ میں ہے، اس لیے جواب کھلے ثبوت سے آتا ہے، اور إذنْ کی طرح
        اس کے بعد والا فرضٌ نیا ثبوت شروع کرتا ہے۔ کانسٹنٹ کی قیمت فرض سے نہیں بتائی جاتی۔"""
        if self.has_words(meaning.asked):
            return self.ask_words(meaning)
        line, asked, lines = meaning.line, tidy(meaning.asked), self.closed
        if variables(asked):
            self.concluded, lines = True, {**self.closed, **self.open}
        answers = self.answers(lines, asked)
        if answers == [] and variables(asked):
            return self.no_number(meaning, asked)
        if answers:
            fact = Same(asked, answers[-1])
            for answer in reversed(answers[:-1]):
                fact = Nand(opposite(Same(asked, answer)), opposite(fact), either=True)
            proof = self.decide(lines, fact).proof
            if proof:
                about = " یا ".join(near(answer) or term_text(answer) for answer in answers) if any(map(near, answers)) else None
                self.values.append(Value(line, term_text(meaning.asked), exact(answers[0]) if len(answers) == 1 else None,
                                         " یا ".join(map(term_text, answers)), about))
                return updated(self.verdict(meaning, answer=Answer.FOUND, proof=proof,
                                            notes=(f"تقریباً {about}",) if about else ()), facts=(fact,))
        if found := self.squeezed(lines, asked):
            low, high, fact, proof = found
            about = near_between(low, high)
            self.values.append(Value(line, term_text(meaning.asked), None, f"{term_text(low)} اور {term_text(high)} کے بیچ", about))
            return updated(self.verdict(meaning, answer=Answer.FOUND, proof=proof, notes=(
                f"تقریباً {about}۔ اس کی پوری قیمت نہیں لکھی جا سکتی، یہ ان دو عددوں کے بیچ ہے",)), facts=(fact,))
        return self.verdict(meaning, **self.no_value(line, asked, meaning))

    def squeezed(self, lines, asked):
        """پوری قیمت نہ نکلے مگر معلوم ہو کہ asked دو بہت قریب عددوں کے بیچ ہے، جیسے sin 20، تو (نیچے، اوپر، بات، ثبوت)، ورنہ None۔"""
        branch = self.gathered(lines, asked) if self.speaking else None
        answer = branch and branch.lightest(asked)
        lows = [fact.sides[0] for fact in branch.known if isinstance(fact, Holds) and counts(fact) and fact.sides[1] == answer] if branch else ()
        highs = [fact.sides[1] for fact in branch.known if isinstance(fact, Holds) and counts(fact) and fact.sides[0] == answer] if branch else ()
        for low, high in product(lows, highs):
            if near_between(low, high):
                fact = opposite(Nand(less(low, asked), less(asked, high)))
                proof = self.decide(lines, fact).proof
                return proof and (low, high, fact, proof)
        return None

    def no_number(self, meaning, asked):
        """فرض پر پورا اترنے والا کوئی عدد نہیں، اور اس کا ثبوت۔"""
        line, together = meaning.line, None
        for fact, in reversed(self.assumed.values()):
            together = fact if together is None else opposite(Nand(fact, together))
        proof = together and self.decide(self.closed, opposite(together)).proof
        if not proof:
            return self.verdict(meaning, answer=Answer.LATER, notes=self.later(line, Same(asked, asked), {**self.closed, **self.open}))
        self.values.append(Value(line, term_text(meaning.asked), None, NO_NUMBER, None))
        return updated(self.verdict(meaning, answer=Answer.FOUND, proof=proof,
                                    notes=("جو فرض کیا وہ کسی عدد پر سچ نہیں",)), facts=(opposite(together),))

    def no_value(self, line, asked, meaning):
        free = variables(asked)
        if free and not any(set(free) & set(variables(fact)) for facts in self.open.values() for fact in facts):
            letter = free[0].letter
            return {"answer": Answer.UNKNOWN,
                    "notes": (f"{letter} کے بارے میں اوپر کوئی فرضٌ نہیں۔ پہلے لکھیں، جیسے فرضٌ {letter} + 3 = 7",
                              *self.dropped_above(line))}
        if free:
            above = {**self.closed, **self.open}
            two = self.two_values(above, asked)
            if two is not None:
                like = f"، {' بھی ہو سکتی ہے اور '.join(map(term_text, two))} بھی" if two else ""
                facts = self.base(related(above, Same(asked, asked)))
                alone = {letter for one in facts.values() for fact in one for letter in variables(fact)} == set(free)
                equation = alone and any(isinstance(fact, Same) and variables(fact) for one in facts.values() for fact in one)
                why = self.reason(facts) if equation else ""        # مساوات کی سب قیمتیں نکل سکتی تھیں، نہ نکلیں تو کیوں
                return {"answer": Answer.UNKNOWN,
                        "notes": (f"{term_text(asked)} کی ایک قیمت طے نہیں ہوتی{like}",
                                  *([f"سب قیمتیں ابھی نہیں نکلیں۔ {why}"] if why else ()), *self.dropped_above(line))}
            return {"answer": Answer.LATER, "notes": self.later(line, Same(asked, asked), above) + self.dropped_above(line)}
        below = {m.line: self.facts[m.line] for m in self.lines if m.role is Role.CLAIM and m.line > line}
        answer = self.settled({**self.closed, **below}, asked)(asked)
        needed = is_number(answer, calc) and self.needed(self.closed, below, Same(asked, answer))
        if needed:
            return {"answer": Answer.UNKNOWN,
                    "notes": (f"یہ قیمت سطر {numbers(needed)} سے نکلتی ہے، مگر وہ نیچے ہے۔ اسے اس سطر سے اوپر لکھیں",)}
        missing = self.missing(meaning)
        if missing and self.can_vary(asked):
            return {"answer": Answer.UNKNOWN, "notes": missing + self.dropped_above(line)}
        return {"answer": Answer.LATER,
                "notes": self.later(line, Same(asked, asked), self.closed) + self.dropped_above(line)}

    def two_values(self, lines, asked):
        """دو الگ قیمتیں جن میں سے ہر ایک کے ساتھ سب سطریں سچ رہتی ہیں۔ ایک قیمت طے نہ ہو مگر وہ عدد بھی نہ ہوں تو خالی،
        پتا نہ چلے تو None۔"""
        first = self.example(lines, Nand(Same(asked, asked), None))
        if not first or not is_number(one := world_value(asked, first[1]), calc):
            return () if first else None
        second = self.example(lines, Same(asked, one))
        if not second or not is_number(two := world_value(asked, second[1]), calc):
            return () if second else None
        return one, two

    def can_vary(self, asked):
        """اوپر کی سطروں سے asked کی ایک قیمت طے نہیں ہوتی: وہ ایک مثال میں کچھ ہے اور دوسری میں کچھ اور۔"""
        above = {part for facts in self.closed.values() for fact in facts for part, _ in inside(fact)}
        lines = self.closed
        if not above.intersection(self.unknown([asked])):   # جس حرف کا اوپر ذکر ہی نہیں اسے «ہر» والی باتیں نہیں روکتیں
            lines = {line: facts for line, facts in lines.items() if all(whole_fact(fact) for fact in facts)}
        first = self.example(lines, Nand(Same(asked, asked), None))
        one = first and world_value(asked, first[1])
        return bool(first) and (not is_number(one, calc) or bool(self.example(lines, Same(asked, one))))


def nested(term):
    """جذر کے اندر ایسا عدد ہے جس میں خود جذر رہ جاتا ہے، جیسے √(1 + √2)"""
    return any(isinstance(part, Root) and exact(part.value) is None and calc(part.value) for part, _ in inside(term))


def chosen_things(fact, proof):
    """ثبوت میں «ہر» والی بات جن چیزوں پر رکھی گئی، جیسے س کی جگہ 0"""
    if not isinstance(fact, ForAll):
        yield ()
        return
    for step in proof.steps:
        if step.rule is Rule.ONE and proof.steps[step.uses[0]].fact == fact:
            for rest in chosen_things(step.fact, proof):
                yield step.extra, *rest
        elif step.rule is Rule.SOME and step.fact == opposite(fact):     # «بعض س پر نہیں» سیدھا ایک چیز سے بنا
            body = opposite(proof.steps[step.uses[0]].fact)
            for rest in chosen_things(body, proof):
                yield step.extra, *rest


def evaluate(source, libraries=None):
    """پوری عبارت لیتا ہے، Evaluated دیتا ہے۔ اگلا مرحلہ یہی بلائے گا۔
    libraries: Library کی فہرست۔ نہ دی جائے تو جو لائبریریاں ساتھ رکھی ہوں وہ خود جڑ جاتی ہیں۔"""
    elaborated = elaborate(source)
    court = Evaluator(elaborated, libraries)
    court.run()
    return Evaluated(court.verdicts, elaborated.names,
                     sorted(elaborated.errors + court.errors, key=lambda error: (error.line, error.piece)), court.values)


if __name__ == "__main__":
    main(evaluate)
