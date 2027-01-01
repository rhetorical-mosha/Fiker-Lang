"""جانچ کے پروگرام بناتا ہے۔  python3 -I corpus.py <Python والا فولڈر> <ٹیسٹوں کا فولڈر> <نتیجے کا فولڈر>

تین حصے:
  t…  Python کے ٹیسٹ چلا کر ہر وہ پوری لکھائی پکڑی جاتی ہے جو Lexer تک پہنچی (کئی سطروں والے پروگرام سالم رہتے ہیں)
  f…  misal.txt اور sample.txt
  r…  3000 بے ترتیب پروگرام: اوپر والوں کی 1 سے 6 سطریں ملا کر، پھر 1 سے 6 حرف ڈال، مٹا یا بدل کر (بیج 1)
"""
import io, random, sys, unittest, contextlib
from pathlib import Path

ref, tests, out = Path(sys.argv[1]).resolve(), Path(sys.argv[2]).resolve(), Path(sys.argv[3])
out.mkdir(parents=True, exist_ok=True)
sys.path[:0] = [str(ref), str(tests)]

import lexer
MOST = 100              # ایک ٹیسٹ سے زیادہ سے زیادہ اتنے پروگرام (کچھ ٹیسٹ لاکھوں ٹکڑے بناتے ہیں)
seen, current = {}, [None]
original = lexer.Lexer.__init__


def recording(self, source):
    seen.setdefault(current[0], {})[source] = None
    original(self, source)


lexer.Lexer.__init__ = recording
class Result(unittest.TextTestResult):
    def startTest(self, test):
        current[0] = test.id()
        super().startTest(test)


names = [p.stem for p in sorted(tests.glob("test_*.py")) if p.stem not in ("test_geometry", "test_fiker")]
with contextlib.redirect_stdout(io.StringIO()), contextlib.redirect_stderr(io.StringIO()):
    result = unittest.TextTestRunner(stream=io.StringIO(), resultclass=Result).run(unittest.defaultTestLoader.loadTestsFromNames(names))
print(f"Python ٹیسٹ: {result.testsRun} چلے، {len(result.failures) + len(result.errors)} فیل")

captured = {}
for group in seen.values():
    group = [p for p in group if p.strip()]
    if len(group) > MOST:
        group = [group[i * len(group) // MOST] for i in range(MOST)]
    captured.update(dict.fromkeys(group))
captured = list(captured)
files = [(tests / n).read_text(encoding="utf-8") for n in ("misal.txt", "sample.txt") if (tests / n).exists()]
lines = [l for p in captured + files for l in p.splitlines() if l.strip()]
random.seed(1)
extra = ("ابتثجحخدذرزسشصضطظعغفقكلمنهويکیہةأإآؤئىءگ"
         "\u064b\u064c\u064d\u064e\u064f\u0650\u0651\u0652\u0653\u0654\u0655\u0670 0123456789۰۱۲()'\"+−×÷^√π=<>≤≥≠:،؛؟?.#-*/")
mixed = []
for _ in range(3000):
    chars = list("\n".join(random.choice(lines) for _ in range(random.randint(1, 6))))
    for _ in range(random.randint(1, 6)):
        at, roll = random.randrange(len(chars) + 1), random.random()
        if roll < .5:
            chars.insert(at, random.choice(extra))
        elif roll < .75 and chars:
            del chars[min(at, len(chars) - 1)]
        elif chars:
            chars[min(at, len(chars) - 1)] = random.choice(extra)
    mixed.append("".join(chars))

for letter, group in (("t", captured), ("f", files), ("r", mixed)):
    for i, program in enumerate(group):
        (out / f"{letter}{i:05}.txt").write_text(program, encoding="utf-8")
print(f"پروگرام: ٹیسٹوں سے {len(captured)}، فائلیں {len(files)}، بے ترتیب {len(mixed)}")
