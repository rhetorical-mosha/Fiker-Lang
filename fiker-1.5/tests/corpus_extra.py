"""دو اضافی حصے۔  python3 -I corpus_extra.py <نتیجے کا فولڈر>

  b…  19 ہندسوں کے آس پاس کے عدد: 2^31، 2^32، 2^63، 2^64 سے ایک کم، برابر، ایک زیادہ، مثبت اور منفی (600 پروگرام، بیج 2)
  u…  عدد اور ناپ: کسر، اعشاریہ، جذر، π، اکائیاں اور ان کے ضربیے (2000 پروگرام، بیج 3)
"""
import random, sys
from pathlib import Path

out = Path(sys.argv[1])
out.mkdir(parents=True, exist_ok=True)
MINUS = "−"

# ---------------- حد والے عدد
EDGES = [2 ** k + d for k in (31, 32, 63, 64) for d in (-1, 0, 1)]
r = random.Random(2)


def written(n):
    return f"({MINUS}{-n})" if n < 0 else str(n)


def edge():
    return r.choice(EDGES) * r.choice((1, -1))


def near():
    return r.choice((edge(), edge(), r.choice((1, -1, 2, -2, 3, 7, 10, 0)), 3037000499, 3037000500, 46341, 65536))


def big_line():
    a, b, c = edge(), near(), near()
    x, y, z = written(a), written(b), written(c)
    d = written(b if b else 3)
    forms = [
        f"{x} + {y} ؟", f"{x} {MINUS} {y} ؟", f"{x} × {y} ؟", f"{x} ÷ {d} ؟", f"{y} ÷ {x} ؟",
        f"{x} + {y} {MINUS} {y} ؟", f"{x} × {y} ÷ {d} ؟" if b else f"{x} × 0 ؟",
        f"{x} + {y} = {written(a + b)} ؟", f"{x} × {y} = {written(a * b)} ؟", f"{x} × {y} = {written(a * b + 1)} ؟",
        f"{x} < {y} ؟", f"{x} + 1 < {x} ؟", f"{x} {MINUS} 1 ≤ {y} ؟", f"{x} × {y} > {z} ؟", f"{x} ≥ {y} + {z} ؟",
        f"{x}^2 ؟", f"{x}^2 {MINUS} {written(a * a - 1)} ؟", f"√({x} × {x}) ؟", f"√({abs(a)}) × √({abs(a)}) ؟",
        f"1 ÷ {x} + 1 ÷ {d} ؟", f"{x} ÷ {d} × {d} = {x} ؟", f"({x} + {y}) × {z} ؟",
        f"65536^4 {MINUS} {x} ؟", f"{x} × π {MINUS} {x} × π ؟", f"{x}.5 + 0.5 ؟" if a > 0 else f"{x} + 0.5 ؟",
    ]
    return r.choice(forms)


def big_program():
    if r.random() < .12:        # ثبوت کے ساتھ: مساوات اور ترتیب
        a, b = edge(), near()
        head = r.choice((f"فرضٌ س + {written(b)} = {written(a)}\nإذنْ س = {written(a - b)}\nس = {written(a - b)} ؟",
                         f"فرضٌ {written(a)} × س = {written(a * b)}\nإذنْ س = {written(b)}",
                         f"فرضٌ س > {written(a)}\nإذنْ س > {written(a - 1)}\nس > {written(b)} ؟",
                         f"فرضٌ س + ص = {written(a)}\nفرضٌ ص = {written(b)}\nس = {written(a - b)} ؟"))
        return head
    return "\n".join(big_line() for _ in range(r.randint(1, 6)))


# ---------------- عدد اور ناپ
u = random.Random(3)
UNITS = ["سنمٌ : طولٌ", "مترٌ = 100 × سنمٌ", "كلمٌ = 1000 × مترٌ", "غرمٌ : وزنٌ", "كغمٌ = 1000 × غرمٌ"]
LENGTHS, WEIGHTS = ("سنمٌ", "مترٌ", "كلمٌ"), ("غرمٌ", "كغمٌ")


def num():
    kind = u.randrange(8)
    if kind == 0:
        return f"{u.randint(1, 99)} ÷ {u.randint(1, 12)}"
    if kind == 1:
        return f"{u.randint(0, 99)}.{u.randint(1, 999)}"
    if kind == 2:
        return f"√{u.choice((2, 3, 4, 8, 12, 18, 27, 50, 72, 100))}"
    if kind == 3:
        return u.choice(("π", "2 × π", "π ÷ 2", "3 × π"))
    if kind == 4:
        return f"{MINUS}{u.randint(1, 30)}"
    return str(u.randint(0, 120))


def plain():
    text = num()
    for _ in range(u.randint(0, 3)):
        text = f"{text} {u.choice(('+', MINUS, '×', '÷'))} {num()}"
    if u.random() < .2:
        text = f"({text})^{u.randint(2, 4)}"
    return text


def amount(units):
    value = num()
    if " " in value:
        value = f"({value})"
    return f"{value} {u.choice(units)}"


def quantity():
    units = u.choice((LENGTHS, LENGTHS, WEIGHTS))
    text = amount(units)
    for _ in range(u.randint(0, 3)):
        roll = u.random()
        if roll < .6:
            text = f"{text} {u.choice(('+', MINUS))} {amount(units)}"
        elif roll < .8:
            text = f"({text}) {u.choice(('×', '÷'))} {u.randint(1, 9)}"
        elif roll < .9:
            text = f"({text}) × {amount(units)}"
        else:
            text = f"{text} {u.choice(('+', MINUS, '÷'))} {amount(u.choice((LENGTHS, WEIGHTS)))}"   # بے میل بھی
    return text, units


def measure_line():
    roll = u.random()
    if roll < .3:
        left = plain()
        if u.random() < .5:
            return f"{left} ؟"
        return f"{left} {u.choice(('=', '<', '>', '≤', '≥', '≠'))} {plain()} ؟"
    text, units = quantity()
    if roll < .6:
        return f"{text} ؟"
    if roll < .85:
        return f"{text} {u.choice(('=', '<', '>', '≤', '≥'))} {amount(units)} ؟"
    a, b = u.randint(1, 50), u.randint(1, 50)
    unit = u.choice(units)
    return u.choice((f"{a} {unit} + {b} {unit} = {a + b} {unit} ؟", f"{a} {unit} × {b} = {a * b} {unit} ؟",
                     f"فرضٌ س + {a} {unit} = {a + b} {unit}\nإذنْ س = {b} {unit}",
                     f"فرضٌ {a} × س = {a * b} {unit}\nإذنْ س = {b} {unit}"))


def measure_program():
    return "\n".join(UNITS + [measure_line() for _ in range(u.randint(1, 5))])


for i in range(600):
    (out / f"b{i:05}.txt").write_text(big_program(), encoding="utf-8")
for i in range(2000):
    (out / f"u{i:05}.txt").write_text(measure_program(), encoding="utf-8")
print("اضافی پروگرام: حد والے عدد 600، عدد اور ناپ 2000")
