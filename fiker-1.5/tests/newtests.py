"""درستیوں کے نئے ٹیسٹ (پلان کی «کام تب پورا» والی شرطیں)۔

python3 -I newtests.py <Python والا فولڈر> <C کا fiker> <کام کا فولڈر>
"""
import os, random, re, subprocess, sys, tempfile, resource
from pathlib import Path

ref, fiker, work = (Path(a).resolve() for a in sys.argv[1:4])
work.mkdir(parents=True, exist_ok=True)
failed = []


def check(name, good, detail=""):
    if not good:
        failed.append(name)
        print(f"  فیل: {name} {detail[-600:]}")


def write(name, text):
    (work / name).write_text(text + "\n", encoding="utf-8")


def run(command, name, timeout=120, stdin=None):
    p = subprocess.run(command + ([name] if name else []), cwd=work, capture_output=True, timeout=timeout, input=stdin)
    return p.returncode, p.stdout.decode("utf-8", "replace"), p.stderr.decode("utf-8", "replace")


def c(name, *limits, **kw):
    return run([str(fiker)] + [x for l in limits for x in ("--limit", l)], name, **kw)


def py(name, **kw):
    return run([sys.executable, str(ref / "fiker.py")], name, **kw)


def same(name, label):
    a, b = py(name), c(name)
    check(label, a[:2] == b[:2], f"\nPython: {a[1][-300:]}\nC: {b[1][-300:]}{b[2]}")


def chain(n, sign):
    return f" {sign} ".join(["1"] * n)


print("== 1۔ لمبا حساب")
for n in (149, 150, 151, 152, 200, 300, 400):
    for i, sign in enumerate("+−×÷"):
        write(f"s{n}_{i}.txt", chain(n, sign) + " ؟")
        same(f"s{n}_{i}.txt", f"{n} ٹکڑے {sign}")
for n in (1000, 5000, 20000, 100000):
    write(f"long{n}.txt", chain(n, "+") + " ؟\n2 + 2 ؟")
    for limits in ((), ("parse_depth=0",), ("depth=5", "parse_depth=0")):
        code, out, err = c(f"long{n}.txt", *limits, timeout=600)
        check(f"{n} ٹکڑے {limits}", code == 0, f"code={code} {err}")

print("== 2۔ بہت بریکٹ")
for n in (3000, 20000):
    write(f"b{n}.txt", "(" * n + "1" + ")" * n + " ؟\n2 + 2 ؟")
    write(f"r{n}.txt", "√" * n + "1 ؟")
    write(f"i{n}.txt", "إنْ " * n + "س = 1")
    for name in (f"b{n}.txt", f"r{n}.txt", f"i{n}.txt"):
        for limits in (("depth=5", "parse_depth=0"), ("parse_depth=0",), ()):
            code, out, err = c(name, *limits)
            check(f"{name} {limits}", code == 0 and "بریکٹ یا شرطیں" in out + "" or code == 0 and "ایرر" in out,
                  f"code={code} {err} {out[-200:]}")

print("== 3۔ depth")
mixed = ["'زيد' : فردٌ", "بشرٌ : نوعٌ", "'زيد' بشرٌ", "'زيد' بشرٌ ؟", "2 + 3 × 4 ؟", "((((1 + 2)))) ؟", "س + 1 = 3 ؟",
         chain(60, "+") + " ؟", chain(600, "×") + " ؟"]
write("d.txt", "\n".join(mixed))
base = py("d.txt")
for depth in (1, 5, 20, 50, 200, 1000, 0):
    code, out, err = c("d.txt", f"depth={depth}", "parse_depth=0")
    check(f"depth={depth}", code == 0 and not err, f"code={code} {err}")
    print(f"  depth={depth}: «حد لگی» {out.count('حد لگی')} بار")

print("== 4۔ میموری کی حد")
ordered = ["س < ص", "ص < ع"]
order_proof = [f"فرضٌ س{'' } < ص"]
heavy = {
    "power": "3^200000 ؟",
    "sum": chain(5000, "+") + " ؟",
    "product": " × ".join(["99999999999999999999"] * 3000) + " ؟",
    "order": "\n".join(["اجلٌ : نوعٌ"] + [f"'{chr(0x628 + i)}ا' : فردٌ" for i in range(8)]),
}
heavy["nested"] = "((" * 60 + "س + ص" + "))" * 60 + " = 5 أوْ س = 1 ؟"
heavy["logic"] = "\n".join(["بشرٌ : نوعٌ", "حيوانٌ : نوعٌ", "جسمٌ : نوعٌ", "كللُ بشرٍ حيوانٌ", "كللُ حيوانٍ جسمٌ",
                            "كللُ بشرٍ جسمٌ ؟", "بعضُ جسمٍ بشرٌ ؟", "س + ص + ع = 6 أوْ س = ص ؟"])
for name, text in heavy.items():
    write(f"m_{name}.txt", text + "\n2 + 2 ؟")
    for mb in (8, 10, 12, 16, 20, 30, 50, 80, 100, 150, 200):
        code, out, err = c(f"m_{name}.txt", f"memory={mb * 1000000}", "parse_depth=0", timeout=300)
        tail = out.split("2 + 2 ؟")[-1]
        stopped = out.startswith("حد لگی")
        check(f"memory {name} {mb}MB", code == 0 and not err and (stopped or re.search(r"\n  4\n", tail) is not None),
              f"code={code} {err} {out[:200]} … {tail[:200]}")


def peak(name, *limits):
    p = subprocess.Popen([str(fiker)] + [x for l in limits for x in ("--limit", l)] + [name], cwd=work,
                         stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    _, status, usage = os.wait4(p.pid, 0)
    p.returncode = os.waitstatus_to_exitcode(status)
    return p.returncode, usage.ru_maxrss // 1024


print("== 5۔ سو بھاری سطریں")
for name, line in (("power", "3^20000 + {i} ؟"), ("sum", chain(600, "+") + " + {i} ؟"),
                   ("big", " × ".join(["99999999999999999999"] * 200) + " × {i} ؟")):
    sizes = []
    for count in (1, 10, 100):
        write(f"h_{name}{count}.txt", "\n".join(line.format(i=i + 2) for i in range(count)))
        code, mb = peak(f"h_{name}{count}.txt", "parse_depth=0")
        check(f"100 بھاری {name} {count}", code == 0, f"code={code}")
        sizes.append(mb)
    print(f"  {name}: 1، 10، 100 سطریں = {sizes} MB")

print("== میموری ختم ہونے پر کوئی غلط جواب نہ بنے")
def blocks(out):
    return [b.split("\nصفحہ:")[0].strip() for b in re.split(r"\n(?=سطر \d+[،:])", out)[1:]]
for label, text in (("فرض", "فرضٌ س = 3^200000\nس > 1 ؟\nفرضٌ س = 3^200000\nس > 1 ؟"), ("قیمت", "3^200000 ؟\n3^200000 ؟")):
    write("mm.txt", text)
    full = blocks(c("mm.txt")[1])
    for m in range(350000, 9000000, 300000):
        code, out, err = c("mm.txt", f"memory={m}")
        bad = [b for b in blocks(out) if b not in full and not (re.match(r"سطر \d+: ایرر", b) and "حد لگی" in b)]
        check(f"میموری {label} {m}", code == 0 and not bad, f"code={code} {bad[:1]}")

print("== ملانے میں ملے فرق")
write("e.txt", "بشرٌ : نوعٌ\nحيوانٌ : نوعٌ\nناطقٌ : نوعٌ\nمحبٌ س : س × س = 4\nانسانٌ : حيوانٌ × ناطقٌ\nكللُ انسانٍ حيوانٌ ؟")
same("e.txt", "تعریف کے ویری ایبل (لائبریری لفظ کے ساتھ)")
write("w.txt", "س × س = 4\nفرضٌ س = 1\nس = 2")
same("w.txt", "ٹکراؤ والی تنبیہ 1")
write("w2.txt", "'زيد' : فردٌ\n'عمر' : فردٌ\nأبٌ : نسبةٌ\nبشرٌ : نوعٌ\nكللُ بشرٍ (أبٌ) بشرٍ\n'زيد' بشرٌ\n'زيد' (أبٌ) 'عمر'")
same("w2.txt", "ٹکراؤ والی تنبیہ 2")
write("p.txt", "س × س = 100000000000000000000000000000000000000002\nس > 0\nس ؟")
same("p.txt", "بہت بڑا جذر")
write("g.txt", "ع ÷ 0 = 1\nس ؟")
same("g.txt", "«ہر» والے حساب میں حرف کا نام")
write("t.txt", 'ع ÷ ع = س × −1\nس × س = س × س\nص × ص < ع^−1\nص × 3 = س × 5\nص ÷ −1 = √ع\nس = −1 ؟\n')
a, b = py("t.txt"), c("t.txt", "example_tries=4")
check("مثال کی آزمائشیں صرف پورے عددوں پر گنی جائیں", a[:2] == b[:2], f"\nPython: {a[1][-300:]!r}\nC: {b[1][-300:]!r}")
for label, data in (("EOF", "2 + 2 ؟\n3 + 3 ؟"), ("خالی سطر", "2 + 2 ؟\n\n"),
                    ("یونیکوڈ خالی جگہ", "\u00a0 2 + 2 ؟ \u3000\n\u2003\n5 ؟\n\n\n"), ("صرف EOF", "")):
    a, b = py(None, stdin=data.encode()), c(None, stdin=data.encode())
    check(f"interactive {label}", a[:2] == b[:2], f"\nPython: {a[1][-300:]!r}\nC: {b[1][-300:]!r}")

print(f"فیل: {len(failed)}")
sys.exit(1 if failed else 0)
