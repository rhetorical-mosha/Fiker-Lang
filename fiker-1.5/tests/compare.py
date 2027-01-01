"""ہر پروگرام Python اور C دونوں سے چلا کر سامنے کی لکھائی، بند ہونے کا کوڈ اور .output.html ملاتا ہے۔

python3 -I compare.py <Python والا فولڈر> <C کا fiker> <پروگراموں کا فولڈر> <کام کا فولڈر> [--sample N] [--wrap "valgrind …"]
«حد لگی:» والی سطریں اور پیراگراف ملانے سے پہلے ہٹا دیے جاتے ہیں۔ وقت کی حد ہر پروگرام پر ہر طرف 60 سیکنڈ۔
"""
import argparse, os, re, shlex, shutil, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ap = argparse.ArgumentParser()
ap.add_argument("ref"); ap.add_argument("fiker"); ap.add_argument("programs"); ap.add_argument("work")
ap.add_argument("--sample", type=int, default=0)
ap.add_argument("--wrap", default="")
ap.add_argument("--timeout", type=int, default=60)
args = ap.parse_args()
ref, fiker, work = Path(args.ref).resolve(), Path(args.fiker).resolve(), Path(args.work).resolve()


def strip(text):
    text = "\n".join(l for l in text.split("\n") if "حد لگی:" not in l or "<p>" in l)
    return re.sub(r"<p>حد لگی:[^<]*</p>", "", text)


def run(side, command, program):
    folder = work / side
    folder.mkdir(parents=True, exist_ok=True)
    shutil.copy(program, folder / program.name)
    html = folder / (program.stem + ".output.html")
    html.unlink(missing_ok=True)
    start = time.monotonic()
    try:
        p = subprocess.run(command + [program.name], cwd=folder, capture_output=True, timeout=args.timeout)
        code, out, err = p.returncode, p.stdout.decode("utf-8", "replace"), p.stderr.decode("utf-8", "replace")
    except subprocess.TimeoutExpired:
        code, out, err = "وقت ختم", "", ""
    page = html.read_text(encoding="utf-8", errors="replace") if html.exists() else ""
    return code, strip(out), strip(page), err, time.monotonic() - start


def one(program):
    py = run("py", [sys.executable, str(ref / "fiker.py")], program)
    c = run("c", shlex.split(args.wrap) + [str(fiker)], program)
    if any(s in c[3] for s in ("runtime error:", "AddressSanitizer", "LeakSanitizer")) or c[0] == 99:
        kind = "c-sanitizer"
    elif isinstance(c[0], int) and c[0] < 0:
        kind = "c-crash"
    elif c[0] == "وقت ختم":
        kind = "c-timeout"
    elif "Traceback" in py[3]:
        kind = "py-crash"
    elif py[0] == "وقت ختم":
        kind = "py-timeout"
    elif py[:3] != c[:3]:
        kind = "differ"
    else:
        kind = "same"
    if kind not in ("same",):
        (work / "c" / (program.stem + ".stderr")).write_text(c[3], encoding="utf-8")
    return program.name, kind, py[4], c[4]


programs = sorted(Path(args.programs).resolve().glob("*.txt"))
if args.sample and args.sample < len(programs):
    step = len(programs) / args.sample
    programs = [programs[int(i * step)] for i in range(args.sample)]
with ThreadPoolExecutor(max_workers=max(1, (os.cpu_count() or 2) - 1)) as pool:
    results = list(pool.map(one, programs))
kinds = {}
for name, kind, _, _ in results:
    kinds.setdefault(kind, []).append(name)
print(f"کل {len(results)}")
for kind, names in sorted(kinds.items()):
    print(f"  {kind}: {len(names)}" + ("" if kind == "same" else "  " + " ".join(names)))
py_total, c_total = sum(r[2] for r in results), sum(r[3] for r in results)
print(f"وقت (سب ملا کر): Python {py_total:.1f}s، C {c_total:.1f}s")
for name, _, py_time, c_time in sorted(results, key=lambda r: -r[2])[:10]:
    print(f"  سب سے بھاری {name}: Python {py_time:.2f}s، C {c_time:.2f}s")
sys.exit(1 if set(kinds) - {"same", "py-crash", "py-timeout"} else 0)
