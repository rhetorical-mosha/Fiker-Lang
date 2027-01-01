"""میموری کی جانچ، صرف C پر۔  python3 -I memcheck.py <عام fiker> <جانچ والا fiker> <پروگرام> <کام> [--sample N] [--wrap "valgrind …"]

ہر پروگرام عام fiker اور جانچ والے (ASan+UBSan، یا valgrind کے اندر) دونوں سے چلتا ہے۔ غلطی، گرنا، اٹکنا یا الگ جواب گنا جاتا ہے۔
"""
import argparse, os, shlex, shutil, subprocess, sys
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path

ap = argparse.ArgumentParser()
ap.add_argument("plain"); ap.add_argument("checked"); ap.add_argument("programs"); ap.add_argument("work")
ap.add_argument("--sample", type=int, default=0)
ap.add_argument("--wrap", default="")
ap.add_argument("--timeout", type=int, default=300)
args = ap.parse_args()
work = Path(args.work).resolve()


def run(side, command, program):
    folder = work / side
    folder.mkdir(parents=True, exist_ok=True)
    shutil.copy(program, folder / program.name)
    try:
        p = subprocess.run(command + [program.name], cwd=folder, capture_output=True, timeout=args.timeout)
        return p.returncode, p.stdout, p.stderr.decode("utf-8", "replace")
    except subprocess.TimeoutExpired:
        return "وقت ختم", b"", ""


def one(program):
    a = run("plain", [str(Path(args.plain).resolve())], program)
    b = run("checked", shlex.split(args.wrap) + [str(Path(args.checked).resolve())], program)
    if any(s in b[2] for s in ("runtime error:", "ERROR: AddressSanitizer", "LeakSanitizer")) or b[0] == 99:
        kind = "میموری کی غلطی"
    elif b[0] == "وقت ختم":
        kind = "اٹکا"
    elif isinstance(b[0], int) and b[0] < 0:
        kind = "گرا"
    elif a[:2] != b[:2]:
        kind = "الگ جواب"
    else:
        kind = "ٹھیک"
    if kind != "ٹھیک":
        (work / "checked" / (program.stem + ".stderr")).write_text(b[2], encoding="utf-8")
    return program.name, kind


programs = sorted(Path(args.programs).resolve().glob("*.txt"))
if args.sample and args.sample < len(programs):
    programs = [programs[int(i * len(programs) / args.sample)] for i in range(args.sample)]
with ThreadPoolExecutor(max_workers=args.sample and 1 or 2) as pool:
    results = list(pool.map(one, programs))
kinds = {}
for name, kind in results:
    kinds.setdefault(kind, []).append(name)
print(f"کل {len(results)}")
for kind, names in kinds.items():
    print(f"  {kind}: {len(names)}" + ("" if kind == "ٹھیک" else "  " + " ".join(names)))
sys.exit(0 if set(kinds) <= {"ٹھیک"} else 1)
