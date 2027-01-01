"""حدوں کے ٹیسٹ، صرف C پر۔  python3 -I limits.py <C کا fiker> <کام کا فولڈر>

ہر ٹیسٹ کی شرط: پروگرام نہ گرے (بند ہونے کا کوڈ 0)، وقت 120 سیکنڈ کے اندر، اور جہاں لکھا ہے وہاں «حد لگی: نام» آئے یا نہ آئے۔
"""
import subprocess, sys
from pathlib import Path

fiker, work = Path(sys.argv[1]).resolve(), Path(sys.argv[2])
work.mkdir(parents=True, exist_ok=True)
LAST = "2 + 2 ؟"           # ہر پروگرام کی آخری سطر: حد لگنے کے بعد بھی اگلا سوال چلنا چاہیے
primes = [n for n in range(2, 200) if all(n % d for d in range(2, n))]
roots = lambda n: " + ".join(f"√{p}" for p in primes[:n]) + " ؟"
big = "7" * 1001
deep = "(" * 140 + "1" + " + 1)" * 140 + " ؟"
letters = "بجدهوزحطيكلم"
chain = "\n".join([f"فرضٌ {letters[0]} > 0"] + [f"فرضٌ {letters[i]} > {letters[i - 1]}" for i in range(1, 12)]
                  + [f"{letters[11]} > 0 ؟"])
search = "فرضٌ س + 3 = 7\nإذنْ س = 4"
square = "فرضٌ ص^2 − 5 × ص + 6 = 0\nإذنْ ص = 2 أوْ ص = 3"

# (نام، پروگرام، --limit، کون سی «حد لگی» چاہیے: None = کوئی نہیں، "" = فرق نہیں پڑتا)
CASES = [
    ("ہندسے 1001", f"{big} + 1 ؟", [], None),
    ("ہندسے 1001 ضرب", f"{big} × {big} ؟", [], None),
    ("قوت 9", "2^9 ؟\nفرضٌ ا > 1\nا^9 > 1 ؟", [], None),
    ("قوت 11", "2^11 ؟\nفرضٌ ا > 1\nا^11 > 1 ؟", [], None),
    ("قوت 1", "ا^1 = ا ؟", [], ""),
    ("33 جذر", roots(33), [], None),
    ("π^41", "π^41 ؟", [], None),
    ("digits=10", "123456789012 + 1 ؟", ["digits=10"], "digits"),
    ("roots=2", roots(3), ["roots=2"], "roots"),
    ("pi_power=3", "π^4 ؟", ["pi_power=3"], "pi_power"),
    ("power_bits=64", "2^100 ؟", ["power_bits=64"], "power_bits"),
    ("poly_degree=2", "فرضٌ س + 1 = 2\n(س + 1)^3 = 8 ؟", ["poly_degree=2"], ""),
    ("poly_terms=2", "(ا + ب + ج)^2 = 0 ؟", ["poly_terms=2"], ""),
    ("factor", "√1000000000039 ؟", ["factor_trial=2", "factor_rest=10"], "factor_rest"),
    ("search=3", search, ["search_first=3", "search_last=3"], "search_last"),
    ("example_tries=1", "فرضٌ س > 5\nس > 100 ؟", ["example_tries=1"], ""),
    ("things=1", "كللُ حجرٍ جسمٌ\n'زيد' حجرٌ\n'خالد' حجرٌ\n'خالد' جسمٌ ؟", ["things=1"], ""),
    ("zo=1", "ا × ا < 0 ؟", ["zo_steps=1", "zo_parts=1", "zo_product=1", "zo_same=1", "zo_rounds=1"], ""),
    ("rows=1", chain, ["rows=1"], ""),
    ("multiply=1", square, ["multiply_rounds=1", "multiply_pairs=1"], ""),
    ("al_rows=1", chain, ["al_rows=1", "al_paired=1"], ""),
    ("solve_rounds=1", square, ["solve_rounds=1"], ""),
    ("depth=5", deep, ["depth=5"], "depth"),
    ("گہرائی پوری", deep, [], ""),
    ("parse_depth=5", deep, ["parse_depth=5"], None),
    ("parse_depth=0، 20000 بریکٹ", "(" * 25000 + "1" + ")" * 25000 + " ؟", ["parse_depth=0"], ""),
    ("لمبی جمع 20000", " + ".join(["1"] * 20000) + " ؟", [], ""),
    ("لمبی جمع 200000", " + ".join(["س"] * 200000) + " = 0 ؟", [], ""),
    ("piece_marks=1", "بشرٌ جسمٌ", ["piece_marks=1"], None),
    ("memory=3MB", "2^100000000 ؟", ["memory=3000000"], "memory"),
    ("memory=3MB ثبوت", chain, ["memory=3000000"], ""),
]
failed = 0
for i, (name, program, limits, expect) in enumerate(CASES):
    path = work / f"l{i:02}.txt"
    path.write_text(program + "\n" + LAST + "\n", encoding="utf-8")
    command = [str(fiker)]
    for limit in limits:
        command += ["--limit", limit]
    try:
        p = subprocess.run(command + [path.name], cwd=work, capture_output=True, timeout=120)
        code, out = p.returncode, p.stdout.decode("utf-8", "replace")
    except subprocess.TimeoutExpired:
        code, out = "وقت ختم", ""
    hits = [l.strip() for l in out.splitlines() if "حد لگی:" in l]
    ok = code == 0 and LAST in out
    if expect is None:
        ok = ok and not hits
    elif expect:
        ok = ok and any(f"حد لگی: {expect} =" in l for l in hits)
    failed += not ok
    print(f"{'پاس' if ok else 'فیل'}  {name}: کوڈ {code}، {hits[:2]}")
print(f"{len(CASES)} میں سے {failed} فیل")
sys.exit(1 if failed else 0)
