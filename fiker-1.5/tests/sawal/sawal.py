"""چار سوالوں کے ٹیسٹ۔  python3 -I sawal.py <fiker>
misalen/ کا ہر پروگرام چلا کر جواب jawab/ سے حرف بہ حرف ملاتا ہے، پھر چھوٹی حدوں پر دیکھتا ہے کہ کہیں گرے نہیں،
اور آخر میں بڑے پروگرام: جواب ٹھیک ہو، وقت اور میموری حد میں رہے۔"""
import os, shutil, subprocess, sys, tempfile, time
from pathlib import Path

fiker, here = Path(sys.argv[1]).resolve(), Path(__file__).resolve().parent
bad = 0
with tempfile.TemporaryDirectory() as work:
    shutil.copy(here / "misalen/1-sahi.txt", work)
    subprocess.run([str(fiker), "1-sahi.txt"], cwd=work, capture_output=True, timeout=60)
    page = (Path(work) / "1-sahi.output.html").read_text(encoding="utf-8")
    good = "<bdi>حيي × نطق</bdi>" in page and '<bdi dir="ltr">100 سنم</bdi>' in page
    bad += not good
    print("پاس" if good else "فیل", "صفحے پر جنس پہلے")
    for f in sorted((here / "misalen").glob("*.txt")):
        shutil.copy(f, work)
        p = subprocess.run([str(fiker), f.name], cwd=work, capture_output=True, timeout=60)
        good = p.returncode == 0 and p.stdout == (here / "jawab" / f.name).read_bytes() and not p.stderr
        bad += not good
        print("پاس" if good else "فیل", f.name)
        for limit in ("depth=5", "memory=3000000", "memory=8000000", "search_last=3", "search_first=1", "things=1"):
            p = subprocess.run([str(fiker), "--limit", limit, f.name], cwd=work, capture_output=True, timeout=60)
            if p.returncode or p.stderr:
                bad += 1
                print("فیل", f.name, limit, p.returncode)
    # بڑے پروگرام۔ وقت کی حدیں کھلی رکھی ہیں (اصل وقت ان کا چوتھائی یا کم)، تاکہ سست کمپیوٹر پر جھوٹا فیل نہ ہو
    A = "بتثجحدذرزسشصضطظعغفقكلمنهوي"
    name = lambda i: "ب" + A[i // len(A)] + A[i % len(A)] + "ك"
    kinds = lambda n: [f"{name(i)}ٌ : نوعٌ" for i in range(n)] + ["'زيد' : فردٌ"]
    every = lambda a, b: f"كللُ {name(a)}ٍ {name(b)}ٌ"
    flat = lambda n: kinds(n) + [f"'زيد' {name(i)}ٌ" for i in range(n)] + ["ما 'زيد' ؟"]
    big = {
        "100 الگ نوعیں": (flat(100), " × ".join(map(name, range(100))), 5, 100),
        "200 الگ نوعیں": (flat(200), " × ".join(map(name, range(200))), 10, 200),
        "200 کی زنجیر": (kinds(200) + [every(i, i + 1) for i in range(199)] + [f"'زيد' {name(0)}ٌ", "ما 'زيد' ؟"], name(0), 5, 100),
        "200 کی الٹی زنجیر": (kinds(200) + [every(i + 1, i) for i in range(199)] + [f"'زيد' {name(199)}ٌ", "ما 'زيد' ؟"], name(199), 5, 100),
        "80 تعریفوں کی زنجیر": (kinds(81) + [f"ت{name(0)}ٌ : {name(0)}ٌ × {name(1)}ٌ"]
                               + [f"ت{name(i)}ٌ : ت{name(i - 1)}ٌ × {name(i + 1)}ٌ" for i in range(1, 80)]
                               + [f"'زيد' ت{name(79)}ٌ", "ما 'زيد' ؟"], "ت" + name(79), 10, 200),
        "200 تعریفیں، 200 ما": (kinds(200) + [f"ت{name(i)}ٌ : {name(i)}ٌ × {name((i + 1) % 200)}ٌ" for i in range(200)]
                               + [f"ما ت{name(i)}ٌ ؟" for i in range(200)], f"{name(199)} × {name(0)}", 5, 100),
        "کچھ ثابت نہیں، نیچے سے نکلتا ہے": (kinds(200) + ["ما 'زيد' ؟", f"'زيد' {name(199)}ٌ"],
                               f"وجہ: 'زيد' {name(199)} ہے: یہ سطر 203 سے نکلتا ہے، مگر وہ نیچے ہے۔ اسے اس سطر سے اوپر لکھیں", 5, 100),
    }
    for title, (lines, answer, seconds, megabytes) in big.items():
        (Path(work) / "big.txt").write_text("\n".join(lines) + "\n", encoding="utf-8")
        start = time.time()
        with open(Path(work) / "out", "wb") as out:
            p = subprocess.Popen(["timeout", "60", str(fiker), "big.txt"], cwd=work, stdout=out, stderr=out)
            _, status, used = os.wait4(p.pid, 0)
        took, memory = time.time() - start, used.ru_maxrss // 1024
        said = (Path(work) / "out").read_text(encoding="utf-8").split("\n")
        asked = [i for i, line in enumerate(said) if line.startswith("  ما ")]
        good = status == 0 and bool(asked) and said[asked[-1] + 1] == "  " + answer and took < seconds and memory < megabytes
        bad += not good
        print("پاس" if good else "فیل", f"{title}: {took:.2f} سیکنڈ، {memory} MB")
print("فیل:", bad)
sys.exit(1 if bad else 0)
