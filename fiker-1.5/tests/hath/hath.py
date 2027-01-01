"""ہاتھ کے ٹیسٹ۔  python3 -I hath.py <fiker>
ہر ٹیسٹ اپنے نئے فولڈر میں: لائبریری، ایجنٹ، سوال اور انسان کے جواب دیتا ہے، پھر سکرین کی لکھائی، بند ہونے کا کوڈ اور
لائبریری کے بائٹ دیکھتا ہے۔ لائبریری وہی ہونی چاہیے جو لکھی ہے، ایک بائٹ بھی الگ ہو تو فیل۔"""
import os, pty, resource, signal, subprocess, sys, tempfile, time
from pathlib import Path

fiker = str(Path(sys.argv[1]).resolve())
HAYY, NUTQ, SAHL, FARAS = "حييٌ : نوعٌ\n", "نطقٌ : نوعٌ\n", "صهلٌ : نوعٌ\n", "فرسٌ : نوعٌ\n"
JANDAR = HAYY + NUTQ + "تنفسٌ : نوعٌ\n" + FARAS + "كللُ حييٍ تنفسٌ\n"
TAREEF = "فرسٌ : حييٌ × صهلٌ\n"
KINDS = "".join(w + " : نسبةٌ\n" for w in ("سولٌ", "فتحٌ", "كتبٌ")) + "".join(w + " : نوعٌ\n" for w in
    ("مائيٌ", "هليٌ", "لميٌ", "أييٌ", "مجهلٌ", "مجردٌ", "سكتٌ", "قبلٌ", "صدقٌ"))
KEEP = "إنْ س قبلٌ وَ س صدقٌ فَ س (كتبٌ) 'اپنی'\n"
ASK = "إنْ س مجهلٌ فَ س (سولٌ) 'انسان'\nإنْ س مجردٌ فَ س (سولٌ) 'انسان'\n"
WORDS = "".join(f"{k} = {w}\n" for k, w in (("پوچھنا", "سولٌ"), ("کھولنا", "فتحٌ"), ("لکھنا", "كتبٌ"), ("ما", "مائيٌ"), ("هل", "هليٌ"),
    ("لم", "لميٌ"), ("أي", "أييٌ"), ("نامعلوم", "مجهلٌ"), ("بےوجہ", "مجردٌ"), ("انکار", "سكتٌ"), ("مانا", "قبلٌ"), ("ٹھیک", "صدقٌ")))
MA = "ما فرسٌ ؟\n"
YES = "حيي\nصهل\nہاں\n"
ASKED, SAVED, KNOWN = "فرس کی جنس کیا ہے؟", "محفوظ ہو گیا", "  حيي × صهل\n"
NOTHING = "معلوم نہیں"
bad = count = 0

def make(work, library=JANDAR, agent=ASK, common=KINDS + KEEP, words=WORDS, ask=MA):
    home = Path(work) / "agents"
    (home / "jandar").mkdir(parents=True)
    for name, text in (("jandar/library.txt", library), ("jandar/agent.txt", agent), ("mushtarak.txt", common), ("hath.txt", words)):
        if text is not None: (home / name).write_bytes(text if isinstance(text, bytes) else text.encode())
    (Path(work) / "sawal.txt").write_text(ask or "", encoding="utf-8")
    return home

def run(work, answers, *more, file="sawal.txt", **how):
    words = [fiker, "--agent", "agents/jandar", *([file] if file else []), *more]
    return subprocess.run(words, cwd=work, input=answers.encode() if isinstance(answers, str) else answers, capture_output=True, timeout=120, **how)

def say(title, good, seen=""):
    global bad, count
    count += 1
    bad += not good
    print("پاس" if good else "فیل", title)
    if not good: print("   ", str(seen).replace("\n", "\n    "))

def case(title, answers="", after=None, has=(), hasnt=(), code=0, more=(), **files):
    """after: لائبریری آخر میں کیا ہو؛ نہ لکھا ہو تو پہلے جیسی"""
    with tempfile.TemporaryDirectory() as work:
        home = make(work, **files)
        whole = {p: p.read_bytes() for p in home.rglob("*") if p.is_file()}
        p = run(work, answers, *more)
        out = (p.stdout + p.stderr).decode("utf-8")
        mine = home / "jandar/library.txt"
        if after is not None: whole[mine] = after if isinstance(after, bytes) else after.encode()
        now = {q: q.read_bytes() for q in home.rglob("*") if q.is_file()}
        wrong = [f"نہیں ملا: {x}" for x in has if x not in out] + [f"نہیں ہونا تھا: {x}" for x in hasnt if x in out]
        if p.returncode != code: wrong.append(f"کوڈ {p.returncode}")
        if now != whole: wrong.append("فائلیں الگ ہیں")
        say(title, not wrong, "\n".join(wrong) + "\n" + out)

# ---------------- پوری زنجیر
case("کامیابی کی پہچان: پوچھا، جانچا، محفوظ، جواب", YES, JANDAR + SAHL + TAREEF, [ASKED, "فرس کی فصل کیا ہے؟", "سطر 6: صهلٌ : نوعٌ", "سطر 7: " + TAREEF, SAVED, KNOWN])
case("دوبارہ: بغیر پوچھے وہی جواب", "", None, [KNOWN], [ASKED, SAVED], library=JANDAR + SAHL + TAREEF)
case("لفظ لائبریری میں سرے سے نہیں، لائبریری خالی", YES, HAYY + SAHL + TAREEF, [ASKED, SAVED, KNOWN], library="")
case("جواب اعراب کے ساتھ، ي ی کا فرق، «جی»", "حییٍ\nصهلُ\nجي\n", JANDAR + "صهلٌ : نوعٌ\nفرسٌ : حییٌ × صهلٌ\n", [SAVED, KNOWN])
case("دونوں لفظ پہلے سے: صرف تعریف لکھی جائے", "حيي\nنطق\nہاں\n", JANDAR + "فرسٌ : حييٌ × نطقٌ\n", [SAVED, "حيي × نطق"])
case("ایک ہی سوال دو بار: ایک بار پوچھے", YES, JANDAR + SAHL + TAREEF, [SAVED, "سوال 2: قیمت"], ask=MA + MA)
case("دو نامعلوم، دوسرا پہلے کے لفظ استعمال کرے", YES + "حيي\nنبح\nہاں\n", JANDAR + SAHL + TAREEF + "نبحٌ : نوعٌ\nكلبٌ : حييٌ × نبحٌ\n", [KNOWN, "حيي × نبح"], ask=MA + "ما كلبٌ ؟\n")
case("سیکھنے کے بعد باقی سوال بھی چلیں", YES, JANDAR + SAHL + TAREEF, ["سوال 1: قیمت", "سوال 2: ہاں", "سوال 3: قیمت"], ask=MA + "كللُ فرسٍ تنفسٌ ؟\nأييُ حييٍ فرسٌ ؟\n")
case("نامعلوم فرد اور شيء پر نہ پوچھے", YES, None, [NOTHING], [ASKED, "جنس کیا"], library=JANDAR + "'زيد' : فردٌ\n", ask="ما 'زيد' ؟\nما شيءٌ ؟\n")

# ---------------- انسان کے جواب
for title, answers in (("خالی", "\n"), ("«معلوم نہیں»", "معلوم نہیں\n"), ("«معلوم نهيں» الگ حروف", "معلوم  نهيں\n"), ("بند (EOF)", ""),
                       ("فصل معلوم نہیں", "حيي\n\n"), ("فصل پر بند", "حيي\n")):
    case(f"جواب {title}: معلوم نہیں رہے، کچھ محفوظ نہ ہو", answers, None, [ASKED, "سوال 1: معلوم نہیں"], [SAVED])
for title, answers in (("نہیں", "نہیں\n"), ("خالی", "\n"), ("بند", ""), ("تین بار کچھ اور", "شاید\nyes\nہاں نہیں\n")):
    case(f"محفوظ کروں؟ {title}", "حيي\nصهل\n" + answers, None, ["محفوظ کروں؟", "سوال 1: معلوم نہیں"], [SAVED])
case("ہاں سے پہلے کچھ اور لکھا، پھر ہاں", "حيي\nصهل\nشاید\nجی ہاں\n", JANDAR + SAHL + TAREEF, ["«ہاں» یا «نہیں» لکھیں", SAVED])
case("غلط لفظ، پھر ٹھیک", "گھوڑا\nحيي\nصهل سريع\nصهل\nہاں\n", JANDAR + SAHL + TAREEF, ["عربی کے 29 حرفوں میں نہیں", SAVED])
case("تین بار غلط لفظ: پھر نہ پوچھے", "گھوڑا\n5\n'زيد'\nحيي\nصهل\nہاں\n", None, ["3 بار پوچھ لیا", "سوال 1: معلوم نہیں"], [SAVED])
case("فصل وہی جو جنس، یا خود فرس", "فرس\nحيي\nحيي\nصهل\nہاں\n", JANDAR + SAHL + TAREEF, ["«فرس» پہلے آ چکا ہے", "«حيي» پہلے آ چکا ہے"])
case("شيء، اور لفظ کے بہانے پوری سطر", "شيء\nحيي : نوع\nحييٌ × نطق\n", None, ["زبان کا اپنا لفظ"], [SAVED])
case("جواب میں سطر توڑنے والا حرف", "حيي\u2028نطق\nحيي\x0bنطق\nحيي\x85نطق\n", None, ["یہ لفظ نہیں چلا"], [SAVED])
case("خراب بائٹ", b"\xff\xfe\n\x00\n" + "حيي\nصهل\nہاں\n".encode(), JANDAR + SAHL + TAREEF, [SAVED])
case("جنس کی جگہ نسبت کا نام", "حبب\nصهل\nہاں\n", None, ["نہیں چلتی"], [SAVED, "محفوظ کروں؟"], library=JANDAR + "حببٌ : نسبةٌ\n")

# ---------------- ایک ہی لفظ دو املا میں
for title, second in (("ي اور ی", "حیی"), ("اعراب", "حَيي")):
    case(f"فصل وہی لفظ دوسرے املا میں ({title}): نہ مانے", f"حيي\n{second}\nصهل\nہاں\n", JANDAR + SAHL + TAREEF, ["پہلے آ چکا ہے", SAVED])
case("جنس خود فرس، اعراب کے ساتھ", "فَرس\nحيي\nصهل\nہاں\n", JANDAR + SAHL + TAREEF, ["«فَرس» پہلے آ چکا ہے", SAVED])

# ---------------- ٹکراؤ
no = ["محفوظ نہیں ہوا", "سوال 1: معلوم نہیں"]
case("جنس اور فصل ایک ساتھ نہیں ہو سکتے", YES, None, no + ["کوئی چیز «فرس» ہو ہی نہیں سکتی"], ["محفوظ کروں؟"], library=JANDAR + SAHL + "لا شيءَ حييٍ صهلٌ\n")
case("کوئی دوسری نوع ناممکن ہو جائے", YES, None, no + ["کوئی چیز «عجب» ہو ہی نہیں سکتی"], ["محفوظ کروں؟"], library=JANDAR + SAHL + "طيرٌ : نوعٌ\nلا شيءَ صهلٍ طيرٌ\nعجبٌ : فرسٌ × طيرٌ\n")
case("فرد کی لکھی بات کے خلاف", YES, None, no + ["کے خلاف ہے"], ["محفوظ کروں؟"], library=JANDAR + "'زيد' : فردٌ\n'زيد' فرسٌ\n'زيد' لا حييٌ\n")
case("تعریف میں دور", "نطق\nحيي\nہاں\n", None, no + ["دور بنتا ہے"], ["محفوظ کروں؟"], library=HAYY + FARAS + "نطقٌ : فرسٌ × حييٌ\n")
old = JANDAR + SAHL + "طيرٌ : نوعٌ\nلا شيءَ نطقٍ طيرٌ\nعجبٌ : نطقٌ × طيرٌ\n"
case("جو نوع پہلے سے ناممکن ہو وہ راستہ نہ روکے", YES, old + TAREEF, [SAVED], library=old)
knot = "قرءٌ : نسبةٌ\nتحتٌ : نسبةٌ\n'ا' : فردٌ\n'ب' : فردٌ\n'ا' (تحتٌ) 'ب'\nإنْ س (تحتٌ) ص وَ ص (تحتٌ) ع فَ س (تحتٌ) ع\nإنْ س (تحتٌ) ص فَ لا ص (تحتٌ) س\nإنْ س (تحتٌ) ص فَ س (قرءٌ) ص\n" + JANDAR
case("جانچ پر حد لگے تو محفوظ نہ ہو", YES, None, ["پر حد لگ گئی", "محفوظ نہیں ہوا"], [SAVED, "محفوظ کروں؟"], library=knot, more=("--limit", "zo_steps=1"))
case("وہی لائبریری عام حد پر", YES, knot + SAHL + TAREEF, [SAVED], library=knot)

# ---------------- ایجنٹ کے قاعدے فیصلہ کریں
case("پوچھنے کا قاعدہ نہیں: نہ پوچھے", YES, None, ["پوچھنا ثابت نہیں ہوا"], [ASKED], agent="")
case("محفوظ کرنے کا قاعدہ نہیں: نہ لکھے", YES, None, [ASKED, "محفوظ کرنا ثابت نہیں ہوا"], [SAVED], common=KINDS)
case("غلط قاعدہ بھی انسان کی ہاں نہیں ہٹاتا", "حيي\nصهل\nنہیں\n", None, ["محفوظ کروں؟"], [SAVED], agent=ASK + "إنْ س مجهلٌ فَ س (كتبٌ) 'اپنی'\n")
case("غلط قاعدہ جانچ بھی نہیں ہٹاتا", YES, None, no, [SAVED], agent=ASK + "إنْ س مجهلٌ فَ س (كتبٌ) 'اپنی'\n", library=JANDAR + SAHL + "لا شيءَ حييٍ صهلٌ\n")
swap = lambda text: text.replace("كتبٌ", "خزنٌ").replace("سولٌ", "طلبٌ")
case("کام کے لفظ بدلیں تو کوڈ نہ بدلے", YES, JANDAR + SAHL + TAREEF, [SAVED], agent=swap(ASK), common=swap(KINDS + KEEP), words=swap(WORDS))

# ---------------- ایک بھی ایرر ہو تو کوئی کام نہیں
quiet = [ASKED, SAVED]
case("لائبریری میں ایرر", YES, None, ["library.txt میں ایرر ہے"], quiet, 1, library=JANDAR + "كللُ حييٍ\n")
case("لائبریری میں فرضٌ", YES, None, ["صرف پکی باتیں"], quiet, 1, library=JANDAR + "فرضٌ س حييٌ\n")
case("لائبریری میں سوال", YES, None, ["صرف پکی باتیں"], quiet, 1, library=JANDAR + "ما حييٌ ؟\n")
case("ایجنٹ میں ایرر", YES, None, ["ایرر ہے"], quiet, 1, agent="كللُ مجهلٍ\n")
case("مشترک قاعدوں میں ایرر", YES, None, ["mushtarak.txt میں ایرر ہے"], quiet, 1, common=KINDS + "كللُ قبلٍ\n")
case("hath.txt میں کام کا غلط نام", YES, None, ["hath.txt، سطر 13 ٹھیک نہیں"], quiet, 1, words=WORDS + "کھولنا = فتحٌ\n")
case("hath.txt میں ایک کام کم", YES, None, ["«ٹھیک» کا لفظ نہیں لکھا"], quiet, 1, words=WORDS.rsplit("ٹھیک", 1)[0])
case("hath.txt کا لفظ قاعدوں میں نہیں", YES, None, ["نسبةٌ نہیں لکھا"], quiet, 1, words=WORDS.replace("كتبٌ", "خزنٌ"))
case("سوال میں ایرر", YES, None, ["سوالوں میں ایرر ہے", "سوال 2: ایرر"], quiet, 1, ask=MA + "هلْ فرسٌ ؟\n")
case("سوالوں میں حکم", YES, None, ["سوالوں کی سطر 2 سوال نہیں"], quiet, 1, ask=MA + "كللُ نطقٍ حييٌ\n")
for name in ("library", "agent", "common", "words"):
    case(f"فائل نہیں: {name}", YES, None, ["نہیں ملی"], quiet, 1, **{name: None})
case("لائبریری UTF-8 نہیں", YES, None, ["سادہ عبارت کی فائل نہیں"], quiet, 1, library=b"\xff\xfe")

# ---------------- لکھنا
case("آخر میں نئی سطر نہیں", YES, JANDAR + SAHL + TAREEF, [SAVED], library=JANDAR.rstrip("\n"))
odd = ("\ufeff" + JANDAR.replace("\n", "\r\n") + "\r\n").encode()
case("BOM، CRLF اور خالی سطر ویسے ہی رہیں، سطر نمبر ٹھیک", YES, odd + (SAHL + TAREEF).encode(), [SAVED, "سطر 7: صهلٌ", "(سطر 8)"], library=odd)

def disk(title, prepare, check, answers=YES, **how):
    with tempfile.TemporaryDirectory() as work:
        home = make(work)
        mine = home / "jandar/library.txt"
        prepare(home, mine)
        p = run(work, answers, **how)
        out = (p.stdout + p.stderr).decode("utf-8", "replace")
        say(title, check(home, mine, out, p), out)
same = lambda mine: mine.read_bytes() == JANDAR.encode()
left = lambda home: sorted(p.name for p in (home / "jandar").iterdir())
disk("فائل کی اجازتیں وہی رہیں", lambda h, m: m.chmod(0o640), lambda h, m, o, p: m.stat().st_mode & 0o777 == 0o640 and SAVED in o and left(h) == ["agent.txt", "library.txt"])
def link(h, m): m.rename(h / "asal.txt"); m.symlink_to("../asal.txt")
disk("library.txt لنک ہو تو نہ پوچھے، نہ لکھے، وجہ بتائے", link, lambda h, m, o, p: m.is_symlink() and (h / "asal.txt").read_text(encoding="utf-8") == JANDAR and "کا لنک ہے" in o and ASKED not in o and SAVED not in o and p.returncode == 0)
def other(h, m):
    (h / "insan").mkdir(); (h / "insan/library.txt").write_text(JANDAR, encoding="utf-8"); m.unlink(); m.symlink_to("../insan/library.txt")
disk("دوسرے ایجنٹ کی لائبریری کا لنک: اس میں نہ لکھے", other, lambda h, m, o, p: (h / "insan/library.txt").read_text(encoding="utf-8") == JANDAR and "کا لنک ہے" in o and SAVED not in o)
def hard(h, m): (h / "asal.txt").write_text("امانت\n", encoding="utf-8"); os.link(h / "asal.txt", h / "jandar/library.txt.new")
disk("پہلے سے پڑی library.txt.new دوسری فائل سے جڑی ہو: وہ فائل نہ چھیڑے", hard, lambda h, m, o, p: (h / "asal.txt").read_text(encoding="utf-8") == "امانت\n" and SAVED in o)
with tempfile.TemporaryDirectory() as work:
    home = make(work); p = subprocess.Popen([fiker, "--agent", "agents/jandar", "sawal.txt"], cwd=work, stdin=subprocess.PIPE, stdout=subprocess.PIPE); mine = home / "jandar/library.txt"
    p.stdin.write("حيي\nصهل\n".encode()); p.stdin.flush(); got = b""
    while "محفوظ کروں؟".encode() not in got:
        more = os.read(p.stdout.fileno(), 65536)
        if not more: break
        got += more
    link(home, mine); out = p.communicate("ہاں\n".encode())[0].decode()
    say("پوچھنے کے بعد لنک بن جائے تو بھی نہ لکھے", (home / "asal.txt").read_text(encoding="utf-8") == JANDAR and "کا لنک ہے" in out and SAVED not in out, out)
disk("نئی فائل نہ بن سکے تو پرانی سلامت", lambda h, m: (h / "jandar/library.txt.new").mkdir(), lambda h, m, o, p: same(m) and "ویسی ہی ہے" in o and "سوال 1: معلوم نہیں" in o)
def small():
    signal.signal(signal.SIGXFSZ, signal.SIG_IGN)
    resource.setrlimit(resource.RLIMIT_FSIZE, (len(JANDAR.encode()) + 5, resource.RLIM_INFINITY))
disk("لکھتے لکھتے جگہ ختم: پرانی سلامت، آدھی فائل نہ بچے", lambda h, m: None, lambda h, m, o, p: same(m) and "ویسی ہی ہے" in o and left(h) == ["agent.txt", "library.txt"], preexec_fn=small)

def talk(work, *more):
    return subprocess.Popen([fiker, "--agent", "agents/jandar", "sawal.txt", *more], cwd=work, stdin=subprocess.PIPE, stdout=subprocess.PIPE)
def until(p, text):
    got = b""
    while text.encode() not in got:
        more = os.read(p.stdout.fileno(), 65536)
        if not more: break
        got += more
    return got
with tempfile.TemporaryDirectory() as work:
    home = make(work); p = talk(work); mine = home / "jandar/library.txt"
    p.stdin.write("حيي\nصهل\n".encode()); p.stdin.flush(); until(p, "محفوظ کروں؟"); p.kill(); p.wait()
    say("«محفوظ کروں؟» پر زبردستی بند", same(mine) and left(home) == ["agent.txt", "library.txt"])
with tempfile.TemporaryDirectory() as work:
    home = make(work); p = talk(work); mine = home / "jandar/library.txt"
    p.stdin.write("حيي\nصهل\n".encode()); p.stdin.flush(); until(p, "محفوظ کروں؟")
    mine.write_text(JANDAR + "بقرٌ : نوعٌ\n", encoding="utf-8")
    out = p.communicate("ہاں\n".encode())[0].decode()
    say("اسی دوران کوئی اور لائبریری بدل دے", mine.read_text(encoding="utf-8") == JANDAR + "بقرٌ : نوعٌ\n" and "کسی اور نے بدل دی" in out, out)
with tempfile.TemporaryDirectory() as work:
    home = make(work); mine = home / "jandar/library.txt"; ps = [talk(work) for _ in range(8)]
    for p in ps: p.stdin.write("حيي\nصهل\n".encode()); p.stdin.flush()
    for p in ps: until(p, "محفوظ کروں؟")
    for p in ps: p.stdin.write("ہاں\n".encode()); p.stdin.close()
    outs = [p.stdout.read().decode() for p in ps]; [p.wait() for p in ps]
    say("آٹھ ایک ساتھ محفوظ کریں: صرف ایک لکھے", mine.read_text(encoding="utf-8") == JANDAR + SAHL + TAREEF and sum(SAVED in o for o in outs) == 1, "\n".join(outs))

# ---------------- صرف اپنی لائبریری، سکرین سے سوال، حدیں، کمانڈ
with tempfile.TemporaryDirectory() as work:
    home = make(work); (home / "insan").mkdir()
    (home / "insan/library.txt").write_text(HAYY, encoding="utf-8"); (home / "insan/agent.txt").write_text(ASK, encoding="utf-8")
    run(work, YES)
    say("دوسرے ایجنٹ کی لائبریری نہ چھیڑے", (home / "insan/library.txt").read_text(encoding="utf-8") == HAYY and left(home) == ["agent.txt", "library.txt"])
    p = subprocess.run([fiker, "--agent", "agents/insan/", "sawal.txt"], cwd=work, input=YES.encode(), capture_output=True)
    say("وہی کوڈ دوسرے فولڈر پر چلے", (home / "insan/library.txt").read_text(encoding="utf-8") == HAYY + SAHL + TAREEF, p.stdout.decode())
for inside, folder in (("agents/jandar", "."), ("agents", "jandar"), ("agents/jandar", "../jandar")):
    with tempfile.TemporaryDirectory() as work:
        home = make(work)
        p = subprocess.run([fiker, "--agent", folder, str(Path(work) / "sawal.txt")], cwd=Path(work) / inside, input=YES.encode(), capture_output=True)
        say(f"فولڈر کا پتا: {folder}", SAVED in p.stdout.decode(), p.stdout.decode() + p.stderr.decode())
with tempfile.TemporaryDirectory() as work:
    home = make(work); p = run(work, MA + "\n" + YES + MA + "\n\n", file=None); out = p.stdout.decode()
    say("سوال سکرین سے، دو دور، دوسرے میں بغیر پوچھے", p.returncode == 0 and out.count(ASKED) == 1 and out.count(KNOWN) == 2, out)
with tempfile.TemporaryDirectory() as work:
    home = make(work); pid, fd = pty.fork()
    if not pid:
        os.chdir(work); os.execv(fiker, [fiker, "--agent", "agents/jandar", "sawal.txt"])
    os.write(fd, YES.encode()); got = b""
    try:
        while more := os.read(fd, 65536): got += more
    except OSError: pass
    os.waitpid(pid, 0)
    say("اصلی سکرین (pty)", SAVED in got.decode("utf-8", "replace") and (home / "jandar/library.txt").read_text(encoding="utf-8") == JANDAR + SAHL + TAREEF, got.decode("utf-8", "replace"))
for limit in ("depth=5", "depth=40", "memory=1", "memory=3000000", "memory=8000000", "search_last=3", "search_first=1", "things=1", "parse_depth=1", "piece_marks=2"):
    with tempfile.TemporaryDirectory() as work:
        home = make(work); p = run(work, YES, "--limit", limit); now = (home / "jandar/library.txt").read_text(encoding="utf-8")
        grumble = [x for x in p.stderr.splitlines() if b"makecontext" not in x]      # ASan کا یہ نوٹ غلطی نہیں
        say(f"چھوٹی حد {limit}: نہ گرے، لائبریری یا پوری یا پرانی", p.returncode in (0, 1) and not grumble and now in (JANDAR, JANDAR + SAHL + TAREEF) and (now == JANDAR) == (SAVED not in p.stdout.decode()), p.stdout.decode() + p.stderr.decode())
with tempfile.TemporaryDirectory() as work:
    make(work)
    for title, words in (("فولڈر نہیں لکھا", ["--agent"]), ("دو بار --agent", ["--agent", "a", "--agent", "b"]), ("دو فائلیں", ["--agent", "agents/jandar", "a", "b"])):
        p = subprocess.run([fiker, *words], cwd=work, stdin=subprocess.DEVNULL, capture_output=True)
        say(f"کمانڈ غلط: {title}", p.returncode == 2)
    p = subprocess.run([fiker, "sawal.txt"], cwd=work, input=YES.encode(), capture_output=True); out = p.stdout.decode()
    say("--agent کے بغیر پہلے جیسا: نہ پوچھے", "کا تعارف نہیں" in out and ASKED not in out and (Path(work) / "sawal.output.html").exists(), out)
A = "بتثجحدذرزسشصضطظعغفقكلمنهوي"; name = lambda i: "ب" + A[i // 26] + A[i % 26] + "ك"
with tempfile.TemporaryDirectory() as work:
    big = "".join(f"{name(i)}ٌ : نوعٌ\n" for i in range(100)) + "".join(f"كللُ {name(i)}ٍ {name(i + 1)}ٌ\n" for i in range(99))
    home = make(work, library=big); start = time.time(); p = run(work, YES); took = time.time() - start
    say(f"100 نوعوں والی لائبریری: {took:.1f} سیکنڈ", SAVED in p.stdout.decode() and took < 60, p.stdout.decode())

# ---------------- هلْ
TAYR = "طيرٌ : نوعٌ\n"
H = JANDAR + TAYR
ZAID = "'زيد' : فردٌ\n"
def hal(title, ask, answers, added="", has=(), hasnt=(), library=H, **more):
    case("هلْ: " + title, answers, library + added if added else None, has, hasnt, library=library, ask=ask, **more)
hal("ہاں پر وہی بات", "هلْ كللُ فرسٍ طيرٌ ؟\n", "ہاں\nہاں\n", "كللُ فرسٍ طيرٌ\n", ["کیا یہ درست ہے", SAVED, "سوال 1: ہاں"])
hal("«ہر» پر نہیں: «ہر نہیں»", "هلْ كللُ فرسٍ طيرٌ ؟\n", "نہیں\nہاں\n", "لا كللُ فرسٍ طيرٌ\n", [SAVED, "سوال 1: نہیں"])
hal("«کوئی نہیں» پر نہیں: «بعض»", "هلْ لا شيءَ فرسٍ طيرٌ ؟\n", "نہیں\nہاں\n", "بعضُ فرسٍ طيرٌ\n", [SAVED, "سوال 1: نہیں"])
hal("«بعض» پر نہیں: «کوئی نہیں»", "هلْ بعضُ فرسٍ طيرٌ ؟\n", "نہیں\nہاں\n", "لا شيءَ فرسٍ طيرٌ\n", [SAVED, "سوال 1: نہیں"])
hal("«بعض … لا» پر نہیں: «ہر»", "هلْ بعضُ فرسٍ لا طيرٌ ؟\n", "نہیں\nہاں\n", "كللُ فرسٍ طيرٌ\n", [SAVED, "سوال 1: نہیں"])
hal("فرد پر نہیں", "هلْ 'زيد' طيرٌ ؟\n", "نہیں\nہاں\n", "لا 'زيد' طيرٌ\n", [SAVED, "سوال 1: نہیں"], library=H + ZAID)
hal("فرد «لا» پر نہیں", "هلْ 'زيد' لا طيرٌ ؟\n", "نہیں\nہاں\n", "'زيد' طيرٌ\n", [SAVED, "سوال 1: نہیں"], library=H + ZAID)
for title, answers in (("خالی", "\n"), ("معلوم نہیں", "معلوم نہیں\n"), ("بند", "")):
    hal(f"{title}: کچھ نہ لکھے، «نہیں» نہ سمجھے", "هلْ كللُ فرسٍ طيرٌ ؟\n", answers, "", ["ابھی معلوم نہیں", "سوال 1: معلوم نہیں"], [SAVED, "محفوظ کروں؟"])
hal("محفوظ نہ کرنے کو کہا", "هلْ كللُ فرسٍ طيرٌ ؟\n", "ہاں\nنہیں\n", "", ["سوال 1: معلوم نہیں"], [SAVED])
hal("جڑی بات پر نہیں: الٹ نہیں لکھا جا سکتا", "هلْ 'زيد' طيرٌ وَ 'زيد' فرسٌ ؟\n", "نہیں\n", "", ["الٹ زبان میں نہیں"], [SAVED, "محفوظ کروں؟"], library=H + ZAID)
hal("ہاں جو ٹکرائے", "هلْ كللُ فرسٍ طيرٌ ؟\n", "ہاں\nہاں\n", "", ["محفوظ نہیں ہوا"], [SAVED, "محفوظ کروں؟"], library=H + "لا شيءَ حييٍ طيرٌ\nكللُ فرسٍ حييٌ\n")

# ---------------- شرط
Q = "هلْ كللُ فرسٍ طيرٌ ؟\n"
OPEN = "إنْ س مجهلٌ وَ س هليٌ فَ س (فتحٌ) 'hisab'\n"
def shop(title, answers, has=(), hasnt=(), other=TAYR + FARAS + "كللُ فرسٍ طيرٌ\n", ask=Q, **files):
    with tempfile.TemporaryDirectory() as work:
        home = make(work, ask=ask, **files)
        (home / "hisab").mkdir(); (home / "hisab/library.txt").write_text(other, encoding="utf-8")
        before = (home / "jandar/library.txt").read_bytes()
        p = run(work, answers); out = p.stdout.decode() + p.stderr.decode()
        good = all(x in out for x in has) and not any(x in out for x in hasnt) and p.returncode == 0
        good = good and (home / "hisab/library.txt").read_text(encoding="utf-8") == other and (home / "jandar/library.txt").read_bytes() == before
        say("شرط: " + title, good, out)
shop("لائبریری کھولے، پھر پوچھنے کی ضرورت نہ رہے", "", ["«hisab» لائبریری کھولی", "سوال 1: ہاں"], ["کیا یہ درست ہے"], agent=ASK + OPEN)
shop("شرط نہ ہو تو نہ کھولے، پوچھے", "\n", ["کیا یہ درست ہے", "سوال 1: معلوم نہیں"], ["لائبریری کھولی"])
shop("ٹکراتی تعریف والی لائبریری نہ کھولے", "\n", ["لائبریری نہیں کھلی", "کیا یہ درست ہے"], agent=ASK + OPEN,
     other=HAYY + SAHL + "عدوٌ : نوعٌ\nفرسٌ : حييٌ × عدوٌ\n", library=JANDAR.replace(FARAS, "") + SAHL + TAREEF + TAYR)
shop("غیر کی لائبریری میں لکھنے کا قاعدہ: انکار", "ہاں\nہاں\n", ["صرف اپنی لائبریری میں لکھتا ہے"], [SAVED], common=KINDS,
     agent=ASK + "إنْ س قبلٌ فَ س (كتبٌ) 'hisab'\n", library=H)
case("شرط: نہ ہوئی شرط کا حصہ بتائے", "", None, ["پوچھنا ثابت نہیں ہوا", "س مجهلٌ (ہاں)", "س سكتٌ (معلوم نہیں)"], ["کیا یہ درست ہے"],
     agent="إنْ س مجهلٌ وَ س سكتٌ فَ س (سولٌ) 'انسان'\n", library=H, ask=Q)
case("شرط: «انسان نے معلوم نہیں کہا» پر دوسرا کام", "\n", None, ["ابھی معلوم نہیں"], [SAVED], library=H, ask=Q,
     agent=ASK + "إنْ س سكتٌ فَ س (كتبٌ) 'اپنی'\n")
letters = "بتثجحدذرزسشصضطظعغفقكلمنهوي"
words = ["ق" + letters[i // 26] + letters[i % 26] + "م" for i in range(35)]
case("شرط: ایک دور میں 30 سے زیادہ کام نہیں", "\n" * 40, None, ["30 کام ہو چکے"], [SAVED], library=H + "".join(f"{w}ٌ : نوعٌ\n" for w in words),
     ask="".join(f"هلْ كللُ {w}ٍ طيرٌ ؟\n" for w in words))

# ---------------- لِمَ
BASE = H + ZAID
def lim(title, ask, answers, added="", has=(), hasnt=(), library=BASE):
    case("لِمَ: " + title, answers, library + added if added else None, has, hasnt, library=library, ask=ask)
Z = "'زيد' حييٌ\n"
lim("وجہ پوچھے، دو سطریں لکھے، وجہ دکھائے", "لِمَ 'زيد' حييٌ ؟\n", "فرس\nہاں\n", "'زيد' فرسٌ\nكللُ فرسٍ حييٌ\n",
    ["کون سی چیز ہونے کی وجہ سے؟", SAVED, "سیدھی لکھی سطر کو چھوڑ کر: کیونکہ"], library=BASE + Z)
lim("وجہ پہلے سے ہو تو نہ پوچھے", "لِمَ 'زيد' حييٌ ؟\n", "", "", ["سیدھی لکھی سطر کو چھوڑ کر"], ["وجہ سے؟"], library=BASE + Z + "'زيد' فرسٌ\nكللُ فرسٍ حييٌ\n")
lim("ثبوت قاعدے سے ہو تو نہ پوچھے", "لِمَ كللُ فرسٍ تنفسٌ ؟\n", "", "", [], ["وجہ سے؟"], library=BASE + "كللُ فرسٍ حييٌ\n")
lim("«ہر» کی وجہ", "لِمَ كللُ فرسٍ طيرٌ ؟\n", "حيي\nہاں\n", "كللُ فرسٍ حييٌ\nكللُ حييٍ طيرٌ\n", [SAVED], library=BASE + "كللُ فرسٍ طيرٌ\n")
lim("آدھی وجہ پہلے سے: صرف باقی سطر", "لِمَ 'زيد' حييٌ ؟\n", "فرس\nہاں\n", "كللُ فرسٍ حييٌ\n", [SAVED], library=BASE + Z + "'زيد' فرسٌ\n")
lim("«لا» والی بات", "لِمَ 'زيد' لا طيرٌ ؟\n", "فرس\nہاں\n", "'زيد' فرسٌ\nلا شيءَ فرسٍ طيرٌ\n", [SAVED], library=BASE + "لا 'زيد' طيرٌ\n")
lim("معلوم نہ ہو", "لِمَ 'زيد' حييٌ ؟\n", "\n", "", ["ابھی معلوم نہیں"], [SAVED], library=BASE + Z)
lim("ثابت نہیں: پہلے ہاں/نہیں، پھر وجہ", "لِمَ 'زيد' طيرٌ ؟\n", "ہاں\nہاں\nفرس\nہاں\n", "'زيد' طيرٌ\n'زيد' فرسٌ\nكللُ فرسٍ طيرٌ\n", ["کیا یہ درست ہے", "وجہ سے؟"])
lim("نسبت کی وجہ ابھی نہیں", "لِمَ 'زيد' (تحتٌ) 'زيد' ؟\n", "", "", ["اس شکل کی بات کی وجہ"], [SAVED], library=BASE + "تحتٌ : نسبةٌ\n'زيد' (تحتٌ) 'زيد'\n")

# ---------------- أييُ
AY = "أييُ حييٍ فرسٌ ؟\n"
case("أييُ: صرف فصل پوچھے، تعریف لکھے", "صهل\nہاں\n", JANDAR + SAHL + TAREEF, ["الگ کرتی ہے؟", SAVED, "سوال 1: قیمت"], ["کی جنس کیا"], ask=AY)
case("أييُ: لفظ سرے سے نہ ہو", "صهل\nہاں\n", HAYY + SAHL + TAREEF, [SAVED], library=HAYY, ask=AY)
case("أييُ: تعریف پہلے سے ہو تو نہ پوچھے", "", None, ["سوال 1: قیمت"], ["الگ کرتی"], library=JANDAR + SAHL + TAREEF, ask=AY)
case("أييُ: فصل معلوم نہیں", "\n", None, ["ابھی معلوم نہیں"], [SAVED], ask=AY)

# ---------------- کھلی لائبریری کے لفظ سے اپنی لائبریری میں محفوظ
NABAT = "شجرٌ : نوعٌ\nنبتٌ : نوعٌ\n"
def borrow(title, other, ask, answers, added, agent=ASK + "إنْ س مجهلٌ فَ س (فتحٌ) 'jandar'\n", check="سوال 1: قیمت", saves=True):
    with tempfile.TemporaryDirectory() as work:
        home = make(work, library=other, ask=ask)
        (home / "nabat").mkdir(); mine = home / "nabat/library.txt"
        mine.write_text(NABAT, encoding="utf-8"); (home / "nabat/agent.txt").write_text(agent, encoding="utf-8")
        words = [fiker, "--agent", "agents/nabat", "sawal.txt"]
        p = subprocess.run(words, cwd=work, input=answers.encode(), capture_output=True); out = p.stdout.decode()
        good = (SAVED in out) == saves and mine.read_text(encoding="utf-8") == NABAT + added and (home / "jandar/library.txt").read_text(encoding="utf-8") == other
        again = subprocess.run(words, cwd=work, input=b"", capture_output=True); more = again.stdout.decode()
        good = good and again.returncode == 0 and check in more and "جنس کیا" not in more and "نہیں کھلی" not in more
        say("کھلی لائبریری: " + title, good, out + more + mine.read_text(encoding="utf-8"))
borrow("اس کے لفظ سے تعریف", HAYY + SAHL, MA, "حيي\nصهل\nہاں\n", HAYY + SAHL + TAREEF)
borrow("وہاں تعریف والا لفظ یہاں جنس بنے", HAYY + SAHL + TAREEF, "ما حصانٌ ؟\n", "فرس\nنبت\nہاں\n", FARAS + "حصانٌ : فرسٌ × نبتٌ\n")
borrow("آدھے لفظ اپنے، آدھے اس کے", HAYY, MA, "حيي\nنبت\nہاں\n", HAYY + "فرسٌ : حييٌ × نبتٌ\n")
TAHT = "تحتٌ : نسبةٌ\n"
borrow("صرف وہاں لکھا فرد", HAYY + "'زيد' : فردٌ\n", "هلْ 'زيد' شجرٌ ؟\n", "ہاں\nہاں\n", "'زيد' : فردٌ\n'زيد' شجرٌ\n", check="سوال 1: ہاں")
borrow("صرف وہاں لکھی نسبت اور فرد", TAHT + "'ا' : فردٌ\n'ب' : فردٌ\n", "هلْ 'ا' (تحتٌ) 'ب' ؟\n", "ہاں\nہاں\n",
       "'ا' : فردٌ\n" + TAHT + "'ب' : فردٌ\n'ا' (تحتٌ) 'ب'\n", check="سوال 1: ہاں")
borrow("وہاں کی بات سے جواب، کچھ نہ پوچھے", HAYY + "'زيد' : فردٌ\n'زيد' حييٌ\n", "هلْ 'زيد' حييٌ ؟\n", "", "", check="سوال 1: ہاں", saves=False)
case("کسی لائبریری میں نہ ہو تو پہلے جیسا ایرر", "", None, ["سوالوں میں ایرر ہے"], ["کیا یہ درست ہے"], 1, ask="هلْ 'عمر' حييٌ ؟\n")
print(f"کل {count}، فیل: {bad}")
sys.exit(1 if bad else 0)
