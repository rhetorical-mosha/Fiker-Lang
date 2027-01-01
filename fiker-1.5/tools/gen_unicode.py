"""src/unicode_data.h بناتا ہے: NFC کی جدولیں، حرف اور اعراب (L, M) اور خالی جگہ کی حدیں، Python کے unicodedata سے۔"""
import sys, unicodedata

def ranges(test):
    out, start = [], None
    for c in range(0x110000):
        if test(chr(c)):
            if start is None: start = c
        elif start is not None:
            out.append((start, c - 1)); start = None
    if start is not None: out.append((start, 0x10FFFF))
    return out

def table(name, rows, kind, fmt):
    print(f"static const {kind} {name}[] = {{")
    for i in range(0, len(rows), 6):
        print("    " + " ".join(fmt(r) + "," for r in rows[i:i+6]))
    print("};")

print("/* tools/gen_unicode.py کی بنائی ہوئی فائل، ہاتھ سے نہ بدلیں */")
print("typedef struct { uint32_t lo, hi; } URange;")
table("U_LETTER_MARK", ranges(lambda c: unicodedata.category(c)[0] in "LM"), "URange", lambda r: "{0x%X,0x%X}" % r)
table("U_SPACE", ranges(lambda c: c.isspace()), "URange", lambda r: "{0x%X,0x%X}" % r)
table("U_PRINTABLE", ranges(lambda c: c.isprintable()), "URange", lambda r: "{0x%X,0x%X}" % r)

ccc = [(c, unicodedata.combining(chr(c))) for c in range(0x110000) if unicodedata.combining(chr(c))]
print("typedef struct { uint32_t c; uint8_t ccc; } UClass;")
table("U_CLASS", ccc, "UClass", lambda r: "{0x%X,%d}" % r)

decomp, comp = [], []
for c in range(0x110000):
    if 0xAC00 <= c <= 0xD7A3: continue
    d = unicodedata.decomposition(chr(c))
    if not d or d.startswith("<"): continue
    parts = [int(x, 16) for x in d.split()]
    decomp.append((c, parts[0], parts[1] if len(parts) > 1 else 0))
    if len(parts) == 2 and unicodedata.normalize("NFC", chr(parts[0]) + chr(parts[1])) == chr(c):
        comp.append((parts[0], parts[1], c))
print("typedef struct { uint32_t c, one, two; } UDecomp;")
table("U_DECOMP", decomp, "UDecomp", lambda r: "{0x%X,0x%X,0x%X}" % r)
print("typedef struct { uint32_t one, two, c; } UComp;")
table("U_COMP", sorted(comp), "UComp", lambda r: "{0x%X,0x%X,0x%X}" % r)
