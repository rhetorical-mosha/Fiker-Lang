# Fiker Lang 1.5

Fiker is a small language for reasoning. You write statements in Arabic words, ask questions, and get each answer in Urdu with its proof.

Version 1.5 is in [`fiker-1.5/`](fiker-1.5/). The engine is written in C and comes with an algebra library. It also has the hand, which asks a person for what it does not know, checks it, and saves it after a yes.

```
make -C fiker-1.5/src
fiker-1.5/src/fiker fiker-1.5/sample.txt     answer every line of a file
fiker-1.5/src/fiker --version                show the version
```

The full description is in Urdu in [`fiker-1.5/README.md`](fiker-1.5/README.md).

On the same 8,426 test programs, 1.5 is about 30 times faster than the earlier Python version of Fiker (962 s against 32 s in total). This compares two Fiker engines. It does not mean Fiker is faster than Python the language.

## Licence

Apache License 2.0, see [LICENSE](LICENSE).

---

## Fiker 1.0, the earlier Python version

The Python files at the top of this repository are 1.0. The rest of this page describes them.

Fiker is a small language for reasoning. You write statements, one to a line, and ask questions or draw conclusions. Fiker answers each line and shows the proof step by step, naming the lines it used. When a conclusion does not follow, it refuses it and gives a counterexample.

Programs use Arabic letters and are read from right to left, sums too: in the examples below, ten divided by three has the ten on the right. Every answer and error message is in Urdu.

### Run it

You need Python 3.11 or newer. Nothing else has to be installed.

```
python fiker.py sample.txt     answer every line of a file
python fiker.py                type the lines yourself, then press Enter on an empty line
python fiker.py --version      show the version
```

The first command also writes `sample.output.html`, a page with the same answers. On some systems the command is `python3`.

### A first program

This is `sample.txt`:

<div dir="rtl">

```text
كللُ بشرٍ حييٌ
كللُ حييٍ جسمٌ
'سقراط' بشرٌ
إذنْ 'سقراط' جسمٌ
إذنْ كللُ حييٍ بشرٌ

'سقراط' حجرٌ ؟
2 + 3 × 4 ؟
10 ÷ 3 ؟
```

</div>

It says: every human is living, every living thing is a body, Socrates is human. Therefore Socrates is a body. The second conclusion, "therefore every living thing is human", is wrong on purpose. The questions ask whether Socrates is a stone, and for two sums.

This is what Fiker prints:

<div dir="rtl">

```text
سطر 5 ٹھیک نہیں۔
8 سطریں: 3 قبول، 1 ثابت، 2 قیمت، 1 معلوم نہیں، 1 رد

سطر 1، حکم: قبول
  كللُ بشرٍ حييٌ

سطر 2، حکم: قبول
  كللُ حييٍ جسمٌ

سطر 3، حکم: قبول
  'سقراط' بشرٌ

سطر 4، نتیجہ: ثابت
  إذنْ 'سقراط' جسمٌ
  یعنی 'سقراط' جسم ہے
  1. 'سقراط' بشر ہے (سطر 3)
  2. اگر 'سقراط' بشر ہے تو 'سقراط' حيي ہے (سطر 1، قاعدہ 1)
  3. 'سقراط' حيي ہے (قاعدہ 2، قدم 1 اور 2)
  4. اگر 'سقراط' حيي ہے تو 'سقراط' جسم ہے (سطر 2، قاعدہ 1)
  5. 'سقراط' جسم ہے (قاعدہ 2، قدم 3 اور 4)

سطر 5، نتیجہ: رد
  إذنْ كللُ حييٍ بشرٌ
  یعنی ہر س: اگر س حيي ہے تو س بشر ہے
  ہو سکتا ہے کہ اوپر کی سب سطریں سچ ہوں اور یہ نہ ہو۔ مثال: س حيي ہے، بشر نہیں، جسم ہے؛ 'سقراط' حيي ہے، بشر ہے، جسم ہے

سطر 7، سوال: معلوم نہیں
  'سقراط' حجرٌ ؟
  کیا 'سقراط' حجر ہے؟
  اوپر کی سطروں کے ساتھ یہ بات بھی ہو سکتی ہے اور اس کا الٹ بھی

سطر 8، سوال: قیمت
  2 + 3 × 4 ؟
  14
  1. 2 + 3 × 4 = 14 (حساب)

سطر 9، سوال: قیمت
  10 ÷ 3 ؟
  10/3، تقریباً 3.3333
  1. 10 ÷ 3 = 10/3 (حساب)
```

</div>

### Main words and signs

Each answer below is the one Fiker gives to the last line of the example.

| Word | Meaning | Example | Answer |
|---|---|---|---|
| <code dir="rtl">كللُ</code> | every | <code dir="rtl">كللُ بشرٍ حييٌ</code><br><code dir="rtl">'زيد' بشرٌ</code><br><code dir="rtl">إذنْ 'زيد' حييٌ</code> | <code dir="rtl">ثابت</code> |
| <code dir="rtl">ليسَ</code> | not | <code dir="rtl">كللُ حجرٍ ليسَ حييً</code><br><code dir="rtl">'زيد' حييٌ</code><br><code dir="rtl">'زيد' حجرٌ ؟</code> | <code dir="rtl">نہیں</code> |
| <code dir="rtl">إنْ … فَ …</code> | if … then … | <code dir="rtl">إنْ 'زيد' طلبٌ فَ 'زيد' نجحٌ</code><br><code dir="rtl">'زيد' طلبٌ</code><br><code dir="rtl">'زيد' نجحٌ ؟</code> | <code dir="rtl">ہاں</code> |
| <code dir="rtl">وَ</code> | and | <code dir="rtl">'زيد' كتبٌ وَ شعرٌ</code><br><code dir="rtl">'زيد' شعرٌ ؟</code> | <code dir="rtl">ہاں</code> |
| <code dir="rtl">أوْ</code> | or | <code dir="rtl">'زيد' بشرٌ أوْ حجرٌ</code><br><code dir="rtl">'زيد' ليسَ حجرً</code><br><code dir="rtl">'زيد' بشرٌ ؟</code> | <code dir="rtl">ہاں</code> |
| <code dir="rtl">إذنْ</code> | therefore: Fiker must prove this line | <code dir="rtl">كللُ بشرٍ حييٌ</code><br><code dir="rtl">'زيد' بشرٌ</code><br><code dir="rtl">إذنْ 'زيد' حييٌ</code> | <code dir="rtl">ثابت</code> |
| <code dir="rtl">فرضٌ</code> | suppose | <code dir="rtl">كللُ بشرٍ حييٌ</code><br><code dir="rtl">فرضٌ س بشرٌ</code><br><code dir="rtl">إذنْ س حييٌ</code> | <code dir="rtl">ثابت</code> |

| Sign | Meaning | Example | Answer |
|---|---|---|---|
| <code dir="rtl">؟</code> | a question | <code dir="rtl">'زيد' بشرٌ ؟</code> | <code dir="rtl">معلوم نہیں</code> |
| <code dir="rtl">' '</code> | the name of one person or thing | <code dir="rtl">'زيد' بشرٌ</code><br><code dir="rtl">'زيد' بشرٌ ؟</code> | <code dir="rtl">ہاں</code> |
| <code dir="rtl">:</code> | a definition | <code dir="rtl">بشرٌ : حييٌ + نطقٌ</code><br><code dir="rtl">'زيد' بشرٌ</code><br><code dir="rtl">'زيد' نطقٌ ؟</code> | <code dir="rtl">ہاں</code> |
| <code dir="rtl">( )</code> | a relation between two things, or grouping in sums | <code dir="rtl">س (صغرٌ) ص : س &lt; ص</code><br><code dir="rtl">3 (صغرٌ) 5 ؟</code> | <code dir="rtl">ہاں</code> |
| <code dir="rtl">+ − × ÷</code> | arithmetic, always exact | <code dir="rtl">2 + 3 × 4 ؟</code> | <code dir="rtl">14</code> |
| <code dir="rtl">^</code> | power; 5² works too | <code dir="rtl">2 × 3^2 ؟</code> | <code dir="rtl">18</code> |
| <code dir="rtl">√</code> | square root | <code dir="rtl">√16 + √2 ؟</code> | <code dir="rtl">4 + √2</code> |
| <code dir="rtl">π</code> | pi | <code dir="rtl">2 × π ؟</code> | <code dir="rtl">2 × π</code> |
| <code dir="rtl">=</code> | equal | <code dir="rtl">ا = 5</code><br><code dir="rtl">ا + 3 = 8 ؟</code> | <code dir="rtl">ہاں</code> |
| <code dir="rtl">&lt; &gt;</code> | less than, more than | <code dir="rtl">7 &gt; 3 ؟</code> | <code dir="rtl">ہاں</code> |

The answers are:

| Answer | Meaning |
|---|---|
| <code dir="rtl">ثابت</code> | proved |
| <code dir="rtl">رد</code> | refused: the conclusion does not follow |
| <code dir="rtl">ہاں</code> / <code dir="rtl">نہیں</code> | yes / no |
| <code dir="rtl">معلوم نہیں</code> | unknown: the lines above allow both |
| <code dir="rtl">ابھی طے نہیں</code> | not settled: Fiker reached one of its limits, or needs a library |
| <code dir="rtl">قیمت</code> | the value of a sum |
| <code dir="rtl">قبول</code> | accepted: a statement, not a question |
| <code dir="rtl">ایرر</code> | a mistake in the line, with the reason |

Things to know when writing:

- Your own words have exactly three Arabic letters, and the last letter carries a vowel mark: <code dir="rtl">بشرٌ</code> normally, <code dir="rtl">بشرٍ</code> after <code dir="rtl">كللُ</code>, <code dir="rtl">بشرً</code> after <code dir="rtl">ليسَ</code>.
- <code dir="rtl">ا ب ج د ه</code> are constants with one value. <code dir="rtl">س ص ع ش ض غ</code> are variables that stand for anything.

### What 1.0 does not do

- It does not solve equations or prove rules about all numbers. Those need an algebra library, which will come later, separately. Until then some messages name a file, `algebra.py`, that is not part of 1.0.
- It has no geometry. That will also come later as a library.
- It is not a general-purpose programming language: there are no loops, no input and no access to files.
- Its search for a proof has a fixed limit. Past it, the answer is <code dir="rtl">ابھی طے نہیں</code>, never a guess.
- Messages are in Urdu only, and so are the comments in the source code.

### Libraries

A library is one Python file that adds laws or relation words without changing the language. Fiker finds a library in its own folder, or in a folder beside it when the file has the folder's name, as in `algebra/algebra.py`. It runs a library when a program needs it, so keep only libraries you trust there.

[`skills/extend-fiker/SKILL.md`](skills/extend-fiker/SKILL.md) is a guide for AI assistants, and for people, on adding a library, a word or a sign. It comes with a small working library.

### How it works

Seven files, each one stage: `lexer.py`, `parser.py`, `resolver.py`, `elaborator.py`, `kernel.py`, `evaluator.py`, `output.py`. Keep them in one folder. The kernel holds the rules of proof, and it checks every step again before an answer is shown.

Run the tests from this folder:

```
python -m unittest discover -s tests
python -m unittest discover -s skills/extend-fiker/example
```

Tests that need the algebra library are skipped while it is absent.

### Licence

Apache License 2.0, see [LICENSE](LICENSE). Copyright 2026 The Fiker Lang Authors. The licence covers the code. It does not give permission to use the name Fiker as a trademark.
