# Changelog

## 1.5 (2027-01-01)

Fiker Lang 1.5, in `fiker-1.5/`.

- The engine is rewritten in C, with an algebra library (`algebra.so`)
- Four question words: ما, هلْ, لِمَ and أييُ
- The hand (`--agent`): asks for what is unknown, checks it, and saves it after a yes
- About 30 times faster than the earlier Python version of Fiker

## 1.0 (2026-12-29)

First public release: the basic language.

- Statements, questions, conclusions, suppositions and definitions, with a proof for each answer
- Exact arithmetic with + − × ÷, powers, square roots and π
- Answers in the terminal and as an HTML page
- A way to add libraries as separate files, with a guide for AI assistants in `skills/extend-fiker`
- Tested on Python 3.11, 3.12 and 3.13 on Linux

Algebra and geometry are not part of this release. They will come later as separate libraries.
