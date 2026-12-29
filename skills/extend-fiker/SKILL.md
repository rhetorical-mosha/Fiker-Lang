---
name: extend-fiker
description: Use when adding a library, a new word, a new law or a new sign to the Fiker language, or when a Fiker program needs something the language cannot do yet.
---

# Extend Fiker

The base of Fiker is seven files: `lexer.py`, `parser.py`, `resolver.py`, `elaborator.py`, `kernel.py`, `evaluator.py`, `output.py`. **Do not change them.** Almost everything new belongs in a library, which is one separate Python file. The base changes only when a library cannot do the job and the project owner has said yes.

## Order of work

1. **Try the language first.** Write the wish as a Fiker program and run it: `python fiker.py try.txt`. A definition may already do it, such as `س (صغرٌ) ص : س < ص`.
2. **Ask the owner about the words and rules.** Which new word, what it means and which laws it brings are the owner's decisions. Propose them with a few example lines and the answers you expect.
3. **Write a library.** Start from [example/factorial.py](example/factorial.py).
4. **Write its tests, then run all tests.** Every existing test must still pass.
5. **Only if a library cannot do it,** follow "Changing the base" below.

## What a library can and cannot do

| Can | Cannot |
|---|---|
| Add laws, written in Fiker | Add a sign such as `≤` |
| Add relation words, used in brackets: `120 (عملٌ) 5` | Add a keyword or a new sentence form |
| Suggest the next steps of a proof | Skip the kernel's check of those steps |
| Find an unknown value from its laws | Change how arithmetic is calculated |

## The parts of a library

| Part | Needed | What it is |
|---|---|---|
| `LIBRARY = "name"` | yes | Must stand at the start of a line. This is how Fiker recognises the file |
| `LAWS = {title: law}` | yes | Each law is one line of Fiker |
| `help(book, known, goal)` | yes, if there are no `WORDS` | Writes proof steps into `book` and returns their numbers |
| `reason(facts, every)` | no | Says why a line stayed undecided |
| `WORDS = {word: parties}` | for new words | Three letters without vowel marks, and how many things it relates. Fiker reads this without running the file, so write one plain entry to a line and put the closing `}` at the start of its own line |
| `begin(court, library, names)` | with `WORDS` | Returns a fresh object for each program |

The object from `begin` has `name`, `laws`, `help`, `reason`, `speaks(part)`, `trouble(meaning)`, `because(fact)` and `about(asked)`. The example shows each one in its shortest form. Its laws must use the program's own `Name` for the word, as `ours` does in the example.

`known` maps each fact to its step number. `goal` is the fact to prove, or `None` while Fiker looks for a contradiction. The main tools of `book` (class `Book` in `kernel.py`):

- `book.law(title, *things)`: use a law, putting `things` in place of its letters
- `book.result(rule, *steps)`: from "if A then B" and A, get B. Join two facts first with `book.both(one, two)`
- `book.sum(Same(term, answer))`: a step proved by arithmetic
- `book.equal(equality, step, fact)`: replace equals in a step
- `book[number]`: the fact of a step

Rules to keep:

- **A false law breaks everything.** Every step is checked, but laws are taken as given and only tried on a few numbers. State each law with all its conditions, such as "the divisor is not zero".
- Choose a word that no other library, test or example uses. A program that defines the word itself does not get the library.
- `begin` can be called with an empty `names`, so use `names.get(word)`. `reason` returns an empty text when the reason is not this library's.
- `help` runs many times, so keep it small and set a limit like `MOST` in the example.
- Messages for the user are in short, simple Urdu.
- Use only the Python standard library.

**Where it goes.** During development, put it in a folder beside Fiker's folder, with the same name: `factorial/factorial.py`. Fiker then finds it by itself. Do not add it to this repository unless the owner asks. The example is not loaded, because it is inside `skills/`.

**Its own guide.** Each library has its own guide and its own list of words. They do not go into the guide of the language.

## Tests

[example/test_factorial.py](example/test_factorial.py) is the model. A new library, word or sign needs:

- a right and a wrong input for every law and every rule
- a question that finds an unknown value, if it can
- input it must refuse, with the message
- a program that gives the same word its own meaning, which must still work
- the same line without the library

```
python -m unittest discover -s tests
python -m unittest discover -s skills/extend-fiker/example
```

Run both on Python 3.11 and on the newest Python, once without the library and once with it beside Fiker. Never change or skip an old test to make it pass.

## Changing the base

Stop before you edit any of the seven files. Show the owner:

1. a short program that fails, with its real output
2. what you tried in a library, and why it cannot work there
3. the smallest change, the files it touches, and which old programs could change their answer

Wait for a clear yes. Then follow the stages in order. Most signs need only some of them:

| Stage | What a new sign or word changes there |
|---|---|
| `lexer.py` | `SYMBOLS` for a sign, `SAME_SYMBOL` for another way to type it, `HINTS` if it was refused before, `KEYWORDS` and `KEYWORD_SPELLING` for a keyword |
| `parser.py` | where it may stand, its strength beside other signs, the part of the tree it makes, its error messages |
| `resolver.py` | how to look for names inside the new part |
| `elaborator.py` | its meaning in simple logic, and how it reads in Urdu |
| `kernel.py` | only if it is a new kind of term. Do not add a rule of proof when a law can do it |
| `evaluator.py` | how to calculate it, exactly and never rounded |
| `output.py` | only if it needs its own look |

Prefer to turn the new sign into parts that exist already, in `parser.py` or `elaborator.py`. Then the kernel stays as it is.

For each stage you change, add a right and a wrong test to that stage's test file. A new sign gets its lesson in the guide of the language and a row in `README.md`. Run each example and copy its real output.

## Finished when

- every old and new test passes
- the seven files are unchanged, or the owner approved each change
- the owner has a short report: what was added, what was tested, what it cannot do
