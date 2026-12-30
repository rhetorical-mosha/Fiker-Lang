"""Tests for factorial.py: a right and a wrong input for every rule.

    python -m unittest discover -s skills/extend-fiker/example
"""

import sys
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[2]))                # the folder that holds Fiker

from evaluator import evaluate, load                    # noqa: E402
from kernel import Answer                               # noqa: E402

LIBRARY = load(HERE / "factorial.py")


class TestFactorial(unittest.TestCase):

    def last(self, *lines, libraries=(LIBRARY,)):
        found = evaluate("\n".join(lines), libraries)
        self.assertEqual([str(error) for error in found.errors], [])
        return found.verdicts[-1]

    def refused(self, *lines):
        errors = evaluate("\n".join(lines), (LIBRARY,)).errors
        self.assertEqual(len(errors), 1)
        return str(errors[0])

    def test_right(self):                               # laws «شروع» and «اگلا»
        self.assertIs(self.last("1 (عملٌ) 0 ؟").answer, Answer.YES)
        self.assertIs(self.last("120 (عملٌ) 5 ؟").answer, Answer.YES)
        self.assertIs(self.last("إذنْ 24 (عملٌ) 4").answer, Answer.PROVED)

    def test_wrong(self):                               # law «ایک ہی جواب»
        self.assertIs(self.last("100 (عملٌ) 5 ؟").answer, Answer.NO)
        self.assertIn("الٹ نکلتا ہے", self.refused("إذنْ 100 (عملٌ) 5"))
        self.assertIn("سطر 1", self.refused("100 (عملٌ) 5"))

    def test_find(self):
        for lines, value in ((("ا (عملٌ) 5", "ا ؟"), "120"), (("ا (عملٌ) 3", "ا + 1 ؟"), "7")):
            found = evaluate("\n".join(lines), (LIBRARY,))
            self.assertEqual([one.text for one in found.values], [value])

    def test_whole_numbers_only(self):
        self.assertIn("2.5 کا فیکٹوریل نہیں ہوتا", self.refused("120 (عملٌ) 2.5"))
        self.assertIn("پورے عدد", " ".join(self.last("5 (عملٌ) 60 ؟").notes))       # past MOST

    def test_word_belongs_to_the_program(self):
        """A program that gives the word its own meaning does not get the library."""
        own = "س (عملٌ) ص : س = ص + 1"
        self.assertIs(self.last(own, "6 (عملٌ) 5 ؟").answer, Answer.YES)
        self.assertIs(self.last(own, "120 (عملٌ) 5 ؟").answer, Answer.NO)

    def test_other_programs(self):
        """A point such as (3، 4) also starts every library with words, here with none of ours in the program."""
        lines = "فرضٌ (س، 4) = (3، 4)", "س ؟"
        self.assertEqual(self.last(*lines).answer, self.last(*lines, libraries=()).answer)

    def test_needs_the_library(self):
        self.assertIs(self.last("120 (عملٌ) 5 ؟", libraries=()).answer, Answer.UNKNOWN)


if __name__ == "__main__":
    unittest.main()
