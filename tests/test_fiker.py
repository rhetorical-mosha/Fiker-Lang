"""Tests for the fiker.py command: python3 -m unittest discover -s tests -p test_fiker.py"""

import os
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def fiker(*given, typed="", **settings):
    done = subprocess.run([sys.executable, str(ROOT / "fiker.py"), *map(str, given)], input=typed.encode(), capture_output=True,
                          env={**os.environ, **settings})
    return done.returncode, done.stdout.decode("utf-8"), done.stderr.decode("utf-8")


class Command(unittest.TestCase):
    def test_version(self):
        self.assertEqual(fiker("--version")[:2], (0, f"Fiker 1.0{os.linesep}"))

    def test_help(self):
        self.assertIn("python fiker.py sample.txt", fiker("--help")[1])
        self.assertEqual([fiker("--help")[0], fiker("--unknown")[0], fiker("one.txt", "two.txt")[0]], [0, 2, 2])

    def test_sample(self):
        """The sample runs even where the console encoding has no Urdu letters."""
        with tempfile.TemporaryDirectory() as folder:
            program = Path(folder) / "sample.txt"
            program.write_bytes((ROOT / "sample.txt").read_bytes())
            code, said, wrong = fiker(program, PYTHONIOENCODING="cp1252")
            self.assertEqual((code, wrong), (0, ""))
            self.assertIn("8 سطریں: 3 قبول، 1 ثابت، 2 قیمت، 1 معلوم نہیں، 1 رد", said)
            self.assertTrue((Path(folder) / "sample.output.html").is_file())

    def test_typed(self):
        self.assertIn("  14", fiker(typed="2 + 3 × 4 ؟\n\n\n")[1])


if __name__ == "__main__":
    unittest.main()
