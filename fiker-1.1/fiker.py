"""Fiker 1.0: write statements, draw conclusions, and get each answer with its proof.

    python fiker.py sample.txt     answer every line of a file, and write sample.output.html beside it
    python fiker.py                type the lines yourself
    python fiker.py --version      show the version
"""

import sys

__version__ = "1.0"

if sys.version_info < (3, 11):
    sys.exit("Fiker needs Python 3.11 or newer.")

import output


def main():
    for stream in (sys.stdin, sys.stdout, sys.stderr):      # some Windows setups cannot print Urdu otherwise
        if hasattr(stream, "reconfigure"):
            stream.reconfigure(encoding="utf-8")
    given = sys.argv[1:]
    if given in (["--version"], ["-V"]):
        print(f"Fiker {__version__}")
    elif len(given) > 1 or given and given[0].startswith("-"):
        print(__doc__.strip())
        sys.exit(0 if given in (["--help"], ["-h"]) else 2)
    else:
        output.main()


if __name__ == "__main__":
    main()
