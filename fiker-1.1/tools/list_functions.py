"""FUNCTIONS.md بناتا ہے: ہر فائل کی کلاسیں اور فنکشن، ایک ایک سطر میں۔

    python3 tools/list_functions.py

کوڈ بدلے تو دوبارہ چلائیں۔
"""

import ast
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
FILES = ("fiker", "lexer", "parser", "resolver", "elaborator", "kernel", "evaluator", "output")


def first_line(node):
    doc = ast.get_docstring(node)
    return f" — {doc.strip().splitlines()[0]}" if doc else ""


def entries(body, indent=""):
    for node in body:
        if isinstance(node, ast.ClassDef):
            yield f"{indent}- `{node.lineno}` **class {node.name}**{first_line(node)}"
            yield from entries(node.body, indent + "  ")
        elif isinstance(node, (ast.FunctionDef, ast.AsyncFunctionDef)):
            names = ", ".join(a.id if isinstance(a, ast.Name) else a.arg
                              for a in node.args.posonlyargs + node.args.args + node.args.kwonlyargs)
            yield f"{indent}- `{node.lineno}` {node.name}({names}){first_line(node)}"


def main():
    out = ["# فنکشنوں کی فہرست", "",
           "`tools/list_functions.py` سے بنی ہے، ہاتھ سے نہ بدلیں۔ شروع کا عدد سطر کا نمبر ہے۔"]
    for name in FILES:
        source = (ROOT / f"{name}.py").read_text(encoding="utf-8")
        out += ["", f"## {name}.py ({len(source.splitlines())} سطریں)", ""]
        out += entries(ast.parse(source).body)
    (ROOT / "FUNCTIONS.md").write_text("\n".join(out) + "\n", encoding="utf-8")


if __name__ == "__main__":
    main()
