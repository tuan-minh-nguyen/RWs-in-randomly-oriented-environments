#!/usr/bin/env python3
"""Check that the inline mathematics of README.md survives GitHub's Markdown pass.

GitHub applies CommonMark escape processing and table splitting *before* it
extracts inline mathematics, so several characters that are harmless in a LaTeX
document silently corrupt a formula, or truncate the table row that holds it:

* a raw `|` ends the table cell, so the rest of the row is dropped;
* `\\,` `\\{` `\\}` lose their backslash;
* `*` pairs with another `*` in the same cell and becomes emphasis;
* `<` and `>` are escaped to entities;
* `_` straight after `}` opens emphasis against a later `_`.

Fenced ```math blocks are not affected and are only checked for balance.
"""

from __future__ import annotations

import re
import sys
from pathlib import Path

INLINE = re.compile(r"(?<!\$)\$(?!\$)((?:[^$\n])+?)\$(?!\$)")
BLOCK = re.compile(r"```math\n(.*?)\n```", re.S)


def main() -> int:
    root = Path(sys.argv[1] if len(sys.argv) > 1 else ".")
    path = root / "README.md"
    text = path.read_text(encoding="utf-8")
    problems: list[str] = []

    for number, line in enumerate(text.split("\n"), 1):
        in_table = line.startswith("|")
        for match in INLINE.finditer(line):
            formula = match.group(1)
            if in_table and "|" in formula:
                problems.append(
                    f"README.md:{number}: `|` inside a table cell truncates the row: {formula}")
            if re.search(r"\\[^A-Za-z]", formula):
                problems.append(
                    f"README.md:{number}: backslash before a non-letter is eaten: {formula}")
            if "*" in formula:
                problems.append(f"README.md:{number}: `*` becomes emphasis: {formula}")
            if "<" in formula or ">" in formula:
                problems.append(f"README.md:{number}: `<` or `>` is escaped: {formula}")
            if "}_" in formula:
                problems.append(f"README.md:{number}: `}}_` opens emphasis: {formula}")

    # every row of a table must have the same number of cells as its header
    header_cells = None
    for number, line in enumerate(text.split("\n"), 1):
        if not line.startswith("|"):
            header_cells = None
            continue
        cells = len(line.split("|")) - 2
        if header_cells is None:
            header_cells = cells
        elif cells != header_cells:
            problems.append(
                f"README.md:{number}: {cells} cells, but the table's header has {header_cells}")

    if BLOCK.search(text) is None and "```math" in text:
        problems.append("README.md: an unbalanced ```math fence")

    if problems:
        print("README MATH GUARD FAILED")
        for problem in problems:
            print("  " + problem)
        return 1
    inline = sum(len(INLINE.findall(line)) for line in text.split("\n"))
    print(f"README MATH GUARD OK ({inline} inline formulas, {len(BLOCK.findall(text))} blocks)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
