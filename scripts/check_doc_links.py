#!/usr/bin/env python3
"""Every repository path linked from a Markdown document must exist.

The status table of ``README.md`` and the plan in ``docs/`` point at the Lean
modules that carry each result.  A link that no longer resolves is a silent
claim about a file that is not there, so the build refuses it.  Links to the
web are left alone; a fragment after ``#`` is ignored, since it addresses a
line of the target rather than a file.
"""

from __future__ import annotations

import pathlib
import re
import sys

LINK = re.compile(r"\]\(([^)\s]+)\)")
DOCS = ["README.md", "docs/PLAN.md", "docs/PROOF-GRAPH.md"]


def main() -> int:
    root = pathlib.Path(__file__).resolve().parent.parent
    broken: list[str] = []
    checked = 0
    for name in DOCS:
        path = root / name
        if not path.exists():
            continue
        text = path.read_text(encoding="utf-8")
        for target in LINK.findall(text):
            if target.startswith(("http://", "https://", "mailto:", "#")):
                continue
            checked += 1
            if not ((root / name).parent / target.split("#", 1)[0]).exists():
                broken.append(f"{name}: {target}")
    if broken:
        print("DOC LINK GUARD FAILED")
        for item in sorted(set(broken)):
            print(f"  {item}")
        return 1
    print(f"DOC LINK GUARD OK ({checked} repository links)")
    return 0


if __name__ == "__main__":
    sys.exit(main())
