#!/usr/bin/env python3
"""Fail-closed guard on the files that give the frozen statement its meaning.

The frozen anchor `Frozen/InvariancePrinciple.lean` is bound by
`frozen-manifest.json` to its own bytes, but its meaning also rests on every
project module it imports, transitively: change `scaledPath` or
`environmentLaw` and the frozen theorem says something else while its own hash
is unmoved.  Those modules are not individually frozen as SEALED definition
anchors, so this script records and verifies their hashes instead.

`docs/FROZEN.md` holds the baseline.  This tool only verifies it; a change to a
listed file is an author decision, not something to rebaseline automatically.

    python3 scripts/check_definition_drift.py            # verify
    python3 scripts/check_definition_drift.py --emit     # print a fresh table
"""
from __future__ import annotations

import argparse
import hashlib
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
ANCHOR = "Frozen/InvariancePrinciple.lean"
BASELINE = ROOT / "docs" / "FROZEN.md"
IMPORT = re.compile(r"(?m)^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z_][A-Za-z0-9_.]*)\s*$")
ROW = re.compile(r"^\|\s*`([^`]+)`\s*\|\s*`([0-9a-f]{64})`\s*\|\s*$")


def module_path(module: str) -> pathlib.Path:
    return ROOT / (module.replace(".", "/") + ".lean")


def closure() -> list[str]:
    """Project modules the anchor's statement imports, transitively.

    The registered provider is skipped: it is proof-side, it imports the whole
    library, and nothing in it bears on what the frozen theorem says.
    """
    seen: set[str] = set()
    order: list[str] = []

    def walk(path: pathlib.Path) -> None:
        for module in IMPORT.findall(path.read_text(encoding="utf-8")):
            target = module_path(module)
            if module in seen or not target.is_file() or module.startswith("Frozen.Providers."):
                continue
            seen.add(module)
            walk(target)
            order.append(str(target.relative_to(ROOT)))

    walk(ROOT / ANCHOR)
    return order


def digest(rel: str) -> str:
    return hashlib.sha256((ROOT / rel).read_bytes()).hexdigest()


def table() -> str:
    rows = "\n".join(f"| `{rel}` | `{digest(rel)}` |" for rel in closure())
    return "| file | sha256 |\n| --- | --- |\n" + rows + "\n"


def main() -> int:
    parser = argparse.ArgumentParser(allow_abbrev=False, description=__doc__)
    parser.add_argument("--emit", action="store_true", help="print a fresh table and exit")
    args = parser.parse_args()
    if args.emit:
        print(table(), end="")
        return 0
    if not BASELINE.is_file():
        print(f"definition-drift: missing baseline {BASELINE.relative_to(ROOT)}", file=sys.stderr)
        return 1
    recorded = {}
    for line in BASELINE.read_text(encoding="utf-8").splitlines():
        match = ROW.match(line)
        if match:
            recorded[match.group(1)] = match.group(2)
    if not recorded:
        print("definition-drift: baseline records no file", file=sys.stderr)
        return 1
    failures = []
    current = closure()
    for rel in current:
        if rel not in recorded:
            failures.append(f"{rel}: in the statement's import closure but not recorded")
        elif recorded[rel] != digest(rel):
            failures.append(f"{rel}: hash drift")
    for rel in recorded:
        if rel not in current:
            failures.append(f"{rel}: recorded but no longer in the statement's import closure")
    for failure in failures:
        print(f"definition-drift: {failure}", file=sys.stderr)
    if failures:
        return 1
    print(f"DEFINITION-DRIFT GUARD OK ({len(current)} files)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
