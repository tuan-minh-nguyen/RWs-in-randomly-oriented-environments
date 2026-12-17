#!/usr/bin/env python3
"""Guard on the library root `OrientedLines.lean`.

Lake builds every module under `OrientedLines/` because of the glob, but the
axiom scan and every other whole-library check start from `import
OrientedLines`.  A module that the root cannot reach, directly or transitively,
is built but never inspected by them.  This script fails if such a module
exists, and keeps the root's own import list sorted and duplicate-free.

    python3 scripts/check_library_root.py
"""
from __future__ import annotations

import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
LIBRARY = "OrientedLines"
IMPORT = re.compile(r"(?m)^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z_][A-Za-z0-9_.]*)\s*$")


def module_path(module: str) -> pathlib.Path:
    return ROOT / (module.replace(".", "/") + ".lean")


def main() -> int:
    modules = sorted(".".join(path.relative_to(ROOT).with_suffix("").parts)
                     for path in (ROOT / LIBRARY).rglob("*.lean"))
    root_file = ROOT / f"{LIBRARY}.lean"
    listed = [name for name in IMPORT.findall(root_file.read_text(encoding="utf-8"))
              if name.startswith(LIBRARY)]

    failures: list[str] = []
    if listed != sorted(listed):
        failures.append("the root's import list is not sorted")
    if len(listed) != len(set(listed)):
        failures.append("the root's import list repeats a module")
    for name in listed:
        if not module_path(name).is_file():
            failures.append(f"{name}: imported by the root but missing on disk")

    reached: set[str] = set()

    def walk(module: str) -> None:
        path = module_path(module)
        if module in reached or not path.is_file():
            return
        reached.add(module)
        for name in IMPORT.findall(path.read_text(encoding="utf-8")):
            if name.startswith(LIBRARY):
                walk(name)

    walk(LIBRARY)
    for module in modules:
        if module not in reached:
            failures.append(f"{module}: built by the glob but unreachable from {LIBRARY}.lean, "
                            "so the whole-library checks never see it")

    for failure in failures:
        print(f"library-root: {failure}", file=sys.stderr)
    if failures:
        return 1
    print(f"LIBRARY-ROOT GUARD OK ({len(modules)} modules, all reachable)")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
