#!/usr/bin/env python3
"""Fail-closed guard on the frozen statement of Theorem 1.1.

The statement was approved by the author and frozen; `frozen-manifest.json`
binds it.  This script verifies that binding.  It has no update or rebaseline
mode on purpose: a frozen statement is repaired only by an author-approved
versioned successor, never in place.

It checks, and fails on the first thing that is wrong:

* the anchor file is a Lean module whose only top-level declaration is the
  recorded export;
* the five frozen-region markers occur once each, in order;
* the bytes before and after the proof body hash to the recorded values, so the
  statement itself cannot drift;
* the proof body is exactly the one authorised `by sorry`;
* nothing in the project imports the anchor or its provider, or names the
  frozen export, except the anchor itself and the provider;
* no `sorry` or `admit` appears anywhere else in the project, and no project
  file declares an `axiom` or a `constant`.

    python3 scripts/check_frozen_statement.py
"""
from __future__ import annotations

import hashlib
import json
import os
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
MANIFEST = ROOT / "frozen-manifest.json"
MARKERS = ("FROZEN_ANCHOR_PREFIX_BEGIN", "FROZEN_ANCHOR_PROOF_BEGIN",
           "FROZEN_ANCHOR_PROOF_END", "FROZEN_ANCHOR_SUFFIX_BEGIN",
           "FROZEN_ANCHOR_SUFFIX_END")
IMPORT = re.compile(r"(?m)^\s*(?:public\s+)?(?:meta\s+)?import\s+(?:all\s+)?([A-Za-z_][A-Za-z0-9_.]*)\s*$")
DECL = re.compile(r"(?m)^(?:@\[[^\]\n]*\]\s*)*(?:(?:noncomputable|private|protected|public|nonrec)\s+)*"
                  r"(theorem|lemma|def|abbrev|opaque|structure|class|inductive|axiom|constant|instance)\s+"
                  r"([A-Za-z_][A-Za-z0-9_'.]*)")
NAMESPACE = re.compile(r"(?m)^\s*namespace\s+([A-Za-z_][A-Za-z0-9_'.]*)")
PLACEHOLDER = re.compile(r"(?<![A-Za-z0-9_.'])(sorry|admit)(?![A-Za-z0-9_'])")

failures: list[str] = []


def fail(message: str) -> None:
    failures.append(message)


def mask(text: str) -> str:
    """Blank comments and string literals, keeping offsets and newlines."""
    out, index, size, depth = list(text), 0, len(text), 0
    while index < size:
        if depth:
            if text.startswith("/-", index):
                depth, step = depth + 1, 2
            elif text.startswith("-/", index):
                depth, step = depth - 1, 2
            else:
                step = 1
            for k in range(index, min(index + step, size)):
                if out[k] != "\n":
                    out[k] = " "
            index += step
        elif text.startswith("/-", index):
            depth, index = 1, index
            for k in range(index, index + 2):
                out[k] = " "
            index += 2
        elif text.startswith("--", index):
            end = text.find("\n", index)
            end = size if end < 0 else end
            for k in range(index, end):
                out[k] = " "
            index = end
        elif text[index] == '"':
            end, escaped = index + 1, False
            while end < size and (escaped or text[end] != '"'):
                escaped = not escaped and text[end] == "\\"
                end += 1
            for k in range(index, min(end + 1, size)):
                if out[k] != "\n":
                    out[k] = " "
            index = end + 1
        else:
            index += 1
    return "".join(out)


def project_files() -> list[pathlib.Path]:
    # Prune dependency/build and Git trees before traversing, rather than
    # enumerating their Lean files and discarding them afterwards.
    paths: list[pathlib.Path] = []

    def raise_walk_error(error: OSError) -> None:
        raise error

    for directory, subdirs, files in os.walk(ROOT, onerror=raise_walk_error, followlinks=False):
        subdirs[:] = [name for name in subdirs if name not in {".lake", ".git"}]
        paths.extend(pathlib.Path(directory) / name for name in files if name.endswith(".lean"))
    return sorted(paths)


def module_name(path: pathlib.Path) -> str:
    return ".".join(path.relative_to(ROOT).with_suffix("").parts)


def declarations(text: str) -> list[str]:
    """Top-level declaration names, resolved under the file's namespaces."""
    code = mask(text)
    names: list[str] = []
    for match in DECL.finditer(code):
        prefix = ".".join(NAMESPACE.findall(code[:match.start()]))
        name = match.group(2)
        names.append(f"{prefix}.{name}" if prefix else name)
    return names


def main() -> int:
    data = json.loads(MANIFEST.read_text(encoding="utf-8"))
    if data.get("manifest_state") != "AUTHOR_APPROVED":
        fail("manifest_state is not AUTHOR_APPROVED")
    anchors = data.get("anchors") or []
    if len(anchors) != 1:
        fail("this project expects exactly one frozen anchor")
        anchors = anchors[:1]

    allowed_body: dict[pathlib.Path, tuple[int, int]] = {}
    # All checks consume the very same snapshot of masked sources.
    files = project_files()
    codes = {path: mask(path.read_text(encoding="utf-8")) for path in files}
    # Reverse import edges once; two closures replace a traversal from each file.
    users: dict[str, set[str]] = {}
    for path, code in codes.items():
        for dep in IMPORT.findall(code):
            users.setdefault(dep, set()).add(module_name(path))

    def importers(module: str) -> set[str]:
        reach, todo = set(), [module]
        while todo:
            current = todo.pop()
            if current not in reach:
                reach.add(current)
                todo.extend(users.get(current, ()))
        return reach

    for anchor in anchors:
        path = ROOT / anchor["path"]
        text = path.read_text(encoding="utf-8")
        if not text.lstrip().startswith("module"):
            fail(f"{anchor['path']}: not a Lean module")
        positions = []
        for marker in MARKERS:
            found = [m.start() for m in re.finditer(re.escape(marker), text)]
            if len(found) != 1:
                fail(f"{anchor['path']}: marker {marker} must occur exactly once")
                return report()
            positions.append(found[0])
        if positions != sorted(positions):
            fail(f"{anchor['path']}: the frozen-region markers are out of order")
            return report()
        body_start = text.index("\n", positions[1]) + 1
        body_end = text.rfind("\n", 0, positions[2]) + 1
        prefix, body, suffix = text[:body_start], text[body_start:body_end], text[body_end:]
        for label, part, recorded in (("prefix", prefix, anchor["prefix_sha256"]),
                                      ("suffix", suffix, anchor["suffix_sha256"])):
            if hashlib.sha256(part.encode("utf-8")).hexdigest() != recorded:
                fail(f"{anchor['path']}: the frozen {label} has changed")
        if anchor["state"] == "DRAFT_SORRY":
            if not re.fullmatch(r"\s*by\s+sorry\s*", body):
                fail(f"{anchor['path']}: a DRAFT_SORRY body must be exactly `by sorry`")
            else:
                match = re.search(r"sorry", body)
                allowed_body[path.resolve()] = (body_start + match.start(), body_start + match.end())
        names = declarations(text)
        if names != [anchor["export"]]:
            fail(f"{anchor['path']}: the file must declare exactly {anchor['export']}, found {names}")

        # quarantine
        anchor_module = module_name(path)
        provider_module = anchor["implementation"]["module"]
        provider_path = ROOT / (provider_module.replace(".", "/") + ".lean")
        if not provider_path.is_file():
            fail(f"{provider_module}: the registered provider does not exist")
        token = re.compile(r"(?<![A-Za-z0-9_.])" + re.escape(anchor["export"]) + r"(?![A-Za-z0-9_.])")
        anchor_users = importers(anchor_module)
        provider_users = importers(provider_module)
        for candidate, code in codes.items():
            if candidate.resolve() == path.resolve():
                continue
            mod = module_name(candidate)
            rel = candidate.relative_to(ROOT)
            if mod in anchor_users:
                fail(f"{rel}: reaches the frozen anchor, which is quarantined")
            if mod in provider_users and candidate.resolve() != provider_path.resolve():
                fail(f"{rel}: reaches the quarantined provider")
            if token.search(code):
                fail(f"{rel}: names the frozen export, which is quarantined")

    for candidate, code in codes.items():
        allowed = allowed_body.get(candidate.resolve())
        for match in PLACEHOLDER.finditer(code):
            if allowed is not None and (match.start(), match.end()) == allowed:
                continue
            fail(f"{candidate.relative_to(ROOT)}: unregistered `{match.group(1)}`")
        for match in DECL.finditer(code):
            if match.group(1) in {"axiom", "constant"}:
                fail(f"{candidate.relative_to(ROOT)}: project-owned `{match.group(1)}` is forbidden")
    return report()


def report() -> int:
    for failure in failures:
        print(f"frozen-statement: {failure}", file=sys.stderr)
    if failures:
        return 1
    print("FROZEN-STATEMENT GUARD OK")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
