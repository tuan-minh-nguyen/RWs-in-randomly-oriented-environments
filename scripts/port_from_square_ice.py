#!/usr/bin/env python3
"""Mechanical port of a non-modular Lean file from the square-ice project to a Lean module.

The script keeps the leading comment block (licence header), inserts `module`, turns every
`import` into a `public import` (renaming project modules by the given map), keeps the module
docstring after the imports, opens `@[expose] public section`, and renames namespaces.
Every ported file must then be compiled and repaired by hand where needed.

usage: port_from_square_ice.py SRC DST --ns OLD=NEW [--ns ...] --mod OLD=NEW [--mod ...]
"""
import argparse
import re
import sys


def split_leading_comments(text):
    """Return (leading ordinary comments, rest). `/-!` and `/--` are commands, not comments."""
    i = 0
    n = len(text)
    while True:
        m = re.match(r"\s*", text[i:])
        j = i + m.end()
        if text.startswith("--", j):
            k = text.find("\n", j)
            i = n if k < 0 else k + 1
            continue
        if text.startswith("/-", j) and not text.startswith("/-!", j) and not text.startswith("/--", j):
            depth, k = 0, j
            while k < n:
                if text.startswith("/-", k):
                    depth += 1
                    k += 2
                elif text.startswith("-/", k):
                    depth -= 1
                    k += 2
                    if depth == 0:
                        break
                else:
                    k += 1
            i = k
            continue
        return text[:i], text[i:]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("src")
    ap.add_argument("dst")
    ap.add_argument("--ns", action="append", default=[], help="namespace rename OLD=NEW")
    ap.add_argument("--mod", action="append", default=[], help="module rename OLD=NEW")
    args = ap.parse_args()
    ns = dict(a.split("=", 1) for a in args.ns)
    mod = dict(a.split("=", 1) for a in args.mod)

    text = open(args.src, encoding="utf-8").read()
    header, rest = split_leading_comments(text)
    lines = rest.splitlines()
    imports, k = [], 0
    while k < len(lines):
        s = lines[k].strip()
        if s.startswith("import "):
            name = s[len("import "):].strip()
            if name.startswith("SquareIce") or name.startswith("Carleson") or name.startswith("PicksTheorem"):
                if name not in mod:
                    sys.exit(f"unmapped project import: {name}")
                name = mod[name]
            imports.append(f"public import {name}")
            k += 1
        elif s == "":
            k += 1
        else:
            break
    body = "\n".join(lines[k:]).lstrip("\n")
    doc = ""
    m = re.match(r"/-!.*?-/\n*", body, re.S)
    if m:
        doc, body = m.group(0).rstrip("\n") + "\n\n", body[m.end():]
    # longest namespaces first, on whole dotted names
    for old in sorted(ns, key=len, reverse=True):
        body = re.sub(r"(?<![\w.])" + re.escape(old) + r"(?![\w])", ns[old], body)
        doc = re.sub(r"(?<![\w.])" + re.escape(old) + r"(?![\w])", ns[old], doc)
    out = header.rstrip("\n") + ("\n" if header.strip() else "")
    out += "module\n\n" + "\n".join(imports) + "\n\n" + doc + "@[expose] public section\n\n" + body.rstrip("\n") + "\n"
    open(args.dst, "w", encoding="utf-8").write(out)
    print(f"{args.dst}: {len(out.splitlines())} lines, {len(imports)} imports")


if __name__ == "__main__":
    main()
