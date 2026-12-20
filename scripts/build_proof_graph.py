#!/usr/bin/env python3
"""Extract the manuscript's proof dependency graph, anchored at Theorem 1.1.

Nodes are the labelled results of `paper/main.tex` (the theorem, the lemmas and
the propositions) and its labelled displays.  An edge `A -> B` records that the
proof of `A` cites `B`, or the paragraph establishing display `A` cites `B`.
External inputs are the works cited inside a proof.

The graph is read off the source, not written by hand, so it can be rebuilt and
compared after any change to the manuscript.  It is the map the formalisation
is planned against: what the frozen statement of Theorem 1.1 actually rests on,
and in what order it can be proved.

    python3 scripts/build_proof_graph.py            # verify against docs/
    python3 scripts/build_proof_graph.py --write    # rebuild docs/proof-graph.json and docs/PROOF-GRAPH.md
"""
from __future__ import annotations

import argparse
import json
import pathlib
import re
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
TEX = ROOT / "paper" / "main.tex"
JSON_OUT = ROOT / "docs" / "proof-graph.json"
MD_OUT = ROOT / "docs" / "PROOF-GRAPH.md"

RESULT_ENVS = ("theorem", "proposition", "lemma", "corollary")
DISPLAY_ENVS = ("equation", "align", "gather", "multline")
BEGIN = re.compile(r"\\begin\{([a-z*]+)\}")
END = re.compile(r"\\end\{([a-z*]+)\}")
LABEL = re.compile(r"\\label\{([^}]*)\}")
REF = re.compile(r"\\(?:eq)?(?:c)?[Rr]ef\{([^}]*)\}")
CITE = re.compile(r"\\cite[a-z]*(?:\[[^\]]*\])?\{([^}]*)\}")
SECTION = re.compile(r"\\(section|subsection)\{([^}]*)\}")


def parse() -> dict:
    lines = TEX.read_text(encoding="utf-8").split("\n")
    nodes: dict[str, dict] = {}
    order: list[str] = []
    section = subsection = ""
    env_stack: list[tuple[str, int]] = []
    open_result: str | None = None      # the result environment currently open
    in_proof = False
    prose_refs: list[tuple[int, str]] = []
    current_result: str | None = None   # the result a following proof belongs to
    proof_of: str | None = None
    proof_start = 0
    proofs: dict[str, list[dict]] = {}

    for number, line in enumerate(lines, start=1):
        match = SECTION.search(line)
        if match:
            if match.group(1) == "section":
                section, subsection = match.group(2), ""
            else:
                subsection = match.group(2)
        if not in_proof and open_result is None:
            for group in REF.findall(line):
                for ref in (x.strip() for x in group.split(",")):
                    prose_refs.append((number, ref))
        for env in BEGIN.findall(line):
            env_stack.append((env, number))
            base = env.rstrip("*")
            if base in RESULT_ENVS:
                label = None
                # the label is on the same line in this manuscript
                found = LABEL.findall(line)
                if found:
                    label = found[0]
                key = label or f"{base}@{number}"
                nodes[key] = {"id": key, "kind": base, "label": label, "section": section,
                              "subsection": subsection, "line_start": number, "line_end": None,
                              "refs": [], "cites": [], "proof": None}
                order.append(key)
                current_result = key
                open_result = key
            elif base == "proof":
                # `\begin{proof}[Proof of X \ref{label}]` names its own result;
                # a bare `\begin{proof}` belongs to the result just stated.
                named = re.findall(r"\\ref\{([^}]*)\}", line)
                proof_of = named[-1].strip() if named else current_result
                proof_start = number
                in_proof = True
        # Displays can span several lines, and the manuscript often puts
        # \label on a line after \begin{align}. Record every such label.
        if any(env.rstrip("*") in DISPLAY_ENVS for env, _ in env_stack):
            for label in LABEL.findall(line):
                if label not in nodes:
                    nodes[label] = {"id": label, "kind": "display", "label": label,
                                    "section": section, "subsection": subsection,
                                    "line_start": number, "line_end": number,
                                    "refs": [], "cites": [], "proof": None,
                                    "inside": open_result or proof_of}
                    order.append(label)
        for env in END.findall(line):
            base = env.rstrip("*")
            while env_stack and env_stack[-1][0].rstrip("*") != base:
                env_stack.pop()
            if env_stack:
                env_stack.pop()
            if base in RESULT_ENVS and current_result and nodes[current_result]["line_end"] is None:
                nodes[current_result]["line_end"] = number
                open_result = None
            elif base == "proof" and proof_of is not None:
                proofs.setdefault(proof_of, []).append(
                    {"line_start": proof_start, "line_end": number})
                proof_of = None
                in_proof = False

    # a reference inside a proof is an edge from the result that proof belongs to
    for key, spans in proofs.items():
        if key not in nodes:
            continue
        body = "\n".join(part for span in spans
                          for part in lines[span["line_start"] - 1:span["line_end"]])
        nodes[key]["proof"] = spans
        nodes[key]["refs"] = sorted(set(r for group in REF.findall(body)
                                        for r in (x.strip() for x in group.split(","))) - {key})
        nodes[key]["cites"] = sorted(set(c.strip() for group in CITE.findall(body)
                                         for c in group.split(",")))
    # Some results are used through equations derived in running text rather
    # than through direct citations in proof environments. Record references
    # in the contiguous paragraph containing each such display.
    for key, node in nodes.items():
        if node["kind"] != "display" or node["inside"]:
            continue
        start = end = node["line_start"] - 1
        while start > 0 and lines[start - 1].strip():
            start -= 1
        while end + 1 < len(lines) and lines[end + 1].strip():
            end += 1
        body = "\n".join(lines[start:end + 1])
        node["refs"] = sorted(set(r.strip() for group in REF.findall(body)
                                  for r in group.split(",")) - {key})
    return {"nodes": nodes, "order": order, "prose_refs": prose_refs}


def closure(nodes: dict[str, dict], root: str) -> set[str]:
    """What `root` rests on.

    A labelled display inside a result environment belongs to that result, so
    reaching the display reaches the result that states it.
    """
    seen: set[str] = set()
    todo = [root]
    while todo:
        key = todo.pop()
        if key in seen or key not in nodes:
            continue
        seen.add(key)
        todo.extend(nodes[key]["refs"])
        enclosing = nodes[key].get("inside")
        if enclosing:
            todo.append(enclosing)
    return seen


def result_edges(nodes: dict[str, dict]) -> dict[str, set[str]]:
    """Edges between numbered results: a display stands for the result that states it."""
    edges: dict[str, set[str]] = {}
    for key, node in nodes.items():
        if node["kind"] not in RESULT_ENVS:
            continue
        out: set[str] = set()
        seen: set[str] = set()
        todo = list(node["refs"])
        while todo:
            ref = todo.pop()
            if ref in seen:
                continue
            seen.add(ref)
            target = nodes.get(ref)
            if target is None:
                continue
            if target["kind"] in RESULT_ENVS:
                out.add(ref)
            elif target.get("inside"):
                out.add(target["inside"])
            else:
                todo.extend(target["refs"])
        edges[key] = out - {key}
    return edges


def cycles(edges: dict[str, set[str]]) -> list[list[str]]:
    """Every elementary cycle among the numbered results, found by DFS."""
    found: list[list[str]] = []
    seen: set[tuple[str, ...]] = set()

    def walk(start: str, node: str, path: list[str]) -> None:
        for nxt in sorted(edges.get(node, ())):
            if nxt == start and len(path) > 1:
                rotation = tuple(sorted(path))
                if rotation not in seen:
                    seen.add(rotation)
                    found.append(path.copy())
            elif nxt not in path and nxt > start:
                walk(start, nxt, path + [nxt])

    for key in sorted(edges):
        walk(key, key, [key])
    return found


def analyse(graph: dict) -> dict:
    nodes = graph["nodes"]
    root = "main"
    all_labels = set(nodes)
    body = TEX.read_text(encoding="utf-8")
    referenced = set(r.strip() for group in REF.findall(body) for r in group.split(","))
    defined = set(LABEL.findall(body))
    reach = closure(nodes, root)
    results = [k for k, n in nodes.items() if n["kind"] in RESULT_ENVS]
    return {
        "root": root,
        "counts": {
            "results": len(results),
            "displays": sum(1 for n in nodes.values() if n["kind"] == "display"),
            "labels_in_source": len(defined),
            "edges": sum(len(n["refs"]) for n in nodes.values()),
            "external_inputs": len(set(c for n in nodes.values() for c in n["cites"])),
        },
        "unresolved_refs": sorted(referenced - defined),
        "labels_never_referenced": sorted(defined - referenced),
        "results_outside_root_closure": sorted(k for k in results if k not in reach),
        "root_closure_size": len(reach),
        "root_closure_results": sorted(k for k in reach if nodes[k]["kind"] in RESULT_ENVS),
        "result_cycles": cycles(result_edges(nodes)),
        "result_edges": {k: sorted(v) for k, v in result_edges(nodes).items()},
        "leaves": sorted(k for k, v in result_edges(nodes).items() if not v),
        "prose_refs": len(graph["prose_refs"]),
        "prose_refs_to_results": sorted(set(
            ref for _line, ref in graph["prose_refs"]
            if ref in nodes and nodes[ref]["kind"] in RESULT_ENVS)),
    }


def markdown(graph: dict, report: dict) -> str:
    nodes, order = graph["nodes"], graph["order"]
    out = ["# The proof graph of the manuscript", "",
           "Read off `paper/main.tex` by `scripts/build_proof_graph.py`, not written by hand.",
           "Nodes are the manuscript's labelled results and displays; an edge `A -> B` means the",
           "proof of `A` cites `B`, or the paragraph establishing display `A` cites `B`. The root is Theorem 1.1, the frozen statement.", "",
           "## What it says", "",
           f"* {report['counts']['results']} numbered results, "
           f"{report['counts']['displays']} labelled displays, "
           f"{report['counts']['edges']} edges, "
           f"{report['counts']['external_inputs']} distinct works cited inside proofs.",
           f"* Textual dependency closure of Theorem 1.1: {report['root_closure_size']} nodes, "
           f"of which {len(report['root_closure_results'])} are numbered results.",
           f"* Unresolved references: {len(report['unresolved_refs'])}.",
           f"* Edges are textual references from proofs and the paragraphs containing displays outside proofs. They are not a proof certification. "
           f"{report['prose_refs']} further references are made in running text, outside any "
           f"proof and outside any statement; only those linked to a display paragraph enter the graph.",
           ("* The numbered results form a directed acyclic graph." if not report["result_cycles"]
            else "* Textual cycles among numbered results (these require manual inspection): "
                 + "; ".join(" -> ".join(cycle + [cycle[0]]) for cycle in report["result_cycles"])
                 + "."),
           f"* Numbered results outside the closure of Theorem 1.1: "
           f"{len(report['results_outside_root_closure'])}"
           + (f" ({', '.join(report['results_outside_root_closure'])})"
              if report['results_outside_root_closure'] else ""),
           "", "## The numbered results", "",
           "| id | kind | section | lines | proof | cites results/displays | external |",
           "| --- | --- | --- | --- | --- | --- | --- |"]
    for key in order:
        node = nodes[key]
        if node["kind"] not in RESULT_ENVS:
            continue
        proof = (", ".join(f"{span['line_start']}-{span['line_end']}" for span in node["proof"])
                 if node["proof"] else "—")
        where = node["subsection"] or node["section"]
        out.append(f"| `{key}` | {node['kind']} | {where} | "
                   f"{node['line_start']}-{node['line_end']} | {proof} | "
                   f"{len(node['refs'])} | {len(node['cites'])} |")
    out += ["", "## What Theorem 1.1 rests on", "",
            "The numbered results in its transitive closure, in the order they appear:", ""]
    for key in order:
        if key in report["root_closure_results"]:
            node = nodes[key]
            out.append(f"* `{key}` ({node['kind']}, {node['subsection'] or node['section']}, "
                       f"lines {node['line_start']}-{node['line_end']})")
    edges = report["result_edges"]
    out += ["", "## Where a formalisation can start", "",
            "The numbered results that no other numbered result is needed for. Each still rests",
            "on labelled displays and on works cited in its proof. This is a textual guide, not a proof audit.", ""]
    for key in report["leaves"]:
        node = nodes[key]
        out.append(f"* `{key}` ({node['kind']}, {node['subsection'] or node['section']}, "
                   f"lines {node['line_start']}-{node['line_end']})")
    # group the results that sit in a common cycle: the manuscript proves those together
    group_of: dict[str, frozenset[str]] = {}
    for cycle in report["result_cycles"]:
        merged = set(cycle)
        for key in cycle:
            merged |= set(group_of.get(key, ()))
        for key in merged:
            group_of[key] = frozenset(merged)
    units: list[frozenset[str]] = []
    for key in edges:
        unit = group_of.get(key, frozenset({key}))
        if unit not in units:
            units.append(unit)

    out += ["", "Then, in textual dependency order. Groups of more than one result contain textual cycles.", "",
            "| result | needs |", "| --- | --- |"]
    done: set[str] = set(report["leaves"])
    todo = [unit for unit in units if not (unit <= done)]
    while todo:
        ready = [unit for unit in todo
                 if set().union(*(edges[key] for key in unit)) <= done | set(unit)]
        if not ready:
            ready = todo[:1]
        for unit in ready:
            needs = sorted(set().union(*(set(edges[key]) for key in unit)) - set(unit))
            name = ", ".join("`" + key + "`" for key in sorted(unit))
            if len(unit) > 1:
                name += " (joint induction)"
            out.append(f"| {name} | {', '.join('`' + r + '`' for r in needs) or '—'} |")
            done |= set(unit)
            todo.remove(unit)
    out += ["", "## Notes for the author", "",
            "Nothing here is an error; they are observations the extraction makes cheaply.", "",
            f"* Labels defined but never referenced ({len(report['labels_never_referenced'])}): "
            + ", ".join("`" + label + "`" for label in report["labels_never_referenced"]) + ".",
            "  A result among them is still used if one of its displays is cited.",
            f"* Results cited in running text rather than inside a proof: "
            + ", ".join("`" + label + "`" for label in report["prose_refs_to_results"]) + ".",
            "", "## Edges", "",
            "| from | to |", "| --- | --- |"]
    for key in order:
        node = nodes[key]
        if node["kind"] not in RESULT_ENVS or not node["refs"]:
            continue
        out.append(f"| `{key}` | {', '.join('`' + r + '`' for r in node['refs'])} |")
    return "\n".join(out) + "\n"


def main() -> int:
    parser = argparse.ArgumentParser(allow_abbrev=False, description=__doc__)
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    graph = parse()
    report = analyse(graph)
    payload = json.dumps({"graph": {k: v for k, v in graph["nodes"].items()},
                          "order": graph["order"], "report": report}, indent=2) + "\n"
    text = markdown(graph, report)
    if args.write:
        JSON_OUT.write_text(payload, encoding="utf-8")
        MD_OUT.write_text(text, encoding="utf-8")
        print(f"wrote {JSON_OUT.relative_to(ROOT)} and {MD_OUT.relative_to(ROOT)}")
    failures = []
    if report["unresolved_refs"]:
        failures.append(f"unresolved references: {report['unresolved_refs']}")
    if not args.write:
        if not JSON_OUT.is_file() or JSON_OUT.read_text(encoding="utf-8") != payload:
            failures.append("docs/proof-graph.json is out of date (rerun with --write)")
        if not MD_OUT.is_file() or MD_OUT.read_text(encoding="utf-8") != text:
            failures.append("docs/PROOF-GRAPH.md is out of date (rerun with --write)")
    for failure in failures:
        print(f"proof-graph: {failure}", file=sys.stderr)
    if failures:
        return 1
    print(f"PROOF-GRAPH OK ({report['counts']['results']} results, "
          f"{report['counts']['edges']} edges, closure {report['root_closure_size']})")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
