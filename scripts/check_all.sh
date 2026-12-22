#!/usr/bin/env bash
# Every guard this project runs, in one place.  Exits non-zero on the first failure.
#
#     bash scripts/check_all.sh
#
# What it does not do: a clean rebuild in a fresh clone.  Credit for the build
# rests on that, not on an incremental one; see README.md.
set -euo pipefail
cd "$(dirname "$0")/.."

echo "== build the active library =="
lake build

echo
echo "== elaborate the frozen statement (one expected sorry warning) =="
lake build Frozen

echo
echo "== no placeholder in the library =="
if grep -rnE '\bsorry\b|\badmit\b|^\s*axiom\b|native_decide|\bunsafe\b' \
     OrientedLines OrientedLines.lean; then
  echo "placeholder found in the library" >&2
  exit 1
fi
echo "none"

echo
echo "== finite heartbeat budgets =="
# Finite local budgets affect elaboration time, not the proof's axiom closure.
# Reject any nonpositive, unlimited, or unrecognized setting. The optional
# strict mode also retains the original prohibition on every override.
heartbeat_settings=$(grep -rnE '\bmaxHeartbeats\b' OrientedLines OrientedLines.lean || true)
if [ -n "$heartbeat_settings" ]; then
  if [ "${STRICT_HEARTBEATS:-0}" = 1 ]; then
    printf '%s\n' "$heartbeat_settings" >&2
    echo "strict heartbeat policy: override found" >&2
    exit 1
  fi
  if printf '%s\n' "$heartbeat_settings" | grep -vE ':[0-9]+:[[:space:]]*set_option[[:space:]]+maxHeartbeats[[:space:]]+[1-9][0-9]*([[:space:]]+in)?[[:space:]]*$'; then
    echo "non-finite or unrecognized heartbeat setting" >&2
    exit 1
  fi
  printf '%s finite heartbeat settings\n' "$(printf '%s\n' "$heartbeat_settings" | wc -l)"
fi

echo
echo "== the frozen statement =="
python3 -I scripts/check_frozen_statement.py
bash scripts/test_frozen_statement_guard.sh | tail -1

echo
echo "== the definitions the statement rests on =="
python3 -I scripts/check_definition_drift.py

echo
echo "== the manuscript's proof graph =="
python3 -I scripts/build_proof_graph.py

echo
echo "== the library root reaches every module =="
python3 -I scripts/check_library_root.py

echo
echo "== axioms =="
axiom_scan=$(mktemp --suffix=.lean)
trap 'rm -f "$axiom_scan"' EXIT
cat > "$axiom_scan" <<'LEAN'
import OrientedLines
import Lean
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mut bad : Array (Name × Name) := #[]
  let mut n := 0
  let mut thms := 0
  for (c, info) in env.constants.toList do
    if (c.toString.splitOn "OrientedLines").length > 1 then
      n := n + 1
      if info matches .thmInfo _ then thms := thms + 1
      let axs ← liftCoreM (collectAxioms c)
      for a in axs do
        if a != ``propext && a != ``Classical.choice && a != ``Quot.sound then
          bad := bad.push (c, a)
  logInfo m!"constants {n}, theorems {thms}, non-standard axiom users {bad.size}"
  if bad.size != 0 then throwError m!"non-standard axioms: {bad}"
LEAN
lake env lean "$axiom_scan"
rm -f "$axiom_scan"
trap - EXIT

echo
echo "== the mathematics of the README survives GitHub's Markdown pass =="
python3 scripts/check_readme_math.py .

echo
echo "== every repository path the documents link to exists =="
python3 scripts/check_doc_links.py

echo
echo "ALL CHECKS PASSED"
