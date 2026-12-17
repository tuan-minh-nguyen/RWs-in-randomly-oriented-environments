#!/usr/bin/env bash
# Mutation suite for scripts/check_frozen_statement.py.
#
# A guard is only worth its name if it fails on the things it claims to catch.
# This copies the project to a scratch directory, breaks one thing at a time,
# and checks that the guard rejects each one.  The project itself is never
# touched.  Run it after any change to the guard.
set -u
root="$(cd "$(dirname "$0")/.." && pwd)"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
pass=0
fail=0

reset() {
  rm -rf "${work:?}/tree"
  mkdir -p "$work/tree"
  (cd "$root" && tar -cf - --exclude=.lake --exclude=.git .) | (cd "$work/tree" && tar -xf -)
}

expect() { # expect <0|1> <label>
  (cd "$work/tree" && python3 -I scripts/check_frozen_statement.py >"$work/out" 2>&1)
  local got=$?
  if [ "$got" = "$1" ]; then
    pass=$((pass + 1)); printf 'ok    %s\n' "$2"
  else
    fail=$((fail + 1)); printf 'FAIL  %s (exit %s, wanted %s)\n    %s\n' "$2" "$got" "$1" "$(head -1 "$work/out")"
  fi
}

mutate() { python3 - "$work/tree/$1" "$2" "$3" <<'PY'
import sys, pathlib
path, old, new = pathlib.Path(sys.argv[1]), sys.argv[2], sys.argv[3]
text = path.read_text(encoding="utf-8")
assert old in text, f"mutation anchor not found in {path}"
path.write_text(text.replace(old, new, 1), encoding="utf-8")
PY
}

append() { printf '%s\n' "$2" >> "$work/tree/$1"; }

victim=OrientedLines/Model/Cases.lean
anchor=Frozen/InvariancePrinciple.lean

reset; expect 0 "control: an untouched project passes"
reset; mutate "$anchor" '(M : StandardBrownianModel) (m : LineModel)' '(m : LineModel) (M : StandardBrownianModel)'
        expect 1 "the statement's binders may not be reordered"
reset; mutate "$anchor" '  by sorry' '  by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> sorry'
        expect 1 'the proof body may not be anything but by sorry'
reset; mutate "$anchor" '-- FROZEN_ANCHOR_PREFIX_BEGIN' 'theorem sneaked : True := trivial

-- FROZEN_ANCHOR_PREFIX_BEGIN'
        expect 1 "the anchor file may not gain a second declaration"
reset; append "$victim" 'theorem leak := OrientedLines.invariance_principle'
        expect 1 "no other file may name the frozen export"
reset; mutate "$victim" 'public import OrientedLines.Model.LineModel' 'public import OrientedLines.Model.LineModel
public import Frozen.InvariancePrinciple'
        expect 1 "no other file may import the anchor"
reset; mutate "$victim" 'public import OrientedLines.Model.LineModel' 'public import OrientedLines.Model.LineModel
public import Frozen.Providers.InvariancePrinciple'
        expect 1 "no other file may import the provider"
reset; append "$victim" 'theorem stray : True := by sorry'
        expect 1 'no unregistered sorry anywhere'
reset; append "$victim" 'theorem stray : True := by admit'
        expect 1 'no admit anywhere'
reset; append "$victim" 'axiom cheat : False'
        expect 1 'no project-owned axiom'

printf '\n%d passed, %d failed\n' "$pass" "$fail"
[ "$fail" = 0 ]
