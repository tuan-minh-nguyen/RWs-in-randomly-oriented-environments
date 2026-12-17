# The frozen statement of Theorem 1.1

The statement of Theorem 1.1 was approved by the author on 2026-12-18 and is
frozen. It lives in `Frozen/InvariancePrinciple.lean` as the single public
declaration of that file, with the manifest-bound proof body `by sorry`, and is
registered in `frozen-manifest.json` with state `DRAFT_SORRY`.

`DRAFT_SORRY` means the **statement** is final and the **proof** does not exist.
It is not proof progress. The theorem is `FROZEN_UNPROVED`: nothing in the
library may import it or use it, and no later work may change it. A defect in a
frozen statement is repaired by an author-approved versioned successor, never in
place.

## What is enforced, and by what

| guard | what it checks |
| --- | --- |
| `scripts/check_frozen_statement.py` | the anchor is a module with exactly one public declaration, named `OrientedLines.invariance_principle`; its bytes before and after the proof body match the recorded hashes; the body is exactly `by sorry`; the anchor and its provider are imported by nothing else, and the export is named nowhere else; there is no other `sorry`, `admit`, `axiom` or `constant` anywhere in the project |
| `scripts/test_frozen_statement_guard.sh` | that the guard above actually fails on each thing it claims to catch: a reordered binder, a different proof body, a second declaration in the anchor file, another file importing or naming the anchor or its provider, a stray `sorry` or `admit`, a project-owned `axiom` |
| `scripts/check_definition_drift.py` | every project file the statement's own imports reach, transitively, still has the hash recorded below |
| `lake build` | builds the library alone — the default target excludes `Frozen`, so the library stays free of `sorry` |
| `lake build Frozen` | elaborates the anchor; the one expected diagnostic is `declaration uses 'sorry'` |

The provider `Frozen/Providers/InvariancePrinciple.lean` is where the proof will
be assembled, under a name of its own. While the anchor is `DRAFT_SORRY` the
provider is quarantined too: only the anchor may import it. When the proof
exists, the anchor's body becomes the single line

```lean
  by exact Frozen.Providers.InvariancePrinciple.invariance_principle_proof
```

and the state becomes `SEALED`.

## Scope of the freeze

The *statement* is frozen by its bytes. Its *meaning* also rests on the
definitions it names — `scaledPath`, `spatialScale`, `environmentLaw`,
`quenchedLaw`, `annealedLaw`, `LineModel`, `StandardBrownianModel` and what they
are built from. Those are not individually frozen as sealed definition anchors;
they live in ordinary multi-declaration library files. Changing one of them
would change what the frozen theorem says while leaving its own hash untouched,
so the files that carry them are recorded here and checked by
`scripts/check_definition_drift.py`.

Making each of those definitions a sealed one-declaration anchor is the
remaining gap in the constitutional surface. It is a file-splitting refactor,
not new mathematics.

## Recorded files

Everything the statement's imports reach inside this project, with the hash each
had when the statement was frozen:

| file | sha256 |
| --- | --- |
| `OrientedLines/Model/Environment.lean` | `2927ccf1ddd19f2bf48fc570f18ddee60af97ccf2e8d4f799561d5add3bcc4ce` |
| `OrientedLines/Path/JumpClock.lean` | `cccf46d0d01be28616fdd135be76605ffe13fd68921998ae2daa57513fd09609` |
| `OrientedLines/Path/Skorokhod.lean` | `a7348adb750c4ce591607b6be464fa7daea2ea813e62ee26bc56b468464b50a4` |
| `OrientedLines/Model/Brownian.lean` | `de44457c7448e266789bf02ffe4598b585e2f63a8eb7a6ebc0682117e287c994` |
| `OrientedLines/Model/LineModel.lean` | `7459f7d3e86bdf72bd93c474207cfcebba6bcdd9138a7552c82f83f0abd4c27f` |
| `OrientedLines/Model/JumpChain.lean` | `3607b6fc13eb5fa342749c8dc7b67d79e15abfe96509299c39e9646b5f015cde` |
| `OrientedLines/Model/JumpChainKernel.lean` | `a18b49714f7add666f982f2847b58942d28a9f1b752a6982419e7434bb78b42a` |
| `OrientedLines/Model/Walk.lean` | `2b981ff894a75ab7c84851ec0c98749efd963d60d8c4bbb66f717e16b0854b1a` |
| `OrientedLines/Model/ScaledPath.lean` | `e1f9a50d456d82028834bd9b551188489eeb04cfc34a0e4ebd3135491224e3ad` |

## Running the guards

```
bash scripts/check_all.sh
```

runs all of them, with the build and the axiom scan.
