module

public import OrientedLines

/-!
# Provider for the frozen anchor `OrientedLines.invariance_principle`

This module is the registered implementation of the frozen anchor
`Frozen.InvariancePrinciple` (see `frozen-manifest.json`). It is where the proof of
Theorem 1.1 is assembled, under a name of its own; the anchor's own proof body stays
`by sorry` until the proof exists, and is then replaced by a one-line

`by exact Frozen.Providers.InvariancePrinciple.invariance_principle_proof`

and nothing else.

While the anchor is `DRAFT_SORRY` this module is quarantined: nothing may import it except
itself and the anchor, so no unfinished statement can leak into the library. `OrientedLines`
is below it in the import graph and knows nothing about it.

The proof is not written yet. `docs/PLAN.md` sets out the layers it needs.
-/

@[expose] public section

namespace Frozen.Providers.InvariancePrinciple

end Frozen.Providers.InvariancePrinciple
