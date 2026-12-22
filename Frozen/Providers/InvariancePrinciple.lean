module

public import OrientedLines

/-!
# Provider for the frozen anchor `OrientedLines.invariance_principle`

This module is the registered provider for the earlier frozen statement
(see `frozen-manifest.json`). It is quarantined with that statement and is not
used by the active library. The current manuscript theorem is proved separately
in `OrientedLines/Model/CurrentTheorem.lean` from the cited continuous-time
martingale functional central limit theorem.
-/

@[expose] public section

namespace Frozen.Providers.InvariancePrinciple

end Frozen.Providers.InvariancePrinciple
