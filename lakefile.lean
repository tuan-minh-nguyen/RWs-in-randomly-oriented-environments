import Lake

open Lake DSL

package rws_in_randomly_oriented_environments where
  leanOptions := #[⟨`autoImplicit, false⟩]

require "leanprover-community" / "mathlib" @ git
  "0df444a360eaa60ab8c11dca51a86af692955474"

@[default_target]
lean_lib OrientedLines where
  globs := #[`OrientedLines.*]

-- The author-approved frozen statement of Theorem 1.1 and its registered provider.
-- `Frozen.InvariancePrinciple` carries the manifest-bound body `by sorry` while the
-- anchor is DRAFT_SORRY, so it is deliberately NOT a default target: `lake build`
-- builds only the sorry-free library.  Elaborate the anchor with `lake build Frozen`.
lean_lib Frozen where
  globs := #[`Frozen.+]
