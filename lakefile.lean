import Lake

open Lake DSL

package rws_in_randomly_oriented_environments where
  leanOptions := #[⟨`autoImplicit, false⟩]

require "leanprover-community" / "mathlib" @ git
  "0df444a360eaa60ab8c11dca51a86af692955474"

@[default_target]
lean_lib OrientedLines where
  globs := #[`OrientedLines.*]
