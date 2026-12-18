module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The resolvent splitting of `(maxadd)`

Section 6.1 bounds the maximal additive functional of a centred `f` by

`E sup_{t≤T} |∫₀^t f(η_s) ds|² ≤ CT⟨f, (T⁻¹ + H)⁻¹f⟩`,

and its proof *sets `h = (T⁻¹ + H)⁻¹f` and writes `f = T⁻¹h + ∇*∇h/2`*, applies `(curmax)` to
`V = ∇h/2`, and adds. The algebra of that splitting is proved here: the pairing of `f` with `h`
is exactly the sum of the two contributions, each of which is therefore bounded by it.

With `H = ∇*∇/2` the second contribution is `½‖∇h‖²`, so the two terms the proof estimates
separately, `T⁻¹‖h‖²` and `‖∇h‖²/2`, are both at most `⟨f, h⟩`.

## Main results

* `OrientedLines.Analysis.inner_eq_of_split`: `⟨f, h⟩ = s‖h‖² + ⟨k, h⟩`.
* `OrientedLines.Analysis.mul_norm_sq_le_inner`: the first contribution is at most the pairing.
* `OrientedLines.Analysis.inner_le_inner_of_split`: so is the second.
* `OrientedLines.Analysis.inner_adjoint_comp`: `⟨h, L*Lh⟩ = ‖Lh‖²`, the Dirichlet form.
-/

@[expose] public section

namespace OrientedLines.Analysis

open RealInnerProductSpace ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **the pairing splits**: if `f = s·h + k`, the pairing of `f` with `h` is the sum of the two
contributions. -/
theorem inner_eq_of_split {s : ℝ} {f h k : H} (hf : f = s • h + k) :
    ⟪f, h⟫ = s * ‖h‖ ^ 2 + ⟪k, h⟫ := by
  rw [hf, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq]

/-- **the first contribution is at most the pairing**, as soon as the second is nonnegative. -/
theorem mul_norm_sq_le_inner {s : ℝ} {f h k : H} (hf : f = s • h + k) (hk : 0 ≤ ⟪k, h⟫) :
    s * ‖h‖ ^ 2 ≤ ⟪f, h⟫ := by
  rw [inner_eq_of_split hf]
  linarith

/-- **the second contribution is at most the pairing**, as soon as `s` is nonnegative. -/
theorem inner_le_inner_of_split {s : ℝ} {f h k : H} (hf : f = s • h + k) (hs : 0 ≤ s) :
    ⟪k, h⟫ ≤ ⟪f, h⟫ := by
  rw [inner_eq_of_split hf]
  nlinarith [sq_nonneg ‖h‖]

/-- **the Dirichlet form**: the second contribution is `‖Lh‖²` when `k = L*Lh`, which with
`L = ∇` is the manuscript's `‖∇h‖²/2` after the factor is taken out. -/
theorem inner_adjoint_comp {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    [CompleteSpace H] [CompleteSpace K] (L : H →L[ℝ] K) (h : H) :
    ⟪((adjoint L).comp L) h, h⟫ = ‖L h‖ ^ 2 := by
  rw [ContinuousLinearMap.comp_apply, real_inner_comm, adjoint_inner_right,
    real_inner_self_eq_norm_sq]

end OrientedLines.Analysis
