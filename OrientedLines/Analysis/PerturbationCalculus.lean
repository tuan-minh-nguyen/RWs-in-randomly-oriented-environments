module

public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# The perturbation calculus of Proposition 3.1

Step 1 of Proposition 3.1 changes one coordinate of the array and differentiates the cell
energy. The changed minimum is `(perturb)`, and the bounds on its derivatives rest on three
facts that are algebra rather than analysis:

* `D = s(L + Lᵗ) + s²LᵗL` is a quadratic polynomial in `s`, so `D''' = 0`, with
  `D'' = 2LᵗL` and therefore `⟨Y, D''Y⟩ = 2‖LY‖²`;
* `‖D(s)Y‖` is controlled by `‖LY‖` and `‖LᵗY‖`, which is the manuscript's bound on
  `D^{(j)}(s)Y`; and
* differentiating `Q_sQ_s⁻¹ = I` expresses the derivative of the inverse through the inverse
  itself — the exact form of that relation is the resolvent identity
  `a⁻¹ - b⁻¹ = -a⁻¹(a - b)b⁻¹`.

## Main results

* `OrientedLines.Analysis.pertOp`: the operator `D` of `(perturb)`.
* `OrientedLines.Analysis.inner_adjoint_comp_self`: `⟨Y, LᵗLY⟩ = ‖LY‖²`.
* `OrientedLines.Analysis.norm_pertOp_apply_le`: the bound on `D(s)Y`.
* `OrientedLines.Analysis.inv_sub_inv_eq`: the resolvent identity.
-/

@[expose] public section

namespace OrientedLines.Analysis

open RealInnerProductSpace ContinuousLinearMap

section Operator

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- the operator `D = s(L + Lᵗ) + s²LᵗL` of `(perturb)`. -/
noncomputable def pertOp (L : H →L[ℝ] H) (s : ℝ) : H →L[ℝ] H :=
  s • (L + adjoint L) + s ^ 2 • ((adjoint L).comp L)

@[simp] theorem pertOp_zero (L : H →L[ℝ] H) : pertOp L 0 = 0 := by
  simp [pertOp]

/-- **`⟨Y, D''Y⟩ = 2‖LY‖²`**: the second derivative of `D` is `2LᵗL`, whose form at `Y` is
twice the squared norm of `LY`. -/
theorem inner_adjoint_comp_self (L : H →L[ℝ] H) (Y : H) :
    ⟪Y, ((adjoint L).comp L) Y⟫ = ‖L Y‖ ^ 2 := by
  rw [ContinuousLinearMap.comp_apply, adjoint_inner_right, real_inner_self_eq_norm_sq]

/-- **the bound on `D(s)Y`**: it is controlled by `‖LY‖` and `‖LᵗY‖` together with the operator
norm of `L`, which is the shape the manuscript records. -/
theorem norm_pertOp_apply_le (L : H →L[ℝ] H) (s : ℝ) (Y : H) :
    ‖pertOp L s Y‖ ≤ |s| * (‖L Y‖ + ‖adjoint L Y‖) + s ^ 2 * (‖adjoint L‖ * ‖L Y‖) := by
  have h1 : ‖(s • (L + adjoint L)) Y‖ ≤ |s| * (‖L Y‖ + ‖adjoint L Y‖) := by
    rw [smul_apply, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left
      (by simpa using norm_add_le (L Y) (adjoint L Y)) (abs_nonneg s)
  have h2 : ‖(s ^ 2 • ((adjoint L).comp L)) Y‖ ≤ s ^ 2 * (‖adjoint L‖ * ‖L Y‖) := by
    rw [smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg s)]
    exact mul_le_mul_of_nonneg_left ((adjoint L).le_opNorm (L Y)) (sq_nonneg s)
  calc ‖pertOp L s Y‖ ≤ ‖(s • (L + adjoint L)) Y‖ + ‖(s ^ 2 • ((adjoint L).comp L)) Y‖ := by
        simpa [pertOp] using norm_add_le ((s • (L + adjoint L)) Y)
          ((s ^ 2 • ((adjoint L).comp L)) Y)
    _ ≤ _ := add_le_add h1 h2

end Operator

/-! ### The resolvent identity -/

/-- **the exact form of the differentiated `Q_sQ_s⁻¹ = I`**: the difference of two inverses is
the inverse of one, the difference, and the inverse of the other. -/
theorem inv_sub_inv_eq {R : Type*} [Ring R] (a b : Rˣ) :
    (↑a⁻¹ : R) - ↑b⁻¹ = -(↑a⁻¹ * ((a : R) - (b : R)) * ↑b⁻¹) := by
  have ha : (↑a⁻¹ : R) * (a : R) = 1 := a.inv_mul
  have hb : (b : R) * (↑b⁻¹ : R) = 1 := b.mul_inv
  have hexp : (↑a⁻¹ : R) * ((a : R) - (b : R)) * ↑b⁻¹
      = (↑a⁻¹ : R) * (a : R) * ↑b⁻¹ - ↑a⁻¹ * ((b : R) * ↑b⁻¹) := by
    rw [mul_sub, sub_mul, mul_assoc, mul_assoc]
  rw [hexp, ha, hb, one_mul, mul_one, neg_sub]

end OrientedLines.Analysis
