module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Module.FiniteDimension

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

namespace OrientedLines.Analysis
open RealInnerProductSpace ContinuousLinearMap
set_option linter.unusedSectionVars false
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Pairing the changed fields produces the perturbing operator D. -/
theorem inner_shear_eq (L : H →L[ℝ] H) (s : ℝ) (x y : H) :
    ⟪x+s • L x,y+s • L y⟫ = ⟪x,y⟫ + ⟪x,pertOp L s y⟫ := by
  simp only [pertOp,add_apply,smul_apply,comp_apply,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,adjoint_inner_right]
  ring

/-- The change of one stream coefficient is invertible, with inverse obtained
by reversing the change. -/
theorem shear_inverse_apply (L : H →L[ℝ] H) (hL : ∀ x, L (L x) = 0) (s : ℝ) (x : H) :
    (x+s • L x)-s • L (x+s • L x) = x := by
  rw [map_add,map_smul,hL,smul_zero,add_zero]
  abel

theorem norm_le_shear (L : H →L[ℝ] H) (hL : ∀ x, L (L x) = 0) (s : ℝ) (x : H) :
    ‖x‖ ≤ (1 + |s| * ‖L‖) * ‖x+s • L x‖ := by
  conv_lhs => rw [← shear_inverse_apply L hL s x]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,add_mul,one_mul,mul_assoc]
  gcongr
  exact L.le_opNorm _

variable [FiniteDimensional ℝ H]

/-- The compression of I+D to the variation subspace. -/
noncomputable def pertCompression (V : Submodule ℝ H) (L : H →L[ℝ] H) (s : ℝ) : V →L[ℝ] V :=
  V.orthogonalProjectionOnto.comp ((1+pertOp L s).comp V.subtypeL)

theorem inner_pertCompression (V : Submodule ℝ H) (L : H →L[ℝ] H) (s : ℝ) (x y : V) :
    ⟪pertCompression V L s x,y⟫ =
      ⟪(x:H)+s • L x,(y:H)+s • L y⟫ := by
  rw [real_inner_comm ((y:H)+s • L y) ((x:H)+s • L x),inner_shear_eq]
  change ⟪V.orthogonalProjectionOnto ((1+pertOp L s) (x:H)),y⟫ = _
  rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  change ⟪(x:H)+pertOp L s (x:H),(y:H)⟫ = _
  rw [inner_add_left,← real_inner_comm (x:H) (y:H),← real_inner_comm (pertOp L s (x:H)) (y:H)]

/-- The compressed operator has a lower norm bound, uniformly on the variation
space. -/
theorem norm_le_pertCompression (V : Submodule ℝ H) (L : H →L[ℝ] H)
    (hL : ∀ x, L (L x) = 0) (s : ℝ) (x : V) :
    ‖x‖ ≤ (1 + |s| * ‖L‖)^2 * ‖pertCompression V L s x‖ := by
  have hnorm := norm_le_shear L hL s (x:H)
  have hsq : ‖x‖^2 ≤ (1 + |s| * ‖L‖)^2 * ‖(x:H)+s • L x‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  have hcs := real_inner_le_norm (pertCompression V L s x) x
  rw [inner_pertCompression,real_inner_self_eq_norm_sq] at hcs
  have h := hsq.trans (mul_le_mul_of_nonneg_left hcs (sq_nonneg _))
  by_cases hx : ‖x‖ = 0
  · rw [hx]
    positivity
  · have hp : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hx)
    rw [pow_two,← mul_assoc] at h
    exact le_of_mul_le_mul_right h hp

/-- The compressed operator is invertible for every real perturbation. -/
noncomputable def pertCompressionEquiv (V : Submodule ℝ H) (L : H →L[ℝ] H)
    (hL : ∀ x, L (L x) = 0) (s : ℝ) : V ≃L[ℝ] V := by
  let Q := pertCompression V L s
  have hinj : Function.Injective Q := by
    intro x y hxy
    have h := norm_le_pertCompression V L hL s (x-y)
    change ‖x-y‖ ≤ _ * ‖Q (x-y)‖ at h
    rw [map_sub,hxy,sub_self,norm_zero,mul_zero] at h
    exact sub_eq_zero.1 (norm_eq_zero.1 (le_antisymm h (norm_nonneg _)))
  exact ContinuousLinearEquiv.ofBijective Q (LinearMap.ker_eq_bot.2 hinj)
    (LinearMap.range_eq_top.2 (LinearMap.injective_iff_surjective.1 hinj))

@[simp] theorem pertCompressionEquiv_apply (V : Submodule ℝ H) (L : H →L[ℝ] H)
    (hL : ∀ x, L (L x) = 0) (s : ℝ) (x : V) :
    pertCompressionEquiv V L hL s x = pertCompression V L s x := rfl

theorem norm_pertCompressionEquiv_symm_le (V : Submodule ℝ H) (L : H →L[ℝ] H)
    (hL : ∀ x, L (L x) = 0) (s : ℝ) :
    ‖(pertCompressionEquiv V L hL s).symm.toContinuousLinearMap‖ ≤ (1 + |s| * ‖L‖)^2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (sq_nonneg _)
  intro x
  have h := norm_le_pertCompression V L hL s ((pertCompressionEquiv V L hL s).symm x)
  rw [← pertCompressionEquiv_apply V L hL,ContinuousLinearEquiv.apply_symm_apply] at h
  exact h


/-- Proposition 3.1, (perturb): the minimum after a change of one coefficient.
The affine set is Y+V, where Y is orthogonal to the transformed variation
space V. -/
theorem exists_perturbed_minimum_eq (V : Submodule ℝ H) (L : H →L[ℝ] H)
    (hL : ∀ x, L (L x) = 0) (s : ℝ) (Y : H) (hY : ∀ v : V, ⟪Y,(v:H)⟫ = 0) :
    let b := V.orthogonalProjectionOnto (pertOp L s Y)
    let Q := pertCompressionEquiv V L hL s
    ∃ w : V, (∀ v : V,
      ‖Y+(w:H)+s • L (Y+(w:H))‖^2 ≤ ‖Y+(v:H)+s • L (Y+(v:H))‖^2) ∧
      ‖Y+(w:H)+s • L (Y+(w:H))‖^2 =
        ‖Y‖^2+⟪Y,pertOp L s Y⟫-⟪b,Q.symm b⟫ := by
  dsimp only
  let b := V.orthogonalProjectionOnto (pertOp L s Y)
  let Q := pertCompressionEquiv V L hL s
  let w := -Q.symm b
  let T : H →L[ℝ] H := 1+s • L
  have hT (x : H) : T x = x+s • L x := rfl
  have hw : pertCompression V L s w = -b := by
    change Q (-Q.symm b) = -b
    rw [map_neg,ContinuousLinearEquiv.apply_symm_apply]
  have hb (v : V) : ⟪T Y,T (v:H)⟫ = ⟪b,v⟫ := by
    rw [hT,hT,real_inner_comm ((v:H)+s • L v),inner_shear_eq]
    rw [real_inner_comm Y (v:H),hY,zero_add]
    rw [← real_inner_comm (v:H),Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  have hEuler (v : V) : ⟪T (Y+(w:H)),T (v:H)⟫ = 0 := by
    rw [map_add,inner_add_left,hb,hT (w:H),hT (v:H),← inner_pertCompression,hw,inner_neg_left]
    ring
  refine ⟨w,fun v => ?_,?_⟩
  · rw [← hT,← hT]
    have h := hEuler (v-w)
    change ⟪T (Y+(w:H)),T ((v:H)-(w:H))⟫ = 0 at h
    have hs : T (Y+(v:H)) = T (Y+(w:H))+T ((v:H)-(w:H)) := by rw [← map_add]; congr 1; abel
    rw [hs,← real_inner_self_eq_norm_sq,← real_inner_self_eq_norm_sq,
      inner_add_left,inner_add_right,inner_add_right,h,real_inner_comm (T (Y+(w:H))) (T ((v:H)-(w:H))),h]
    have hnn : 0 ≤ ⟪T ((v:H)-(w:H)),T ((v:H)-(w:H))⟫ := real_inner_self_nonneg
    linarith
  · rw [← hT,← real_inner_self_eq_norm_sq, map_add,inner_add_left,inner_add_right,inner_add_right,
      hb,real_inner_comm (T Y) (T (w:H)),hb,hT (w:H),← inner_pertCompression,hw,inner_neg_left]
    rw [hT Y,inner_shear_eq,real_inner_self_eq_norm_sq]
    change ‖Y‖^2+⟪Y,pertOp L s Y⟫ + ⟪b,w⟫ +
      (⟪b,w⟫ - ⟪b,w⟫) = _
    rw [show w = -Q.symm b from rfl,inner_neg_right]
    ring

end OrientedLines.Analysis
