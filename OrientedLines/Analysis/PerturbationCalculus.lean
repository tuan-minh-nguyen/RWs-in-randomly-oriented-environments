module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.Banach
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Tactic.NoncommRing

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

namespace OrientedLines.Analysis

variable {R : Type*} [NormedRing R] [NormedAlgebra ℝ R]

/-- A quadratic polynomial with coefficients in a normed algebra. -/
def operatorQuadratic (A B : R) (s : ℝ) : R := 1+s • A+s^2 • B

def operatorQuadraticD1 (A B : R) (s : ℝ) : R := A+(2*s) • B

def operatorQuadraticD2 (B : R) : R := (2:ℝ) • B

theorem hasDerivAt_operatorQuadratic (A B : R) (s : ℝ) :
    HasDerivAt (operatorQuadratic A B) (operatorQuadraticD1 A B s) s := by
  unfold operatorQuadratic operatorQuadraticD1
  have h1 := (hasDerivAt_id s).smul_const A
  have h2 := (hasDerivAt_pow 2 s).smul_const B
  convert (h1.const_add (1:R)).add h2 using 1 <;> try rfl
  norm_num

theorem hasDerivAt_operatorQuadraticD1 (A B : R) (s : ℝ) :
    HasDerivAt (operatorQuadraticD1 A B) (operatorQuadraticD2 B) s := by
  unfold operatorQuadraticD1 operatorQuadraticD2
  simpa using ((hasDerivAt_id s).const_mul 2 |>.smul_const B).const_add A

noncomputable def operatorQuadraticInv (A B : R) (s : ℝ) : R :=
  Ring.inverse (operatorQuadratic A B s)

theorem contDiff_operatorQuadraticInv [HasSummableGeomSeries R] (A B : R)
    (h : ∀ s, IsUnit (operatorQuadratic A B s)) (n : WithTop ℕ∞) :
    ContDiff ℝ n (operatorQuadraticInv A B) := by
  rw [contDiff_iff_contDiffAt]
  intro s
  have hQ : ContDiffAt ℝ n (operatorQuadratic A B) s := by unfold operatorQuadratic; fun_prop
  have hi := contDiffAt_ringInverse ℝ (n := n) (h s).unit
  rw [IsUnit.unit_spec] at hi
  exact hi.comp s hQ

noncomputable def operatorInvD1 (A B : R) (s : ℝ) : R :=
  -(operatorQuadraticInv A B s * operatorQuadraticD1 A B s * operatorQuadraticInv A B s)

noncomputable def operatorInvD2 (A B : R) (s : ℝ) : R :=
  let N := operatorQuadraticInv A B s
  let Q₁ := operatorQuadraticD1 A B s
  let Q₂ := operatorQuadraticD2 B
  2*(N*Q₁*N*Q₁*N)-N*Q₂*N

noncomputable def operatorInvD3 (A B : R) (s : ℝ) : R :=
  let N := operatorQuadraticInv A B s
  let Q₁ := operatorQuadraticD1 A B s
  let Q₂ := operatorQuadraticD2 B
  (-6:R)*(N*Q₁*N*Q₁*N*Q₁*N)+3*(N*Q₂*N*Q₁*N)+3*(N*Q₁*N*Q₂*N)

theorem hasDerivAt_operatorQuadraticInv [HasSummableGeomSeries R] (A B : R)
    (h : ∀ s, IsUnit (operatorQuadratic A B s)) (s : ℝ) :
    HasDerivAt (operatorQuadraticInv A B) (operatorInvD1 A B s) s := by
  let Q := operatorQuadratic A B
  let N := operatorQuadraticInv A B
  let Q' := operatorQuadraticD1 A B s
  have hN := (contDiff_operatorQuadraticInv A B h 1).differentiable (by norm_num : (1:WithTop ℕ∞) ≠ 0)
    s |>.hasDerivAt
  have hQ := hasDerivAt_operatorQuadratic A B s
  have hP := hQ.mul hN
  change HasDerivAt (fun t => Q t*N t) (Q'*N s+Q s*deriv N s) s at hP
  have hc : (fun t => Q t*N t) = fun _ => 1 := by
    funext t
    exact Ring.mul_inverse_cancel _ (h t)
  rw [hc] at hP
  have hzero := hP.unique (hasDerivAt_const s (1:R))
  have hdiff : Q s*deriv N s = -(Q'*N s) := by
    rw [← add_eq_zero_iff_eq_neg]
    simpa [add_comm] using hzero
  have hd : deriv N s = -(N s*Q'*N s) := by
    calc
      _ = (N s*Q s)*deriv N s := by
        have hi : N s*Q s=1 := Ring.inverse_mul_cancel _ (h s)
        rw [hi,one_mul]
      _ = N s*(Q s*deriv N s) := by rw [mul_assoc]
      _ = _ := by rw [hdiff,mul_neg,← mul_assoc]
  change HasDerivAt N (-(N s*Q'*N s)) s
  rw [← hd]
  exact hN

theorem hasDerivAt_operatorInvD1 [HasSummableGeomSeries R] (A B : R)
    (h : ∀ s, IsUnit (operatorQuadratic A B s)) (s : ℝ) :
    HasDerivAt (operatorInvD1 A B) (operatorInvD2 A B s) s := by
  let N := operatorQuadraticInv A B
  let Q₁ := operatorQuadraticD1 A B
  have hN : HasDerivAt N (-(N s*Q₁ s*N s)) s := hasDerivAt_operatorQuadraticInv A B h s
  have hQ := hasDerivAt_operatorQuadraticD1 A B s
  have hh := ((hN.mul hQ).mul hN).neg
  convert hh using 1 <;> try rfl
  simp only [operatorInvD2,N,Q₁,Pi.mul_apply]
  noncomm_ring

theorem hasDerivAt_operatorInvD2 [HasSummableGeomSeries R] (A B : R)
    (h : ∀ s, IsUnit (operatorQuadratic A B s)) (s : ℝ) :
    HasDerivAt (operatorInvD2 A B) (operatorInvD3 A B s) s := by
  let N := operatorQuadraticInv A B
  let Q₁ := operatorQuadraticD1 A B
  let Q₂ := operatorQuadraticD2 B
  have hN : HasDerivAt N (-(N s*Q₁ s*N s)) s := hasDerivAt_operatorQuadraticInv A B h s
  have hQ := hasDerivAt_operatorQuadraticD1 A B s
  have hQ₂ := hasDerivAt_const s Q₂
  have h1 := ((((hN.mul hQ).mul hN).mul hQ).mul hN).const_mul (2:R)
  have h2 := (hN.mul hQ₂).mul hN
  have hh := h1.sub h2
  convert hh using 1 <;> try rfl
  simp only [operatorInvD3,N,Q₁,Q₂,Pi.mul_apply]
  noncomm_ring


/-- Uniform bounds for the inverse derivatives whenever the inverse and
the first two derivatives of the polynomial have norm at most K². -/
theorem norm_operatorInv_derivs_le (P Q : R) (s K : ℝ) (hK : 1 ≤ K)
    (hN : ‖operatorQuadraticInv P Q s‖ ≤ K^2)
    (hA : ‖operatorQuadraticD1 P Q s‖ ≤ K^2)
    (hB : ‖operatorQuadraticD2 Q‖ ≤ K^2) :
    ‖operatorInvD1 P Q s‖ ≤ K^6 ∧
    ‖operatorInvD2 P Q s‖ ≤ 3*K^10 ∧
    ‖operatorInvD3 P Q s‖ ≤ 12*K^14 := by
  let N := operatorQuadraticInv P Q s
  let A := operatorQuadraticD1 P Q s
  let B := operatorQuadraticD2 Q
  have hmul (X Y : R) (j k : ℕ) (hX : ‖X‖ ≤ K^j) (hY : ‖Y‖ ≤ K^k) :
      ‖X*Y‖ ≤ K^(j+k) := by
    rw [pow_add]
    exact (norm_mul_le X Y).trans (mul_le_mul hX hY (norm_nonneg _) (by positivity))
  have hNA := hmul N A 2 2 hN hA
  have hNAN := hmul (N*A) N 4 2 hNA hN
  have hNANA := hmul (N*A*N) A 6 2 hNAN hA
  have hNANAN := hmul (N*A*N*A) N 8 2 hNANA hN
  have hNANANA := hmul (N*A*N*A*N) A 10 2 hNANAN hA
  have hNANANAN := hmul (N*A*N*A*N*A) N 12 2 hNANANA hN
  have hNB := hmul N B 2 2 hN hB
  have hNBN := hmul (N*B) N 4 2 hNB hN
  have hNBNA := hmul (N*B*N) A 6 2 hNBN hA
  have hNBNAN := hmul (N*B*N*A) N 8 2 hNBNA hN
  have hNANB := hmul (N*A*N) B 6 2 hNAN hB
  have hNANBN := hmul (N*A*N*B) N 8 2 hNANB hN
  have h2 (T : R) : ‖2*T‖ ≤ 2*‖T‖ := by
    rw [two_mul]
    linarith [norm_add_le T T]
  have h3 (T : R) : ‖3*T‖ ≤ 3*‖T‖ := by
    rw [show (3:R)=2+1 by norm_num,add_mul,one_mul]
    linarith [norm_add_le (2*T) T,h2 T]
  have h6 (T : R) : ‖(-6:R)*T‖ ≤ 6*‖T‖ := by
    rw [show (-6:R)*T = -(6*T) by simp only [neg_mul],norm_neg,show (6:R)=3+3 by norm_num,add_mul]
    linarith [norm_add_le (3*T) (3*T),h3 T]
  norm_num only [Nat.reduceAdd] at hNAN hNANAN hNANANAN hNBN hNBNAN hNANBN
  refine ⟨?_,?_,?_⟩
  · change ‖-(N*A*N)‖ ≤ K^6
    rw [norm_neg]
    exact hNAN
  · change ‖2*(N*A*N*A*N)-N*B*N‖ ≤ 3*K^10
    refine (norm_sub_le (2*(N*A*N*A*N)) (N*B*N)).trans ?_
    have hKpow : K^6 ≤ K^10 := pow_le_pow_right₀ hK (by norm_num)
    linarith [h2 (N*A*N*A*N), hNANAN, hNBN]
  · change ‖(-6:R)*(N*A*N*A*N*A*N)+3*(N*B*N*A*N)+3*(N*A*N*B*N)‖ ≤ 12*K^14
    refine (norm_add_le ((-6:R)*(N*A*N*A*N*A*N)+3*(N*B*N*A*N)) (3*(N*A*N*B*N))).trans ?_
    have hhead := norm_add_le ((-6:R)*(N*A*N*A*N*A*N)) (3*(N*B*N*A*N))
    have hKpow : K^10 ≤ K^14 := pow_le_pow_right₀ hK (by norm_num)
    linarith [h6 (N*A*N*A*N*A*N),h3 (N*B*N*A*N),h3 (N*A*N*B*N),hNANANAN,hNBNAN,hNANBN]
end OrientedLines.Analysis

namespace OrientedLines.Analysis
open RealInnerProductSpace ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
/-- The coefficient of s in the compressed perturbation. -/
noncomputable def pertCompressionLin (V : Submodule ℝ H) (L : H →L[ℝ] H) : V →L[ℝ] V :=
  V.orthogonalProjectionOnto.comp ((L+adjoint L).comp V.subtypeL)

/-- The coefficient of s² in the compressed perturbation. -/
noncomputable def pertCompressionQuad (V : Submodule ℝ H) (L : H →L[ℝ] H) : V →L[ℝ] V :=
  V.orthogonalProjectionOnto.comp (((adjoint L).comp L).comp V.subtypeL)

theorem pertCompression_eq_poly (V : Submodule ℝ H) (L : H →L[ℝ] H) (s : ℝ) :
    pertCompression V L s = 1+s • pertCompressionLin V L+s^2 • pertCompressionQuad V L := by
  ext x : 1
  change V.orthogonalProjectionOnto ((x:H)+pertOp L s x) = x+s • pertCompressionLin V L x+s^2 • pertCompressionQuad V L x
  rw [map_add,V.orthogonalProjectionOnto_mem_subspace_eq_self]
  simp [pertOp,pertCompressionLin,pertCompressionQuad,map_add,map_smul,add_assoc]


theorem isUnit_compressedPolynomial (V : Submodule ℝ H) (L : H →L[ℝ] H)
    (hL : ∀ x, L (L x) = 0) (s : ℝ) :
    IsUnit (operatorQuadratic (pertCompressionLin V L) (pertCompressionQuad V L) s) := by
  rw [operatorQuadratic,← pertCompression_eq_poly]
  exact ⟨(pertCompressionEquiv V L hL s).toUnit,rfl⟩

theorem compressedPolynomialInv_eq (V : Submodule ℝ H) (L : H →L[ℝ] H)
    (hL : ∀ x, L (L x) = 0) (s : ℝ) :
    operatorQuadraticInv (pertCompressionLin V L) (pertCompressionQuad V L) s =
      (pertCompressionEquiv V L hL s).symm.toContinuousLinearMap := by
  rw [operatorQuadraticInv,operatorQuadratic,← pertCompression_eq_poly]
  change Ring.inverse ((pertCompressionEquiv V L hL s).toUnit : V →L[ℝ] V) = _
  rw [Ring.inverse_unit]
  rfl

theorem hasDerivAt_pertCompressionEquiv_inv (V : Submodule ℝ H) (L : H →L[ℝ] H)
    (hL : ∀ x, L (L x) = 0) (s : ℝ) :
    HasDerivAt (fun t => (pertCompressionEquiv V L hL t).symm.toContinuousLinearMap)
      (operatorInvD1 (pertCompressionLin V L) (pertCompressionQuad V L) s) s := by
  have h := hasDerivAt_operatorQuadraticInv (pertCompressionLin V L) (pertCompressionQuad V L)
    (isUnit_compressedPolynomial V L hL) s
  rw [show operatorQuadraticInv (pertCompressionLin V L) (pertCompressionQuad V L) =
    fun t => (pertCompressionEquiv V L hL t).symm.toContinuousLinearMap from
    funext (compressedPolynomialInv_eq V L hL)] at h
  exact h
omit [CompleteSpace H] in
theorem norm_compression_le (V : Submodule ℝ H) (A : H →L[ℝ] H) :
    ‖V.orthogonalProjectionOnto.comp (A.comp V.subtypeL)‖ ≤ ‖A‖ := by
  calc
    _ ≤ ‖V.orthogonalProjectionOnto‖*‖A.comp V.subtypeL‖ := opNorm_comp_le _ _
    _ ≤ 1*(‖A‖*1) := by
      gcongr
      · exact V.orthogonalProjectionOnto_norm_le
      · exact (opNorm_comp_le A V.subtypeL).trans (by
          simpa using mul_le_mul_of_nonneg_left (Submodule.norm_subtypeL_le V) (norm_nonneg A))
    _ = _ := by ring

theorem norm_pertCompressionLin_le (V : Submodule ℝ H) (L : H →L[ℝ] H) :
    ‖pertCompressionLin V L‖ ≤ 2*‖L‖ := by
  refine (norm_compression_le V (L+adjoint L)).trans ?_
  calc
    _ ≤ ‖L‖+‖adjoint L‖ := norm_add_le _ _
    _ = _ := by rw [LinearIsometryEquiv.norm_map]; ring

theorem norm_pertCompressionQuad_le (V : Submodule ℝ H) (L : H →L[ℝ] H) :
    ‖pertCompressionQuad V L‖ ≤ ‖L‖^2 := by
  refine (norm_compression_le V ((adjoint L).comp L)).trans ?_
  calc
    _ ≤ ‖adjoint L‖*‖L‖ := opNorm_comp_le _ _
    _ = _ := by rw [LinearIsometryEquiv.norm_map,pow_two]

theorem norm_pertCompressionD1_le (V : Submodule ℝ H) (L : H →L[ℝ] H) {s : ℝ}
    (hs : |s| ≤ 2) :
    ‖operatorQuadraticD1 (pertCompressionLin V L) (pertCompressionQuad V L) s‖ ≤ (1+2*‖L‖)^2 := by
  unfold operatorQuadraticD1
  refine (opNorm_add_le (pertCompressionLin V L) ((2*s) • pertCompressionQuad V L)).trans ?_
  have hsm := opNorm_smul_le (2*s) (pertCompressionQuad V L)
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at hsm
  have hlin := norm_pertCompressionLin_le V L
  have hquad := norm_pertCompressionQuad_le V L
  have hm : 2*|s| * ‖pertCompressionQuad V L‖ ≤ 4*‖L‖^2 := by gcongr <;> try linarith
  nlinarith [norm_nonneg L]

theorem norm_pertCompressionD2_le (V : Submodule ℝ H) (L : H →L[ℝ] H) :
    ‖operatorQuadraticD2 (pertCompressionQuad V L)‖ ≤ (1+2*‖L‖)^2 := by
  unfold operatorQuadraticD2
  have hsm := opNorm_smul_le (2:ℝ) (pertCompressionQuad V L)
  rw [Real.norm_eq_abs,abs_of_pos (by norm_num : (0:ℝ)<2)] at hsm
  nlinarith [norm_pertCompressionQuad_le V L,norm_nonneg L]


theorem norm_compressedPolynomialInv_le (V : Submodule ℝ H) (L : H →L[ℝ] H)
    (hL : ∀ x, L (L x) = 0) {s : ℝ} (hs : |s| ≤ 2) :
    ‖operatorQuadraticInv (pertCompressionLin V L) (pertCompressionQuad V L) s‖ ≤ (1+2*‖L‖)^2 := by
  rw [compressedPolynomialInv_eq V L hL]
  refine (norm_pertCompressionEquiv_symm_le V L hL s).trans ?_
  gcongr

/-- Uniform derivative bounds for the inverse of the actual compressed operator. -/
theorem norm_compressedInverse_derivs_le (V : Submodule ℝ H) (L : H →L[ℝ] H)
    (hL : ∀ x, L (L x) = 0) {s : ℝ} (hs : |s| ≤ 2) :
    let A := pertCompressionLin V L
    let B := pertCompressionQuad V L
    let K := 1+2*‖L‖
    ‖operatorInvD1 A B s‖ ≤ K^6 ∧
    ‖operatorInvD2 A B s‖ ≤ 3*K^10 ∧
    ‖operatorInvD3 A B s‖ ≤ 12*K^14 :=
  norm_operatorInv_derivs_le _ _ s _ (by linarith [norm_nonneg L])
    (norm_compressedPolynomialInv_le V L hL hs)
    (norm_pertCompressionD1_le V L hs) (norm_pertCompressionD2_le V L)

end OrientedLines.Analysis

