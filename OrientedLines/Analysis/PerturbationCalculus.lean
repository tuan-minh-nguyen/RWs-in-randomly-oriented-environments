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
public import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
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
  have hm : 2*|s| * ‖pertCompressionQuad V L‖ ≤ 4*‖L‖^2 := by gcongr; linarith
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


namespace OrientedLines.Analysis
open RealInnerProductSpace ContinuousLinearMap
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- The iterated product rule for the scalar form ⟪u, Nv⟫.
The indices a, b, c count the derivatives already taken in each argument. -/
noncomputable def innerOperatorDeriv (u : ℕ → ℝ → V) (N : ℕ → ℝ → V →L[ℝ] V)
    (v : ℕ → ℝ → V) : ℕ → ℕ → ℕ → ℕ → ℝ → ℝ
  | 0, a, b, c, s => ⟪u a s,N b s (v c s)⟫
  | j+1, a, b, c, s => innerOperatorDeriv u N v j (a+1) b c s +
      innerOperatorDeriv u N v j a (b+1) c s + innerOperatorDeriv u N v j a b (c+1) s

theorem hasDerivAt_innerOperator (u : ℕ → ℝ → V) (N : ℕ → ℝ → V →L[ℝ] V)
    (v : ℕ → ℝ → V) (m j a b c : ℕ) (s : ℝ)
    (hu : ∀ n < m, HasDerivAt (u n) (u (n+1) s) s)
    (hN : ∀ n < m, HasDerivAt (N n) (N (n+1) s) s)
    (hv : ∀ n < m, HasDerivAt (v n) (v (n+1) s) s)
    (ha : a+j < m) (hb : b+j < m) (hc : c+j < m) :
    HasDerivAt (innerOperatorDeriv u N v j a b c)
      (innerOperatorDeriv u N v (j+1) a b c s) s := by
  induction j generalizing a b c with
  | zero =>
    have h := (hu a (by omega)).inner ℝ ((hN b (by omega)).clm_apply (hv c (by omega)))
    convert h using 1 <;> try rfl
    simp only [innerOperatorDeriv,inner_add_right]
    ring
  | succ j ih =>
    have h1 := ih (a+1) b c (by omega) (by omega) (by omega)
    have h2 := ih a (b+1) c (by omega) (by omega) (by omega)
    have h3 := ih a b (c+1) (by omega) (by omega) (by omega)
    exact (h1.add h2).add h3

theorem abs_innerOperatorDeriv_le (u : ℕ → ℝ → V) (N : ℕ → ℝ → V →L[ℝ] V)
    (v : ℕ → ℝ → V) (m j a b c : ℕ) (s U W T : ℝ)
    (hU : 0 ≤ U) (hW : 0 ≤ W) (_hT : 0 ≤ T)
    (hu : ∀ n ≤ m, ‖u n s‖ ≤ U) (hN : ∀ n ≤ m, ‖N n s‖ ≤ W)
    (hv : ∀ n ≤ m, ‖v n s‖ ≤ T)
    (ha : a+j ≤ m) (hb : b+j ≤ m) (hc : c+j ≤ m) :
    |innerOperatorDeriv u N v j a b c s| ≤ 3^j*U*W*T := by
  induction j generalizing a b c with
  | zero =>
    simp only [innerOperatorDeriv,pow_zero,one_mul]
    calc
      _ ≤ ‖u a s‖*‖N b s (v c s)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖u a s‖*(‖N b s‖*‖v c s‖) :=
        mul_le_mul_of_nonneg_left (le_opNorm _ _) (norm_nonneg _)
      _ ≤ U*(W*T) := mul_le_mul (hu a (by omega))
        (mul_le_mul (hN b (by omega)) (hv c (by omega)) (norm_nonneg _) hW)
        (by positivity) hU
      _ = _ := by ring
  | succ j ih =>
    simp only [innerOperatorDeriv]
    have h1 := ih (a+1) b c (by omega) (by omega) (by omega)
    have h2 := ih a (b+1) c (by omega) (by omega) (by omega)
    have h3 := ih a b (c+1) (by omega) (by omega) (by omega)
    have h := abs_add_le (innerOperatorDeriv u N v j (a+1) b c s +
      innerOperatorDeriv u N v j a (b+1) c s) (innerOperatorDeriv u N v j a b (c+1) s)
    have hh := abs_add_le (innerOperatorDeriv u N v j (a+1) b c s)
      (innerOperatorDeriv u N v j a (b+1) c s)
    rw [pow_succ]
    linarith

/-- Derivatives up to order three of sa+s²b. -/
noncomputable def vectorQuadraticDeriv (a b : V) : ℕ → ℝ → V
  | 0, s => s • a+s^2 • b
  | 1, s => a+(2*s) • b
  | 2, _ => (2:ℝ) • b
  | _+3, _ => 0

theorem hasDerivAt_vectorQuadraticDeriv (a b : V) (n : ℕ) (s : ℝ) :
    HasDerivAt (vectorQuadraticDeriv a b n) (vectorQuadraticDeriv a b (n+1) s) s := by
  rcases n with _ | _ | _ | n
  · have h1 := (hasDerivAt_id s).smul_const a
    have h2 := (hasDerivAt_pow 2 s).smul_const b
    convert h1.add h2 using 1 <;> try rfl
    norm_num [vectorQuadraticDeriv]
  · have h := ((hasDerivAt_id s).const_mul 2 |>.smul_const b).const_add a
    convert h using 1 <;> try rfl
    simp [vectorQuadraticDeriv]
  · exact hasDerivAt_const s _
  · exact hasDerivAt_const s _

theorem norm_vectorQuadraticDeriv_le (a b : V) {A B : ℝ} (hA : ‖a‖ ≤ A)
    (hB : ‖b‖ ≤ B) (n : ℕ) {s : ℝ} (hs : |s| ≤ 2) :
    ‖vectorQuadraticDeriv a b n s‖ ≤ 2*A+4*B := by
  have hA0 := (norm_nonneg a).trans hA
  have hB0 := (norm_nonneg b).trans hB
  rcases n with _ | _ | _ | n
  · simp only [vectorQuadraticDeriv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_pow]
    have h1 : |s| *‖a‖ ≤ 2*A := by gcongr
    have h2 : |s|^2*‖b‖ ≤ 4*B := by
      calc
        _ ≤ (2:ℝ)^2*B := by gcongr
        _ = _ := by ring
    linarith
  · simp only [vectorQuadraticDeriv]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)]
    have h1 : 2 * |s| *‖b‖ ≤ 4*B := by
      calc
        _ ≤ (2:ℝ)*2*B := by gcongr
        _ = _ := by ring
    linarith
  · simp only [vectorQuadraticDeriv,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    linarith
  · simp [vectorQuadraticDeriv]
    positivity

end OrientedLines.Analysis

namespace OrientedLines.Analysis
open RealInnerProductSpace ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]

noncomputable def compressionInvDeriv (V : Submodule ℝ H) (L : H →L[ℝ] H) :
    ℕ → ℝ → V →L[ℝ] V
  | 0 => operatorQuadraticInv (pertCompressionLin V L) (pertCompressionQuad V L)
  | 1 => operatorInvD1 (pertCompressionLin V L) (pertCompressionQuad V L)
  | 2 => operatorInvD2 (pertCompressionLin V L) (pertCompressionQuad V L)
  | 3 => operatorInvD3 (pertCompressionLin V L) (pertCompressionQuad V L)
  | _+4 => fun _ => 0

theorem hasDerivAt_compressionInvDeriv (V : Submodule ℝ H) (L : H →L[ℝ] H)
    (hL : ∀ x, L (L x) = 0) (n : ℕ) (hn : n < 3) (s : ℝ) :
    HasDerivAt (compressionInvDeriv V L n) (compressionInvDeriv V L (n+1) s) s := by
  interval_cases n
  · exact hasDerivAt_operatorQuadraticInv _ _ (isUnit_compressedPolynomial V L hL) s
  · exact hasDerivAt_operatorInvD1 _ _ (isUnit_compressedPolynomial V L hL) s
  · exact hasDerivAt_operatorInvD2 _ _ (isUnit_compressedPolynomial V L hL) s

theorem norm_compressionInvDeriv_le (V : Submodule ℝ H) (L : H →L[ℝ] H)
    (hL : ∀ x, L (L x) = 0) (n : ℕ) (hn : n ≤ 3) {s : ℝ} (hs : |s| ≤ 2) :
    ‖compressionInvDeriv V L n s‖ ≤ 12*(1+2*‖L‖)^14 := by
  let K := 1+2*‖L‖
  have hK : 1 ≤ K := by dsimp [K]; linarith [norm_nonneg L]
  have hp : 0 ≤ K^14 := pow_nonneg (by linarith) _
  have h0 := norm_compressedPolynomialInv_le V L hL hs
  obtain ⟨h1,h2,h3⟩ := norm_compressedInverse_derivs_le V L hL hs
  change ‖compressionInvDeriv V L n s‖ ≤ 12*K^14
  interval_cases n
  · exact h0.trans (by change K^2 ≤ 12*K^14; linarith [pow_le_pow_right₀ hK (show 2 ≤ 14 by decide)])
  · exact h1.trans (by change K^6 ≤ 12*K^14; linarith [pow_le_pow_right₀ hK (show 6 ≤ 14 by decide)])
  · exact h2.trans (by change 3*K^10 ≤ 12*K^14; linarith [pow_le_pow_right₀ hK (show 10 ≤ 14 by decide)])
  · exact h3

/-- The projected perturbation and its derivatives. -/
noncomputable def projectedPertOpDeriv (V : Submodule ℝ H) (L : H →L[ℝ] H) (Y : H) :
    ℕ → ℝ → V :=
  vectorQuadraticDeriv (V.orthogonalProjectionOnto ((L+adjoint L) Y))
    (V.orthogonalProjectionOnto ((adjoint L) (L Y)))

theorem projectedPertOpDeriv_zero_eq (V : Submodule ℝ H) (L : H →L[ℝ] H) (Y : H) (s : ℝ) :
    projectedPertOpDeriv V L Y 0 s = V.orthogonalProjectionOnto (pertOp L s Y) := by
  simp [projectedPertOpDeriv,vectorQuadraticDeriv,pertOp,map_add,map_smul]

omit [FiniteDimensional ℝ H] in
theorem norm_pertOpDeriv_le (L : H →L[ℝ] H) (Y : H) (n : ℕ) {s : ℝ} (hs : |s| ≤ 2) :
    ‖vectorQuadraticDeriv ((L+adjoint L) Y) ((adjoint L) (L Y)) n s‖ ≤
      2*(1+2*‖L‖)*(‖L Y‖+‖(adjoint L) Y‖) := by
  let A := ‖L Y‖+‖(adjoint L) Y‖
  have hA : ‖(L+adjoint L) Y‖ ≤ A := norm_add_le _ _
  have hB : ‖(adjoint L) (L Y)‖ ≤ ‖L‖*A := by
    refine (le_opNorm (adjoint L) (L Y)).trans ?_
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)
  exact (norm_vectorQuadraticDeriv_le _ _ hA hB n hs).trans (by dsimp [A]; ring_nf; rfl)

theorem norm_projectedPertOpDeriv_le (V : Submodule ℝ H) (L : H →L[ℝ] H) (Y : H)
    (n : ℕ) {s : ℝ} (hs : |s| ≤ 2) :
    ‖projectedPertOpDeriv V L Y n s‖ ≤ 2*(1+2*‖L‖)*(‖L Y‖+‖(adjoint L) Y‖) := by
  let A := ‖L Y‖+‖(adjoint L) Y‖
  have hproj (x : H) : ‖V.orthogonalProjectionOnto x‖ ≤ ‖x‖ := by
    calc
      _ ≤ ‖V.orthogonalProjectionOnto‖*‖x‖ := le_opNorm _ _
      _ ≤ 1*‖x‖ := mul_le_mul_of_nonneg_right V.orthogonalProjectionOnto_norm_le (norm_nonneg x)
      _ = _ := one_mul _
  have hA : ‖V.orthogonalProjectionOnto ((L+adjoint L) Y)‖ ≤ A :=
    (hproj _).trans (norm_add_le _ _)
  have hB : ‖V.orthogonalProjectionOnto ((adjoint L) (L Y))‖ ≤ ‖L‖*A := by
    refine (hproj _).trans ((le_opNorm (adjoint L) (L Y)).trans ?_)
    rw [LinearIsometryEquiv.norm_map]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _)) (norm_nonneg _)
  exact (norm_vectorQuadraticDeriv_le _ _ hA hB n hs).trans (by dsimp [A]; ring_nf; rfl)

/-- The scalar expression of the perturbed minimum and its first three derivatives.
At order zero this is precisely (perturb). -/
noncomputable def pertEnergyDeriv (V : Submodule ℝ H) (L : H →L[ℝ] H) (Y : H)
    (n : ℕ) (s : ℝ) : ℝ :=
  (if n=0 then ‖Y‖^2 else 0)+
    ⟪Y,vectorQuadraticDeriv ((L+adjoint L) Y) ((adjoint L) (L Y)) n s⟫ -
    innerOperatorDeriv (projectedPertOpDeriv V L Y) (compressionInvDeriv V L)
      (projectedPertOpDeriv V L Y) n 0 0 0 s

theorem pertEnergyDeriv_zero_eq (V : Submodule ℝ H) (L : H →L[ℝ] H) (Y : H)
    (hL : ∀ x, L (L x) = 0) (s : ℝ) :
    let b := V.orthogonalProjectionOnto (pertOp L s Y)
    pertEnergyDeriv V L Y 0 s =
      ‖Y‖^2+⟪Y,pertOp L s Y⟫-⟪b,(pertCompressionEquiv V L hL s).symm b⟫ := by
  simp only [pertEnergyDeriv,if_true,vectorQuadraticDeriv,innerOperatorDeriv,
    projectedPertOpDeriv_zero_eq,compressionInvDeriv,compressedPolynomialInv_eq V L hL,
    ContinuousLinearEquiv.coe_coe]
  rfl

theorem hasDerivAt_pertEnergyDeriv (V : Submodule ℝ H) (L : H →L[ℝ] H) (Y : H)
    (hL : ∀ x, L (L x) = 0) (n : ℕ) (hn : n < 3) (s : ℝ) :
    HasDerivAt (pertEnergyDeriv V L Y n) (pertEnergyDeriv V L Y (n+1) s) s := by
  have hproj (k : ℕ) (hk : k < 3) : HasDerivAt (projectedPertOpDeriv V L Y k)
      (projectedPertOpDeriv V L Y (k+1) s) s := hasDerivAt_vectorQuadraticDeriv _ _ k s
  have h := hasDerivAt_innerOperator _ _ _ 3 n 0 0 0 s hproj
    (fun k hk => hasDerivAt_compressionInvDeriv V L hL k hk s) hproj
    (by omega) (by omega) (by omega)
  have hi := (hasDerivAt_const s Y).inner ℝ (hasDerivAt_vectorQuadraticDeriv
    ((L+adjoint L) Y) ((adjoint L) (L Y)) n s)
  have hh := ((hasDerivAt_const s (if n=0 then ‖Y‖^2 else 0)).add hi).sub h
  convert hh using 1 <;> try rfl
  simp [pertEnergyDeriv]

theorem iteratedDeriv_pertEnergy_eq (V : Submodule ℝ H) (L : H →L[ℝ] H) (Y : H)
    (hL : ∀ x, L (L x) = 0) (n : ℕ) (hn : n ≤ 3) :
    iteratedDeriv n (pertEnergyDeriv V L Y 0) = pertEnergyDeriv V L Y n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [iteratedDeriv_succ, ih (by omega)]
    funext s
    exact (hasDerivAt_pertEnergyDeriv V L Y hL n (by omega) s).deriv

theorem abs_pertEnergy_correction_deriv_le (V : Submodule ℝ H) (L : H →L[ℝ] H) (Y : H)
    (hL : ∀ x, L (L x) = 0) (n : ℕ) (hn : n ≤ 3) {s : ℝ} (hs : |s| ≤ 2) :
    |innerOperatorDeriv (projectedPertOpDeriv V L Y) (compressionInvDeriv V L)
      (projectedPertOpDeriv V L Y) n 0 0 0 s| ≤
      1296*(1+2*‖L‖)^16*(‖L Y‖+‖(adjoint L) Y‖)^2 := by
  let K := 1+2*‖L‖
  let A := ‖L Y‖+‖(adjoint L) Y‖
  have hK : 1 ≤ K := by dsimp [K]; linarith [norm_nonneg L]
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have h := abs_innerOperatorDeriv_le _ _ _ 3 n 0 0 0 s (2*K*A) (12*K^14) (2*K*A)
    (by positivity) (by positivity) (by positivity)
    (fun k _ => norm_projectedPertOpDeriv_le V L Y k hs)
    (fun k hk => norm_compressionInvDeriv_le V L hL k hk hs)
    (fun k _ => norm_projectedPertOpDeriv_le V L Y k hs)
    (by omega) (by omega) (by omega)
  refine h.trans ?_
  calc
    _ ≤ (3:ℝ)^3*(2*K*A)*(12*K^14)*(2*K*A) := by gcongr; norm_num
    _ = _ := by dsimp [K,A]; ring

end OrientedLines.Analysis

namespace OrientedLines.Analysis
open RealInnerProductSpace ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]

/-- The second and third derivatives of the actual perturbed minimum are
controlled by squared responses, as required by the squared-sum hypothesis
of Proposition 3.1. -/
theorem abs_pertEnergy_second_third_le (V : Submodule ℝ H) (L : H →L[ℝ] H) (Y : H)
    (hL : ∀ x, L (L x) = 0) (n : ℕ) (hn : 2 ≤ n) (hn' : n ≤ 3)
    {s : ℝ} (hs : |s| ≤ 2) :
    |iteratedDeriv n (pertEnergyDeriv V L Y 0) s| ≤
      2596*(1+2*‖L‖)^16*(‖L Y‖^2+‖(adjoint L) Y‖^2) := by
  rw [iteratedDeriv_pertEnergy_eq V L Y hL n hn']
  let K := 1+2*‖L‖
  let A := ‖L Y‖+‖(adjoint L) Y‖
  have hK : 1 ≤ K := by dsimp [K]; linarith [norm_nonneg L]
  have hK16 : 1 ≤ K^16 := one_le_pow₀ hK
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hA2 : A^2 ≤ 2*(‖L Y‖^2+‖(adjoint L) Y‖^2) := by
    dsimp [A]; nlinarith [sq_nonneg (‖L Y‖-‖(adjoint L) Y‖)]
  have hY : |⟪Y,vectorQuadraticDeriv ((L+adjoint L) Y) ((adjoint L) (L Y)) n s⟫| ≤ 2*A^2 := by
    interval_cases n
    · simp only [vectorQuadraticDeriv,inner_smul_right]
      have h : ⟪Y,(adjoint L) (L Y)⟫ = ‖L Y‖^2 := by
        rw [adjoint_inner_right,real_inner_self_eq_norm_sq]
      rw [h,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2),abs_of_nonneg (sq_nonneg _)]
      have h' : ‖L Y‖ ≤ A := le_add_of_nonneg_right (norm_nonneg _)
      gcongr
    · simp [vectorQuadraticDeriv]
      positivity
  have hc := abs_pertEnergy_correction_deriv_le V L Y hL n hn' hs
  have h1 : 2*A^2 ≤ 2*K^16*A^2 := by
    calc
      _ = 2*1*A^2 := by ring
      _ ≤ _ := by gcongr
  have he : |pertEnergyDeriv V L Y n s| ≤ 1298*K^16*A^2 := by
    rw [pertEnergyDeriv,if_neg (by omega : n ≠ 0),zero_add]
    refine (abs_sub _ _).trans ?_
    change _ ≤ 1298*K^16*A^2
    linarith
  exact he.trans (by
    change 1298*K^16*A^2 ≤ 2596*K^16*(‖L Y‖^2+‖(adjoint L) Y‖^2)
    calc
      _ ≤ 1298*K^16*(2*(‖L Y‖^2+‖(adjoint L) Y‖^2)) := by gcongr
      _ = _ := by ring)

/-- The first derivative has a single response factor. -/
theorem abs_pertEnergy_first_le (V : Submodule ℝ H) (L : H →L[ℝ] H) (Y : H)
    (hL : ∀ x, L (L x) = 0) {s : ℝ} (hs : |s| ≤ 2) :
    |deriv (pertEnergyDeriv V L Y 0) s| ≤
      1298*(1+2*‖L‖)^17*‖Y‖*(‖L Y‖+‖(adjoint L) Y‖) := by
  rw [(hasDerivAt_pertEnergyDeriv V L Y hL 0 (by decide) s).deriv]
  let K := 1+2*‖L‖
  let A := ‖L Y‖+‖(adjoint L) Y‖
  have hK : 1 ≤ K := by dsimp [K]; linarith [norm_nonneg L]
  have hK17 : K ≤ K^17 := by simpa using pow_le_pow_right₀ hK (show 1 ≤ 17 by decide)
  have hA : 0 ≤ A := by dsimp [A]; positivity
  have hA' : A ≤ K*‖Y‖ := by
    have h1 := le_opNorm L Y
    have h2 := le_opNorm (adjoint L) Y
    rw [LinearIsometryEquiv.norm_map] at h2
    dsimp [A,K]
    nlinarith [norm_nonneg Y]
  have hY := (abs_real_inner_le_norm Y
    (vectorQuadraticDeriv ((L+adjoint L) Y) ((adjoint L) (L Y)) 1 s)).trans
    (mul_le_mul_of_nonneg_left (norm_pertOpDeriv_le L Y 1 hs) (norm_nonneg Y))
  have hc := abs_pertEnergy_correction_deriv_le V L Y hL 1 (by decide) hs
  have hc' : 1296*K^16*A^2 ≤ 1296*K^17*‖Y‖*A := by
    calc
      _ = 1296*K^16*A*A := by ring
      _ ≤ 1296*K^16*(K*‖Y‖)*A := by gcongr
      _ = _ := by ring
  have hY' : ‖Y‖*(2*K*A) ≤ 2*K^17*‖Y‖*A := by
    calc
      _ ≤ ‖Y‖*(2*K^17*A) := by gcongr
      _ = _ := by ring
  rw [pertEnergyDeriv,if_neg (by decide : (0+1:ℕ) ≠ 0),zero_add]
  refine (abs_sub _ _).trans ?_
  change _ ≤ 1298*K^17*‖Y‖*A
  linarith

/-- At the unperturbed coefficient, the first derivative is exactly the
linear response, which is the term that cancels in the interpolation. -/
theorem deriv_pertEnergy_at_zero (V : Submodule ℝ H) (L : H →L[ℝ] H) (Y : H)
    (hL : ∀ x, L (L x) = 0) :
    deriv (pertEnergyDeriv V L Y 0) 0 = 2*⟪Y,L Y⟫ := by
  rw [(hasDerivAt_pertEnergyDeriv V L Y hL 0 (by decide) 0).deriv]
  simp [pertEnergyDeriv,innerOperatorDeriv,projectedPertOpDeriv,vectorQuadraticDeriv,
    inner_add_right,adjoint_inner_right,real_inner_comm]
  ring

end OrientedLines.Analysis


namespace OrientedLines.Analysis
open RealInnerProductSpace ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]

/-- The scalar function whose derivatives are bounded above is the actual
minimum of the perturbed norm on the affine variation space. -/
theorem exists_pertEnergyDeriv_minimizer (V : Submodule ℝ H) (L : H →L[ℝ] H)
    (hL : ∀ x, L (L x) = 0) (Y : H) (hY : ∀ v : V, ⟪Y,(v:H)⟫ = 0)
    (s : ℝ) :
    ∃ w : V, ‖Y+(w:H)+s • L (Y+(w:H))‖^2 = pertEnergyDeriv V L Y 0 s ∧
      ∀ v : V, pertEnergyDeriv V L Y 0 s ≤ ‖Y+(v:H)+s • L (Y+(v:H))‖^2 := by
  obtain ⟨w,hw,he⟩ := exists_perturbed_minimum_eq V L hL s Y hY
  have hh := pertEnergyDeriv_zero_eq V L Y hL s
  dsimp only at he hh
  have he' := he.trans hh.symm
  exact ⟨w,he',fun v => he' ▸ hw v⟩

end OrientedLines.Analysis
namespace OrientedLines.Analysis
open RealInnerProductSpace ContinuousLinearMap Finset
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]

/-- The squared-sum hypothesis (Lb) controls the sum of second and third
derivative magnitudes, uniformly over independent changes of the coefficients. -/
theorem sum_abs_pertEnergy_derivs_le {ι : Type*} (S : Finset ι)
    (V : Submodule ℝ H) (L : ι → H →L[ℝ] H) (Y : H)
    (hL : ∀ b x, L b (L b x) = 0) (C M : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ b ∈ S, ‖L b‖ ≤ C)
    (hsum : ∑ b ∈ S, (‖L b Y‖^2+‖(adjoint (L b)) Y‖^2) ≤ M*‖Y‖^2)
    (n : ℕ) (hn : 2 ≤ n) (hn' : n ≤ 3)
    (s : ι → ℝ) (hs : ∀ b ∈ S, |s b| ≤ 2) :
    ∑ b ∈ S, |iteratedDeriv n (pertEnergyDeriv V (L b) Y 0) (s b)| ≤
      2596*(1+2*C)^16*M*‖Y‖^2 := by
  calc
    _ ≤ ∑ b ∈ S, 2596*(1+2*C)^16*(‖L b Y‖^2+‖(adjoint (L b)) Y‖^2) := by
      refine Finset.sum_le_sum fun b hb => (abs_pertEnergy_second_third_le V (L b) Y (hL b) n hn hn' (hs b hb)).trans ?_
      gcongr
      exact hbound b hb
    _ = 2596*(1+2*C)^16*(∑ b ∈ S, (‖L b Y‖^2+‖(adjoint (L b)) Y‖^2)) := by rw [Finset.mul_sum]
    _ ≤ 2596*(1+2*C)^16*(M*‖Y‖^2) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- The squared-sum hypothesis (Lb) controls the squared first derivative
sum, again for arbitrary changes in [-2,2]. -/
theorem sum_sq_pertEnergy_first_le {ι : Type*} (S : Finset ι)
    (V : Submodule ℝ H) (L : ι → H →L[ℝ] H) (Y : H)
    (hL : ∀ b x, L b (L b x) = 0) (C M : ℝ) (hC : 0 ≤ C)
    (hbound : ∀ b ∈ S, ‖L b‖ ≤ C)
    (hsum : ∑ b ∈ S, (‖L b Y‖^2+‖(adjoint (L b)) Y‖^2) ≤ M*‖Y‖^2)
    (s : ι → ℝ) (hs : ∀ b ∈ S, |s b| ≤ 2) :
    ∑ b ∈ S, |deriv (pertEnergyDeriv V (L b) Y 0) (s b)|^2 ≤
      (2*1298^2)*(1+2*C)^34*M*‖Y‖^4 := by
  calc
    _ ≤ ∑ b ∈ S, (2*1298^2)*(1+2*C)^34*‖Y‖^2*
        (‖L b Y‖^2+‖(adjoint (L b)) Y‖^2) := by
      refine Finset.sum_le_sum fun b hb => ?_
      have h := abs_pertEnergy_first_le V (L b) Y (hL b) (hs b hb)
      have h' : |deriv (pertEnergyDeriv V (L b) Y 0) (s b)| ≤
          1298*(1+2*C)^17*‖Y‖*(‖L b Y‖+‖(adjoint (L b)) Y‖) :=
        h.trans (by gcongr; exact hbound b hb)
      calc
        _ ≤ (1298*(1+2*C)^17*‖Y‖*(‖L b Y‖+‖(adjoint (L b)) Y‖))^2 :=
          pow_le_pow_left₀ (abs_nonneg _) h' 2
        _ = 1298^2*(1+2*C)^34*‖Y‖^2*(‖L b Y‖+‖(adjoint (L b)) Y‖)^2 := by ring
        _ ≤ 1298^2*(1+2*C)^34*‖Y‖^2*(2*(‖L b Y‖^2+‖(adjoint (L b)) Y‖^2)) := by
          gcongr
          nlinarith [sq_nonneg (‖L b Y‖-‖(adjoint (L b)) Y‖)]
        _ = _ := by ring
    _ = (2*1298^2)*(1+2*C)^34*‖Y‖^2*(∑ b ∈ S, (‖L b Y‖^2+‖(adjoint (L b)) Y‖^2)) := by rw [Finset.mul_sum]
    _ ≤ (2*1298^2)*(1+2*C)^34*‖Y‖^2*(M*‖Y‖^2) := mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = _ := by ring

/-- The first-order term in the interpolation is exactly the quadratic
form of the sum of the perturbing operators. -/
theorem sum_first_pertEnergy_zero {ι : Type*} (S : Finset ι) (V : Submodule ℝ H)
    (L : ι → H →L[ℝ] H) (Y : H) (hL : ∀ b x, L b (L b x) = 0)
    (a : ι → ℝ) :
    ∑ b ∈ S, a b * deriv (pertEnergyDeriv V (L b) Y 0) 0 =
      2*⟪Y,(∑ b ∈ S, a b • L b) Y⟫ := by
  simp_rw [deriv_pertEnergy_at_zero V _ Y (hL _)]
  rw [_root_.sum_apply,inner_sum]
  simp only [smul_apply,inner_smul_right]
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

theorem sum_first_pertEnergy_zero_of_cancel {ι : Type*} (S : Finset ι) (V : Submodule ℝ H)
    (L : ι → H →L[ℝ] H) (Y : H) (hL : ∀ b x, L b (L b x) = 0)
    (a : ι → ℝ) (ha : ∑ b ∈ S, a b • L b = 0) :
    ∑ b ∈ S, a b * deriv (pertEnergyDeriv V (L b) Y 0) 0 = 0 := by
  rw [sum_first_pertEnergy_zero S V L Y hL a,ha]
  simp

end OrientedLines.Analysis
