module

public import OrientedLines.Analysis.QuadraticMin
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Perturbing a quadratic minimum

Step 3 of Proposition 3.1 reaches the quadratic response quantities by differentiating the
minimum of `⟨Y,(I+tB)Y⟩` in `t`. The manuscript records three facts, and the first two are
identities:

> For every variation `v`, the Euler equations prove `⟨(I+tB)(Y_t-Y_0),v⟩ = -t⟨BY_0,v⟩`.
> Taking `v = Y_t-Y_0` and expanding the energy, we have
> `ℰ(t) - ℰ(0) - t⟨Y_0,BY_0⟩ = -⟨Y_t-Y_0,(I+tB)(Y_t-Y_0)⟩`.

Both are proved here on an arbitrary real vector space, for the quadratic function of
`QuadraticMin`: no finite dimension, no positivity and no norm are needed for them, only the
two Euler equations and the symmetry of the perturbed form. The error in the derivative is
therefore *exactly* the energy of the displacement of the minimiser, which is the form the
third display estimates.

## Main results

* `OrientedLines.Analysis.euler_sub`: the Euler equation of the difference.
* `OrientedLines.Analysis.quadratic_min_eq`: the minimum is the linear part at the minimiser.
* `OrientedLines.Analysis.quadratic_min_perturb`: the exact second display.
* `OrientedLines.Analysis.abs_quadratic_min_perturb_eq` and
  `OrientedLines.Analysis.quadratic_min_perturb_le`: its two consequences when the perturbed
  form is positive semidefinite.
-/

@[expose] public section

namespace OrientedLines.Analysis

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- **the Euler equation of the difference**: subtracting the two Euler equations leaves only
the perturbation, evaluated at the unperturbed minimiser. -/
theorem euler_sub (B P : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (L : Module.Dual ℝ W) (t : ℝ) {w₀ w₁ : W}
    (h₀ : ∀ v, B w₀ v + L v = 0) (h₁ : ∀ v, (B + t • P) w₁ v + L v = 0) (v : W) :
    (B + t • P) (w₁ - w₀) v = -(t * P w₀ v) := by
  have e₀ := h₀ v
  have e₁ := h₁ v
  have hsub : (B + t • P) (w₁ - w₀) v
      = (B + t • P) w₁ v - (B + t • P) w₀ v := by
    rw [map_sub, LinearMap.sub_apply]
  have hsplit : (B + t • P) w₀ v = B w₀ v + t * P w₀ v := by
    simp [LinearMap.add_apply, LinearMap.smul_apply]
  rw [hsub, hsplit]
  linarith

/-- the minimum value of the quadratic function is the linear part at the minimiser. -/
theorem quadratic_min_eq (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (L : Module.Dual ℝ W) {w : W}
    (h : ∀ v, B w v + L v = 0) : quadratic B L w = L w := by
  have := h w
  unfold quadratic
  linarith

/-- **the exact derivative identity**: the minimum of the perturbed quadratic function exceeds
the linear prediction by exactly the perturbed energy of the displacement of the minimiser. -/
theorem quadratic_min_perturb (B P : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (L : Module.Dual ℝ W) (t : ℝ)
    (hsymm : ∀ v w : W, (B + t • P) v w = (B + t • P) w v) {w₀ w₁ : W}
    (h₀ : ∀ v, B w₀ v + L v = 0) (h₁ : ∀ v, (B + t • P) w₁ v + L v = 0) :
    quadratic (B + t • P) L w₁ - quadratic B L w₀ - t * P w₀ w₀
      = -((B + t • P) (w₁ - w₀) (w₁ - w₀)) := by
  have hL : L w₁ - L w₀ = L (w₁ - w₀) := (map_sub L w₁ w₀).symm
  have hmin₁ : quadratic (B + t • P) L w₁ = L w₁ := quadratic_min_eq _ _ h₁
  have hmin₀ : quadratic B L w₀ = L w₀ := quadratic_min_eq _ _ h₀
  -- the linear part of the displacement is the perturbation at the perturbed minimiser
  have hkey : L (w₁ - w₀) = t * P w₀ w₁ := by
    have e := euler_sub B P L t h₀ h₁ w₁
    have hs : (B + t • P) (w₁ - w₀) w₁ = (B + t • P) w₁ (w₁ - w₀) := hsymm _ _
    have e' := h₁ (w₁ - w₀)
    rw [hs] at e
    linarith
  -- and the energy of the displacement is the perturbation against it
  have hdiff : (B + t • P) (w₁ - w₀) (w₁ - w₀) = -(t * (P w₀ w₁ - P w₀ w₀)) := by
    have e := euler_sub B P L t h₀ h₁ (w₁ - w₀)
    rw [e, map_sub]
  rw [hmin₁, hmin₀, hdiff]
  have : L w₁ - L w₀ = t * P w₀ w₁ := by rw [hL]; exact hkey
  linarith

/-- the perturbed minimum never exceeds the linear prediction, when the perturbed form is
positive semidefinite. -/
theorem quadratic_min_perturb_le (B P : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (L : Module.Dual ℝ W) (t : ℝ)
    (hsymm : ∀ v w : W, (B + t • P) v w = (B + t • P) w v)
    (hpsd : ∀ w : W, 0 ≤ (B + t • P) w w) {w₀ w₁ : W}
    (h₀ : ∀ v, B w₀ v + L v = 0) (h₁ : ∀ v, (B + t • P) w₁ v + L v = 0) :
    quadratic (B + t • P) L w₁ - quadratic B L w₀ ≤ t * P w₀ w₀ := by
  have h := quadratic_min_perturb B P L t hsymm h₀ h₁
  have := hpsd (w₁ - w₀)
  linarith

/-- the error in the derivative is exactly the perturbed energy of the displacement. -/
theorem abs_quadratic_min_perturb_eq (B P : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (L : Module.Dual ℝ W) (t : ℝ)
    (hsymm : ∀ v w : W, (B + t • P) v w = (B + t • P) w v)
    (hpsd : ∀ w : W, 0 ≤ (B + t • P) w w) {w₀ w₁ : W}
    (h₀ : ∀ v, B w₀ v + L v = 0) (h₁ : ∀ v, (B + t • P) w₁ v + L v = 0) :
    |quadratic (B + t • P) L w₁ - quadratic B L w₀ - t * P w₀ w₀|
      = (B + t • P) (w₁ - w₀) (w₁ - w₀) := by
  rw [quadratic_min_perturb B P L t hsymm h₀ h₁, abs_neg,
    abs_of_nonneg (hpsd (w₁ - w₀))]

/-! ### Differentiating in the datum -/

/-- **the derivative of a quadratic form in its argument**: the directional derivative of
`P ↦ A(P,P)` at `P` in the direction `W` is `2A(P,W)`.  This is how `(fluxder)` differentiates
the minimum with respect to the constant gradient. -/
theorem hasDerivAt_quadratic (A : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (hsymm : ∀ v w, A v w = A w v) (p w : W) :
    HasDerivAt (fun t : ℝ => A (p + t • w) (p + t • w)) (2 * A p w) 0 := by
  have key : (fun t : ℝ => A (p + t • w) (p + t • w))
      = fun t : ℝ => A p p + (2 * A p w) * t + A w w * t ^ 2 := by
    funext t
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [hsymm w p]
    ring
  rw [key]
  have d1 : HasDerivAt (fun t : ℝ => (2 * A p w) * t) (2 * A p w) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (2 * A p w)
  have d2 : HasDerivAt (fun t : ℝ => A w w * t ^ 2) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).const_mul (A w w)
  have d0 : HasDerivAt (fun t : ℝ => A p p + (2 * A p w) * t) (2 * A p w) 0 :=
    HasDerivAt.const_add (A p p) d1
  have h : HasDerivAt (fun t : ℝ => A p p + (2 * A p w) * t + A w w * t ^ 2)
      (2 * A p w + 0) 0 := HasDerivAt.add d0 d2
  simpa only [add_zero] using h

end OrientedLines.Analysis

namespace OrientedLines.Analysis
open RealInnerProductSpace ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Step 3 of Proposition 3.1: the difference of the two affine minimizers,
and the quadratic error of their energy difference. Here Yₜ-Y₀ belongs
to V, and the Euler equations hold for the full affine energies. -/
theorem response_perturbation_bounds (V : Submodule ℝ H)
    (B : H →L[ℝ] H) (hB : ‖B‖ ≤ 1) (hsym : ∀ x y, ⟪B x,y⟫ = ⟪x,B y⟫)
    (t : ℝ) (ht : |t| ≤ 1/4) (Y₀ Yₜ : H)
    (hmem : Yₜ-Y₀ ∈ V)
    (h₀ : ∀ v ∈ V, ⟪Y₀,v⟫ = 0)
    (hₜ : ∀ v ∈ V, ⟪Yₜ+t • B Yₜ,v⟫ = 0) :
    ‖Yₜ-Y₀‖ ≤ 2*|t| * ‖Y₀‖ ∧
      |⟪Yₜ+t • B Yₜ,Yₜ⟫-‖Y₀‖^2-t*⟪Y₀,B Y₀⟫| ≤ 2*t^2*‖Y₀‖^2 := by
  let d := Yₜ-Y₀
  have hY : Yₜ = Y₀+d := by dsimp [d]; abel
  have hBd (x : H) : ‖B x‖ ≤ ‖x‖ := calc
    _ ≤ ‖B‖*‖x‖ := B.le_opNorm _
    _ ≤ _ := by simpa using mul_le_mul_of_nonneg_right hB (norm_nonneg x)
  have hcs (x y : H) : |⟪B x,y⟫| ≤ ‖x‖*‖y‖ :=
    (abs_real_inner_le_norm (B x) y).trans (mul_le_mul_of_nonneg_right (hBd x) (norm_nonneg y))
  have hEuler : ⟪d+t • B d,d⟫ = -(t*⟪B Y₀,d⟫) := by
    have h := hₜ d hmem
    rw [hY,map_add,smul_add,inner_add_left,inner_add_left,inner_add_left,
      real_inner_smul_left,real_inner_smul_left,h₀ d hmem] at h
    rw [inner_add_left,real_inner_smul_left]
    linarith
  have hbound : |t*⟪B Y₀,d⟫| ≤ |t| * ‖Y₀‖*‖d‖ := by
    rw [abs_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left (hcs _ _) (abs_nonneg _)
  have hcoercive : (1-|t|)*‖d‖^2 ≤ ⟪d+t • B d,d⟫ := by
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq]
    have hh : |t*⟪B d,d⟫| ≤ |t| * ‖d‖^2 := by
      rw [abs_mul,pow_two]
      exact mul_le_mul_of_nonneg_left (hcs _ _) (abs_nonneg _)
    have := (neg_le_of_abs_le hh)
    linarith
  have hupper : ⟪d+t • B d,d⟫ ≤ |t| * ‖Y₀‖*‖d‖ := by
    rw [hEuler]
    exact (neg_le_abs _).trans hbound
  have hd : ‖d‖ ≤ 2*|t| * ‖Y₀‖ := by
    by_cases hd : ‖d‖ = 0
    · rw [hd]; positivity
    have hp : 0 < ‖d‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hd)
    have hh := hcoercive.trans hupper
    rw [pow_two,← mul_assoc] at hh
    have h := le_of_mul_le_mul_right hh hp
    have hhalf : (1/2:ℝ) ≤ 1-|t| := by linarith
    have h' := mul_le_mul_of_nonneg_right hhalf hp.le
    linarith
  have hidentity :
      ⟪Yₜ+t • B Yₜ,Yₜ⟫-‖Y₀‖^2-t*⟪Y₀,B Y₀⟫ = -⟪d+t • B d,d⟫ := by
    have he := hEuler
    rw [inner_add_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at he
    rw [hY,map_add,smul_add]
    simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_self_eq_norm_sq]
    rw [h₀ d hmem,real_inner_comm Y₀ d,h₀ d hmem,hsym Y₀ Y₀,hsym d Y₀,real_inner_comm (B Y₀) d]
    linarith
  refine ⟨hd,?_⟩
  rw [hidentity,abs_neg,abs_of_nonneg (le_trans (mul_nonneg (by linarith : 0 ≤ 1-|t|) (sq_nonneg _)) hcoercive)]
  refine hupper.trans ?_
  calc
    _ ≤ |t| * ‖Y₀‖*(2*|t| * ‖Y₀‖) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ = _ := by rw [← sq_abs t]; ring

end OrientedLines.Analysis
