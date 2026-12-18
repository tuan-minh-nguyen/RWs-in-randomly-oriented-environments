module

public import OrientedLines.Analysis.QuadraticMin
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add

/-!
# Perturbing a quadratic minimum

Step 3 of Proposition 5.1 reaches the quadratic response quantities by differentiating the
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
