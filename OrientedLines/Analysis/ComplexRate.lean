module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import OrientedLines.Analysis.LoomisWhitney

/-!
# Coercivity and boundedness of the complex rate form

Step 1 of Lemma 4.11 continues the finite-cell form to complex rates,

`E_z((F,γ),(F',γ')) = z⟨F, F̄'⟩ + z⁻¹⟨γ - κF, γ̄' - κF'⟩`,

and the whole continuation rests on one observation: *on any fixed compact subset of the right
half-plane, `Re z` and `Re(z⁻¹)` are positive and bounded below*, so that

`Re E_z(Z,Z) ≥ c E_ρ(Z)`,  `|E_z(Z,W)| ≤ C E_ρ(Z)^{1/2} E_ρ(W)^{1/2}`.

Both inequalities compare one two-term expression with another, and this file proves them in
that form, together with the half-plane fact itself.

## Main results

* `OrientedLines.Analysis.inv_re_pos`: `Re(z⁻¹) > 0` on the right half-plane.
* `OrientedLines.Analysis.min_mul_two_term_le`: the coercivity comparison.
* `OrientedLines.Analysis.two_term_le_sqrt_mul_sqrt`: Cauchy–Schwarz on two terms.
* `OrientedLines.Analysis.two_term_le_max_mul`: the boundedness comparison.
-/

@[expose] public section

namespace OrientedLines.Analysis

/-- **the right half-plane is preserved by inversion**: this is what makes both terms of the
complex rate form coercive. -/
theorem inv_re_pos {z : ℂ} (hz : 0 < z.re) : 0 < (z⁻¹).re := by
  have hne : z ≠ 0 := fun h => by simp [h] at hz
  rw [Complex.inv_re]
  exact div_pos hz (Complex.normSq_pos.2 hne)

/-- **the coercivity comparison**: a two-term expression with positive coefficients dominates
the reference one by the smaller of the two ratios. -/
theorem min_mul_two_term_le {a b r u v : ℝ} (hr : 0 < r) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    min (a / r) (r * b) * (r * u + v / r) ≤ a * u + b * v := by
  set m := min (a / r) (r * b) with hm
  have hmr : m * r ≤ a := (le_div_iff₀ hr).1 (min_le_left _ _)
  have hdiv : m / r ≤ b := by
    rw [div_le_iff₀ hr]
    have := min_le_right (a / r) (r * b)
    linarith [this]
  have h1 : m * (r * u) ≤ a * u := by nlinarith [hu, hmr]
  have h2 : m * (v / r) ≤ b * v := by
    have heq : m * (v / r) = m / r * v := by field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_right hdiv hv
  calc m * (r * u + v / r) = m * (r * u) + m * (v / r) := by ring
    _ ≤ a * u + b * v := add_le_add h1 h2

/-- **Cauchy–Schwarz on two terms**, which is what turns the boundedness of each term into a
bound by the geometric mean of the two reference energies. -/
theorem two_term_le_sqrt_mul_sqrt (x₁ x₂ y₁ y₂ : ℝ) (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂)
    (hy₁ : 0 ≤ y₁) (hy₂ : 0 ≤ y₂) :
    x₁ * y₁ + x₂ * y₂ ≤ Real.sqrt (x₁ ^ 2 + x₂ ^ 2) * Real.sqrt (y₁ ^ 2 + y₂ ^ 2) := by
  have hsq : (x₁ * y₁ + x₂ * y₂) ^ 2 ≤ (x₁ ^ 2 + x₂ ^ 2) * (y₁ ^ 2 + y₂ ^ 2) := by
    nlinarith [sq_nonneg (x₁ * y₂ - x₂ * y₁)]
  have hroot : Real.sqrt ((x₁ * y₁ + x₂ * y₂) ^ 2)
      ≤ Real.sqrt ((x₁ ^ 2 + x₂ ^ 2) * (y₁ ^ 2 + y₂ ^ 2)) := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_mul (by positivity)] at hroot

/-- **the boundedness comparison**: a two-term expression with positive coefficients is
dominated by the reference one times the larger of the two ratios. -/
theorem two_term_le_max_mul {a b r u v : ℝ} (hr : 0 < r)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    a * u + b * v ≤ max (a / r) (r * b) * (r * u + v / r) := by
  set M := max (a / r) (r * b) with hM
  have hMr : a ≤ M * r := (div_le_iff₀ hr).1 (le_max_left _ _)
  have hdiv : b ≤ M / r := by
    rw [le_div_iff₀ hr]
    have := le_max_right (a / r) (r * b)
    linarith [this]
  have h1 : a * u ≤ M * (r * u) := by nlinarith [hu, hMr]
  have h2 : b * v ≤ M * (v / r) := by
    have heq : M * (v / r) = M / r * v := by field_simp
    rw [heq]
    exact mul_le_mul_of_nonneg_right hdiv hv
  calc a * u + b * v ≤ M * (r * u) + M * (v / r) := add_le_add h1 h2
    _ = M * (r * u + v / r) := by ring

end OrientedLines.Analysis
