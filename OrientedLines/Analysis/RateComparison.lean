module

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# Comparing two rates, and the variation at a complex rate

Lemma `ratescomp` carries the asymptotics from a large reference rate down to rate one. Two of
its steps are elementary and are proved here.

The first is the variational bound of Step 1. The complex response differs from the real one by
a variation `w` solving `ℰ_z(w,v) = -ℰ_z(Z_ρ,v)`; coercivity below and boundedness above, both
against the reference energy, bound the variation by the response:

> `ℰ_ρ(w)^{1/2} ≤ (C/c) ℰ_ρ(Z_ρ)^{1/2}`.

The second is the comparison `(ratecomp)` of Step 2. The energy at rate `ν` is the energy at
rate `ρ` with its two terms rescaled by `ν/ρ` and `ρ/ν`, so it lies between the smaller and the
larger of those multiples of it; and a minimum obeys whatever bound its form obeys.

Neither step uses the lattice: the first needs only the two inequalities and the equation for
the variation, and the second only that the two terms are nonnegative.

## Main results

* `OrientedLines.Analysis.sqrt_le_of_coercive`: the variational bound.
* `OrientedLines.Analysis.rate_form_le`: the two terms rescale by reciprocal factors.
* `OrientedLines.Analysis.min_comparison`: a minimum inherits a two-sided comparison of forms.
-/

@[expose] public section

namespace OrientedLines.Analysis

/-- **the variational bound at a complex rate**: a variation solving `B w v = -B u v` for every
`v` is no larger than `C/c` times `u`, in the reference energy that bounds `B` below and
above. -/
theorem sqrt_le_of_coercive {V : Type*} {Q : V → ℝ} {B : V → V → ℂ} {c C : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C) (hQ : ∀ x, 0 ≤ Q x)
    (hcoer : ∀ x, c * Q x ≤ (B x x).re)
    (hbound : ∀ x y, ‖B x y‖ ≤ C * Real.sqrt (Q x) * Real.sqrt (Q y))
    {u w : V} (heq : ∀ v, B w v = -B u v) :
    Real.sqrt (Q w) ≤ C / c * Real.sqrt (Q u) := by
  have hsw : 0 ≤ Real.sqrt (Q w) := Real.sqrt_nonneg _
  have hsu : 0 ≤ Real.sqrt (Q u) := Real.sqrt_nonneg _
  have hQw : Real.sqrt (Q w) ^ 2 = Q w := Real.sq_sqrt (hQ w)
  have hkey : c * Q w ≤ C * Real.sqrt (Q u) * Real.sqrt (Q w) := by
    calc c * Q w ≤ (B w w).re := hcoer w
      _ ≤ ‖B w w‖ := Complex.re_le_norm _
      _ = ‖B u w‖ := by rw [heq w, norm_neg]
      _ ≤ C * Real.sqrt (Q u) * Real.sqrt (Q w) := hbound u w
  rcases eq_or_lt_of_le hsw with hzero | hpos
  · rw [← hzero]
    positivity
  · have h' : c * Real.sqrt (Q w) * Real.sqrt (Q w)
        ≤ C * Real.sqrt (Q u) * Real.sqrt (Q w) := by
      have hre : c * Real.sqrt (Q w) * Real.sqrt (Q w) = c * Q w := by
        rw [show c * Real.sqrt (Q w) * Real.sqrt (Q w) = c * Real.sqrt (Q w) ^ 2 from by ring,
          hQw]
      rw [hre]
      exact hkey
    have hle := le_of_mul_le_mul_right h' hpos
    rw [div_mul_eq_mul_div, le_div_iff₀ hc]
    linarith

/-- **the two terms rescale by reciprocal factors**: the energy at rate `ν` lies between the
smaller and the larger of `ν/ρ` and `ρ/ν` times the energy at rate `ρ`. -/
theorem rate_form_le {a b ν ρ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hν : 0 < ν) (hρ : 0 < ρ) :
    min (ν / ρ) (ρ / ν) * (ρ * a + ρ⁻¹ * b) ≤ ν * a + ν⁻¹ * b
      ∧ ν * a + ν⁻¹ * b ≤ max (ν / ρ) (ρ / ν) * (ρ * a + ρ⁻¹ * b) := by
  have h1 : ν * a = ν / ρ * (ρ * a) := by field_simp
  have h2 : ν⁻¹ * b = ρ / ν * (ρ⁻¹ * b) := by field_simp
  have hra : 0 ≤ ρ * a := mul_nonneg hρ.le ha
  have hrb : 0 ≤ ρ⁻¹ * b := mul_nonneg (inv_nonneg.2 hρ.le) hb
  constructor
  · rw [h1, h2, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hra)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hrb)
  · rw [h1, h2, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) hra)
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hrb)

/-- **a minimum inherits a two-sided comparison of its form**, which is how `(ratecomp)` passes
from the energies to the coefficients they define. -/
theorem min_comparison {ι : Type*} {E₁ E₂ : ι → ℝ} {m M : ℝ} (hm : 0 ≤ m)
    (hlow : ∀ i, m * E₁ i ≤ E₂ i) (hhigh : ∀ i, E₂ i ≤ M * E₁ i)
    {z₁ z₂ : ι} (h₁ : ∀ i, E₁ z₁ ≤ E₁ i) (h₂ : ∀ i, E₂ z₂ ≤ E₂ i) :
    m * E₁ z₁ ≤ E₂ z₂ ∧ E₂ z₂ ≤ M * E₁ z₁ := by
  refine ⟨?_, (h₂ z₁).trans (hhigh z₁)⟩
  exact (mul_le_mul_of_nonneg_left (h₁ z₂) hm).trans (hlow z₂)

/-! ### The adapted parameter of Step 2 -/

/-- **the adapted parameter of Step 2**: for `ρ ≤ ν`, `(ratecomp)` pins the ratio between the
fixed adapted parameter `νs(ρ)/ρ` and `s(ν)` between `1` and `(ν/ρ)²`. -/
theorem ratio_bounds_of_ratecomp {ρ ν sρ sν : ℝ} (hρ : 0 < ρ) (hν : ρ ≤ ν) (hsρ : 0 < sρ)
    (hlow : ρ / ν * sρ ≤ sν) (hhigh : sν ≤ ν / ρ * sρ) :
    1 ≤ ν * sρ / (ρ * sν) ∧ ν * sρ / (ρ * sν) ≤ (ν / ρ) ^ 2 := by
  have hν0 : 0 < ν := lt_of_lt_of_le hρ hν
  have hsν : 0 < sν := lt_of_lt_of_le (by positivity) hlow
  have hden : 0 < ρ * sν := by positivity
  constructor
  · rw [le_div_iff₀ hden]
    have := mul_le_mul_of_nonneg_left hhigh hρ.le
    calc 1 * (ρ * sν) = ρ * sν := by ring
      _ ≤ ρ * (ν / ρ * sρ) := this
      _ = ν * sρ := by field_simp
  · rw [div_le_iff₀ hden]
    have hmul := mul_le_mul_of_nonneg_left hlow (by positivity : (0:ℝ) ≤ (ν / ρ) ^ 2 * ρ)
    calc ν * sρ = (ν / ρ) ^ 2 * ρ * (ρ / ν * sρ) := by field_simp
      _ ≤ (ν / ρ) ^ 2 * ρ * sν := hmul
      _ = (ν / ρ) ^ 2 * (ρ * sν) := by ring

/-- and the ratio is at most `2` once the reference rate is large enough. -/
theorem sq_ratio_le_two {ρ ν : ℝ} (hρ : Real.sqrt 2 + 1 ≤ ρ) (hν : ν ≤ ρ + 1)
    (hρν : ρ ≤ ν) : (ν / ρ) ^ 2 ≤ 2 := by
  have hs2 : (0:ℝ) < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hρ0 : (0:ℝ) < ρ := by nlinarith [hs2]
  have hle : ν / ρ ≤ Real.sqrt 2 := by
    rw [div_le_iff₀ hρ0]
    nlinarith [hs2, hs2sq, hρ, hν]
  have hnn : 0 ≤ ν / ρ := div_nonneg (by linarith) hρ0.le
  nlinarith [hle, hnn, hs2sq]

end OrientedLines.Analysis
