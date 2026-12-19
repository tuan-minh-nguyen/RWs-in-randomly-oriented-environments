module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Complex.Trigonometric

/-!
# The transverse symbol of `(onevar)`

In the one-variable model of Section 6.3 the transverse part of the generator has symbol
`λ(ξ) = (1 - cos ξ₂) + (1 - cos ξ₃)`, and the middle estimate of `(onevar)`,

`E|∇u_R|² = (2/π) log R + O(1)`,

is obtained by replacing `λ` by `|ξ|²/2` near zero and integrating the reciprocal over the
annulus `|ξ| > R⁻¹`. This file proves the elementary ingredients of that replacement:

* the two-sided bound `(2/π²)|ξ|² ≤ λ(ξ) ≤ |ξ|²/2` on `|ξⱼ| ≤ π`, so the reciprocal symbol is
  comparable to `2|ξ|⁻²` with explicit constants;
* the quartic remainder `|λ(ξ) - |ξ|²/2| ≤ (5/96)(ξ₂⁴ + ξ₃⁴)` of the replacement itself;
* the radial integral `∫_ε^δ r⁻²·r dr = log(δ/ε)` behind the logarithmic divergence; and
* the arithmetic `(2π)⁻²·4·2π = 2/π` that produces the stated constant.

## Main results

* `OrientedLines.Analysis.transverseSymbol`: the symbol `λ`.
* `OrientedLines.Analysis.transverseSymbol_le` and `le_transverseSymbol`: the two-sided bound.
* `OrientedLines.Analysis.abs_transverseSymbol_sub_le`: the remainder of the replacement.
* `OrientedLines.Analysis.radial_integral`: the logarithmic radial integral.
* `OrientedLines.Analysis.onevar_constant`: the constant `2/π`.
-/

@[expose] public section

namespace OrientedLines.Analysis

open Real

/-- the transverse symbol `λ(ξ) = (1 - cos ξ₂) + (1 - cos ξ₃)` of `(onevar)`. -/
noncomputable def transverseSymbol (a b : ℝ) : ℝ := (1 - Real.cos a) + (1 - Real.cos b)

theorem transverseSymbol_nonneg (a b : ℝ) : 0 ≤ transverseSymbol a b := by
  have ha := Real.cos_le_one a
  have hb := Real.cos_le_one b
  simp only [transverseSymbol]
  linarith

/-- **the symbol is at most the quadratic one**: `λ(ξ) ≤ |ξ|²/2`. -/
theorem transverseSymbol_le (a b : ℝ) : transverseSymbol a b ≤ (a ^ 2 + b ^ 2) / 2 := by
  have ha := Real.one_sub_sq_div_two_le_cos (x := a)
  have hb := Real.one_sub_sq_div_two_le_cos (x := b)
  simp only [transverseSymbol]
  linarith

/-- **the symbol is at least a fixed multiple of the quadratic one** on the torus: by Jordan's
inequality `(2/π²)|ξ|² ≤ λ(ξ)` whenever `|ξⱼ| ≤ π`. -/
theorem le_transverseSymbol {a b : ℝ} (ha : |a| ≤ π) (hb : |b| ≤ π) :
    2 / π ^ 2 * (a ^ 2 + b ^ 2) ≤ transverseSymbol a b := by
  have h1 := Real.cos_le_one_sub_mul_cos_sq ha
  have h2 := Real.cos_le_one_sub_mul_cos_sq hb
  simp only [transverseSymbol]
  linarith

/-- the symbol is strictly positive away from the origin of the torus. -/
theorem transverseSymbol_pos {a b : ℝ} (ha : |a| ≤ π) (hb : |b| ≤ π)
    (hpos : 0 < a ^ 2 + b ^ 2) : 0 < transverseSymbol a b :=
  lt_of_lt_of_le (by positivity) (le_transverseSymbol ha hb)

/-- **the reciprocal symbol is comparable to `2|ξ|⁻²`**, with the constant `π²/2` on the right. -/
theorem inv_transverseSymbol_le {a b : ℝ} (ha : |a| ≤ π) (hb : |b| ≤ π)
    (hpos : 0 < a ^ 2 + b ^ 2) :
    (transverseSymbol a b)⁻¹ ≤ π ^ 2 / 2 * (a ^ 2 + b ^ 2)⁻¹ := by
  have hS := transverseSymbol_pos ha hb hpos
  have hlow := le_transverseSymbol ha hb
  have hmul : 2 * (a ^ 2 + b ^ 2) ≤ π ^ 2 * transverseSymbol a b := by
    have h := mul_le_mul_of_nonneg_left hlow (sq_nonneg π)
    have hid : π ^ 2 * (2 / π ^ 2 * (a ^ 2 + b ^ 2)) = 2 * (a ^ 2 + b ^ 2) := by
      have : π ≠ 0 := ne_of_gt Real.pi_pos
      field_simp
    rwa [hid] at h
  rw [← sub_nonneg]
  have heq : π ^ 2 / 2 * (a ^ 2 + b ^ 2)⁻¹ - (transverseSymbol a b)⁻¹
      = (π ^ 2 * transverseSymbol a b - 2 * (a ^ 2 + b ^ 2))
        / (2 * (a ^ 2 + b ^ 2) * transverseSymbol a b) := by
    field_simp
  rw [heq]
  exact div_nonneg (by linarith) (by positivity)

/-- and on the other side: `2|ξ|⁻² ≤ λ(ξ)⁻¹`. -/
theorem le_inv_transverseSymbol {a b : ℝ} (ha : |a| ≤ π) (hb : |b| ≤ π)
    (hpos : 0 < a ^ 2 + b ^ 2) :
    2 * (a ^ 2 + b ^ 2)⁻¹ ≤ (transverseSymbol a b)⁻¹ := by
  have hS := transverseSymbol_pos ha hb hpos
  have hup := transverseSymbol_le a b
  rw [← sub_nonneg]
  have heq : (transverseSymbol a b)⁻¹ - 2 * (a ^ 2 + b ^ 2)⁻¹
      = ((a ^ 2 + b ^ 2) - 2 * transverseSymbol a b)
        / ((a ^ 2 + b ^ 2) * transverseSymbol a b) := by
    field_simp
  rw [heq]
  exact div_nonneg (by linarith) (by positivity)

/-- **the remainder of the replacement**: `λ(ξ)` differs from `|ξ|²/2` by at most a quartic. -/
theorem abs_transverseSymbol_sub_le {a b : ℝ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) :
    |transverseSymbol a b - (a ^ 2 + b ^ 2) / 2| ≤ (|a| ^ 4 + |b| ^ 4) * (5 / 96) := by
  have h1 := Real.cos_bound ha
  have h2 := Real.cos_bound hb
  have hsplit : transverseSymbol a b - (a ^ 2 + b ^ 2) / 2
      = -(Real.cos a - (1 - a ^ 2 / 2)) + -(Real.cos b - (1 - b ^ 2 / 2)) := by
    simp only [transverseSymbol]; ring
  rw [hsplit]
  refine (abs_add_le _ _).trans ?_
  rw [abs_neg, abs_neg]
  linarith

/-- The reciprocal symbol differs from its quadratic approximation by a bounded
quantity on the punctured fundamental square. This controls the bounded remainder
in the middle estimate of (onevar), uniformly in the Fourier cut-off. -/
theorem inv_transverseSymbol_sub_le {a b : ℝ} (ha : |a| ≤ π) (hb : |b| ≤ π)
    (hpos : 0 < a ^ 2 + b ^ 2) :
    0 ≤ (transverseSymbol a b)⁻¹ - 2 * (a ^ 2 + b ^ 2)⁻¹ ∧
      (transverseSymbol a b)⁻¹ - 2 * (a ^ 2 + b ^ 2)⁻¹ ≤ π ^ 2 / 2 := by
  have hS := transverseSymbol_pos ha hb hpos
  have hπ := Real.pi_pos
  constructor
  · exact sub_nonneg.mpr (le_inv_transverseSymbol ha hb hpos)
  by_cases hab : |a| ≤ 1 ∧ |b| ≤ 1
  · have hdiff := abs_transverseSymbol_sub_le hab.1 hab.2
    have hquart : |a| ^ 4 + |b| ^ 4 ≤ (a ^ 2 + b ^ 2) ^ 2 := by
      rw [show |a| ^ 4 = a ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)], show |b| ^ 4 = b ^ 4 by rw [← abs_pow, abs_of_nonneg (by positivity)]]
      nlinarith [sq_nonneg (a * b)]
    have hnum : (a ^ 2 + b ^ 2) - 2 * transverseSymbol a b ≤
        (5 / 48 : ℝ) * (a ^ 2 + b ^ 2) ^ 2 := by
      have hh := (neg_abs_le (transverseSymbol a b - (a ^ 2 + b ^ 2) / 2))
      linarith
    have hden : 2 / π ^ 2 * (a ^ 2 + b ^ 2) ^ 2 ≤
        (a ^ 2 + b ^ 2) * transverseSymbol a b := by
      have h := mul_le_mul_of_nonneg_left (le_transverseSymbol ha hb) hpos.le
      calc 2 / π ^ 2 * (a ^ 2 + b ^ 2) ^ 2 =
          (a ^ 2 + b ^ 2) * (2 / π ^ 2 * (a ^ 2 + b ^ 2)) := by ring
        _ ≤ _ := h
    have hden' : (a ^ 2 + b ^ 2) ^ 2 ≤
        (π ^ 2 / 2) * ((a ^ 2 + b ^ 2) * transverseSymbol a b) := by
      have h := mul_le_mul_of_nonneg_left hden (by positivity : 0 ≤ π ^ 2 / 2)
      calc (a ^ 2 + b ^ 2) ^ 2 =
          (π ^ 2 / 2) * (2 / π ^ 2 * (a ^ 2 + b ^ 2) ^ 2) := by field_simp
        _ ≤ _ := h
    have hid : (transverseSymbol a b)⁻¹ - 2 * (a ^ 2 + b ^ 2)⁻¹ =
        ((a ^ 2 + b ^ 2) - 2 * transverseSymbol a b) /
          ((a ^ 2 + b ^ 2) * transverseSymbol a b) := by
      field_simp
    rw [hid, div_le_iff₀ (mul_pos hpos hS)]
    nlinarith [sq_nonneg (a ^ 2 + b ^ 2)]
  · push Not at hab
    have hr : 1 ≤ a ^ 2 + b ^ 2 := by
      by_cases h : |a| ≤ 1
      · have hb' := hab h
        nlinarith [sq_abs b, sq_nonneg a, abs_nonneg b]
      · have ha' : 1 < |a| := lt_of_not_ge h
        nlinarith [sq_abs a, sq_nonneg b, abs_nonneg a]
    have hi : (a ^ 2 + b ^ 2)⁻¹ ≤ 1 := by
      simpa using inv_anti₀ (by norm_num : (0:ℝ) < 1) hr
    have h := mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ π ^ 2 / 2)
    have hh := inv_transverseSymbol_le ha hb hpos
    have hn : 0 ≤ 2 * (a ^ 2 + b ^ 2)⁻¹ := by positivity
    linarith

/-! ### The logarithmic radial integral -/

/-- **the radial integral**: `∫_ε^δ r⁻² · r dr = log(δ/ε)`, the logarithmic divergence that
produces `log R` in `(onevar)` once the angular integration contributes `2π`. -/
theorem radial_integral {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∫ r in ε..δ, (1 / r ^ 2) * r = Real.log (δ / ε) := by
  have hcongr : Set.EqOn (fun r : ℝ => (1 / r ^ 2) * r) (fun r : ℝ => 1 / r)
      (Set.uIcc ε δ) := by
    intro r hr
    have hr0 : 0 < r := by
      rcases Set.mem_uIcc.1 hr with ⟨h1, _⟩ | ⟨h1, _⟩ <;> linarith
    field_simp
  rw [intervalIntegral.integral_congr hcongr, integral_one_div_of_pos hε hδ]

/-- **the constant of `(onevar)`**: the normalisation `(2π)⁻²`, the factor `4` of the symbol
and the angular factor `2π` combine to `2/π`. -/
theorem onevar_constant : ((2 * π) ^ 2)⁻¹ * 4 * (2 * π) = 2 / π := by
  have hπ : (0:ℝ) < π := Real.pi_pos
  field_simp
  ring

end OrientedLines.Analysis
