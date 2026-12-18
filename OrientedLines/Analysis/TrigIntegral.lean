module

public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# The elementary integral of a trigonometric quadratic

Lemma `reference` evaluates two integrals over a period by "differentiating the elementary
integral of its reciprocal". That elementary integral is

`∫₀^{2π} dt / (a cos²t + b sin²t) = 2π / √(ab)`,  `a, b > 0`,

and it is proved here. The route is the Poisson integral formula, which Mathlib has: the average
of the Poisson kernel of the unit disc over the circle is `1`, which says

`∫₀^{2π} dθ / (1 - 2r cos θ + r²) = 2π / (1 - r²)`,  `|r| < 1`.

Every quadratic `A + B cos θ` with `A > |B|` is a positive multiple of one of those, with
`r = -B/(A + √(A²-B²))`, and `a cos²t + b sin²t` becomes one after doubling the angle.

## Main results

* `OrientedLines.integral_inv_one_sub_two_mul_cos`: the Poisson case.
* `OrientedLines.integral_inv_add_mul_cos`: the general linear-in-`cos` case.
* `OrientedLines.integral_inv_trig_quadratic`: the integral the manuscript calls elementary.
-/

@[expose] public section

namespace OrientedLines

open Real Complex intervalIntegral MeasureTheory Metric

theorem norm_circleMap_sub_sq (r θ : ℝ) :
    ‖circleMap 0 1 θ - (r : ℂ)‖ ^ 2 = 1 - 2 * r * Real.cos θ + r ^ 2 := by
  have h1 : circleMap 0 1 θ - (r : ℂ)
      = Complex.ofReal (Real.cos θ - r) + Complex.ofReal (Real.sin θ) * Complex.I := by
    rw [circleMap, Complex.exp_mul_I]
    push_cast
    simp [Complex.ext_iff]
  rw [h1, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- **the Poisson case**: the average of the Poisson kernel of the unit disc over the circle
is one. -/
theorem integral_inv_one_sub_two_mul_cos {r : ℝ} (hr : |r| < 1) :
    ∫ θ in (0:ℝ)..(2 * π), (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2) = 2 * π := by
  have hw : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact hr
  have hf : DiffContOnCl ℂ (fun _ : ℂ => (1 : ℂ)) (ball (0:ℂ) 1) :=
    ⟨differentiableOn_const _, continuousOn_const⟩
  have hpi : (2:ℝ) * π ≠ 0 := by positivity
  have h := hf.circleAverage_poissonKernel_smul' hw
  rw [Real.circleAverage_def] at h
  simp only [sub_zero] at h
  have hpt : (fun θ : ℝ =>
      ((‖circleMap 0 1 θ‖ ^ 2 - ‖(r : ℂ)‖ ^ 2) / ‖circleMap 0 1 θ - (r : ℂ)‖ ^ 2) • (1 : ℂ))
      = fun θ : ℝ => ((1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2) : ℝ) • (1 : ℂ) := by
    funext θ
    congr 1
    rw [norm_circleMap_sub_sq r θ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp
  rw [hpt, intervalIntegral.integral_smul_const, smul_smul, Complex.real_smul, mul_one,
    Complex.ofReal_eq_one] at h
  field_simp at h
  linarith

theorem integral_inv_poisson {r : ℝ} (hr : |r| < 1) :
    ∫ θ in (0:ℝ)..(2 * π), (1 - 2 * r * Real.cos θ + r ^ 2)⁻¹ = 2 * π / (1 - r ^ 2) := by
  have hr' := abs_lt.1 hr
  have hne : (1:ℝ) - r ^ 2 ≠ 0 := by nlinarith [hr'.1, hr'.2]
  have h := integral_inv_one_sub_two_mul_cos hr
  have hc : (∫ θ in (0:ℝ)..(2 * π), (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2))
      = (1 - r ^ 2) * ∫ θ in (0:ℝ)..(2 * π), (1 - 2 * r * Real.cos θ + r ^ 2)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ => by rw [div_eq_mul_inv]
  rw [hc] at h
  rw [eq_div_iff hne]
  linarith [h]

/-- **the general linear case**: every `A + B cos θ` with `A > |B|` is a positive multiple of a
Poisson denominator. -/
theorem integral_inv_add_mul_cos {A B : ℝ} (hAB : |B| < A) :
    ∫ θ in (0:ℝ)..(2 * π), (A + B * Real.cos θ)⁻¹
      = 2 * π / Real.sqrt (A ^ 2 - B ^ 2) := by
  have hA : 0 < A := lt_of_le_of_lt (abs_nonneg B) hAB
  have hsq : 0 < A ^ 2 - B ^ 2 := by nlinarith [abs_nonneg B, sq_abs B, hAB]
  set D : ℝ := Real.sqrt (A ^ 2 - B ^ 2) with hDdef
  have hDpos : 0 < D := Real.sqrt_pos.2 hsq
  have hD2 : D ^ 2 = A ^ 2 - B ^ 2 := Real.sq_sqrt hsq.le
  have hAD : 0 < A + D := by linarith
  set r : ℝ := -B / (A + D) with hrdef
  set c : ℝ := (A + D) / 2 with hcdef
  have hcpos : 0 < c := by rw [hcdef]; linarith
  have hrabs : |r| < 1 := by
    rw [hrdef, abs_div, abs_neg, abs_of_pos hAD, div_lt_one hAD]
    linarith
  have hone : 1 + r ^ 2 = 2 * A / (A + D) := by
    rw [hrdef]
    field_simp
    nlinarith [hD2]
  have hone' : 1 - r ^ 2 = 2 * D / (A + D) := by
    rw [hrdef]
    field_simp
    nlinarith [hD2]
  have hcone : c * (1 + r ^ 2) = A := by
    rw [hcdef, hone]
    field_simp
  have hcr : -2 * (c * r) = B := by
    rw [hcdef, hrdef]
    field_simp
  have hcone' : c * (1 - r ^ 2) = D := by
    rw [hcdef, hone']
    field_simp
  have hpoint : ∀ θ : ℝ, A + B * Real.cos θ = c * (1 - 2 * r * Real.cos θ + r ^ 2) := by
    intro θ
    rw [show c * (1 - 2 * r * Real.cos θ + r ^ 2)
        = c * (1 + r ^ 2) + (-2 * (c * r)) * Real.cos θ from by ring, hcone, hcr]
  have hint : (∫ θ in (0:ℝ)..(2 * π), (A + B * Real.cos θ)⁻¹)
      = c⁻¹ * ∫ θ in (0:ℝ)..(2 * π), (1 - 2 * r * Real.cos θ + r ^ 2)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [hpoint θ, mul_inv]
  rw [hint, integral_inv_poisson hrabs, ← hcone']
  field_simp

/-- **the integral the manuscript calls elementary**: doubling the angle turns
`a cos²t + b sin²t` into a quadratic linear in the cosine, and the period halves. -/
theorem integral_inv_trig_quadratic {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in (0:ℝ)..(2 * π), (a * Real.cos t ^ 2 + b * Real.sin t ^ 2)⁻¹
      = 2 * π / Real.sqrt (a * b) := by
  set A : ℝ := (a + b) / 2 with hAdef
  set B : ℝ := (a - b) / 2 with hBdef
  have hAB : |B| < A := by
    rw [hBdef, hAdef, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), div_lt_div_iff_of_pos_right
      (by norm_num : (0:ℝ) < 2)]
    rcases abs_cases (a - b) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  have hApos : 0 < A := lt_of_le_of_lt (abs_nonneg B) hAB
  set g : ℝ → ℝ := fun s => (A + B * Real.cos s)⁻¹ with hgdef
  have hden : ∀ s : ℝ, 0 < A + B * Real.cos s := by
    intro s
    have h1 := Real.neg_one_le_cos s
    have h2 := Real.cos_le_one s
    rcases abs_cases B with ⟨hB, _⟩ | ⟨hB, _⟩
    · nlinarith [abs_lt.1 hAB]
    · nlinarith [abs_lt.1 hAB]
  have hcont : Continuous g := by
    rw [hgdef]
    exact (continuous_const.add (continuous_const.mul Real.continuous_cos)).inv₀
      fun s => ne_of_gt (hden s)
  have hper : Function.Periodic g (2 * π) := by
    intro s
    rw [hgdef]
    simp only []
    rw [Real.cos_add_two_pi]
  -- the integrand is the doubled-angle quadratic
  have hpoint : ∀ t : ℝ, (a * Real.cos t ^ 2 + b * Real.sin t ^ 2)⁻¹ = g (2 * t) := by
    intro t
    rw [hgdef]
    congr 1
    rw [Real.cos_two_mul', hAdef, hBdef]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hstep1 : (∫ t in (0:ℝ)..(2 * π), (a * Real.cos t ^ 2 + b * Real.sin t ^ 2)⁻¹)
      = ∫ t in (0:ℝ)..(2 * π), g (2 * t) :=
    intervalIntegral.integral_congr fun t _ => hpoint t
  have hstep2 : (∫ t in (0:ℝ)..(2 * π), g (2 * t))
      = (2:ℝ)⁻¹ • ∫ s in (2 * (0:ℝ))..(2 * (2 * π)), g s :=
    intervalIntegral.integral_comp_mul_left g (by norm_num)
  have hsplit : (∫ s in (2 * (0:ℝ))..(2 * (2 * π)), g s)
      = 2 * ∫ s in (0:ℝ)..(2 * π), g s := by
    have h0 : (2 * (0:ℝ)) = 0 := by ring
    have h4 : (2 * (2 * π)) = 2 * π + 2 * π := by ring
    rw [h0, h4]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (2 * π)) (hcont.intervalIntegrable (2 * π) (2 * π + 2 * π))]
    have htail : (∫ s in (2 * π)..(2 * π + 2 * π), g s) = ∫ s in (0:ℝ)..(2 * π), g s := by
      have := hper.intervalIntegral_add_eq (2 * π) 0
      rw [zero_add] at this
      exact this
    rw [htail]
    ring
  have hval : (∫ s in (0:ℝ)..(2 * π), g s) = 2 * π / Real.sqrt (A ^ 2 - B ^ 2) :=
    integral_inv_add_mul_cos hAB
  have hab : A ^ 2 - B ^ 2 = a * b := by rw [hAdef, hBdef]; ring
  rw [hstep1, hstep2, hsplit, hval, hab, smul_eq_mul]
  field_simp

end OrientedLines
