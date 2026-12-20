module

public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Cauchy-Schwarz for the Bochner integral

Lemma `potbounds` turns the two second-moment bounds of `(pot)` into the product bound
`(potprod)`,

`|E⟨u(c)/R, B∇ψ(d)⟩| ≤ C√(E‖u(c)/R‖² · E‖∇ψ(d)‖²)|c||d|`,

by Cauchy-Schwarz in `L²` of the probability space. Mathlib has the inequality for the lower
Lebesgue integral of `ℝ≥0∞`-valued functions; the real-valued statement for the Bochner integral
is proved here, by the classical argument that the quadratic `t ↦ ∫(f + tg)²` is nonnegative, so
its discriminant is not positive.

## Main results

* `OrientedLines.sq_le_of_quadratic_nonneg`: a nonnegative quadratic has a nonpositive
  discriminant.
* `OrientedLines.sq_integral_mul_le`: Cauchy-Schwarz for the Bochner integral.
* `OrientedLines.abs_integral_mul_le`: the same with square roots.
-/

@[expose] public section

namespace OrientedLines

open MeasureTheory

/-- **a nonnegative quadratic has a nonpositive discriminant**. -/
theorem sq_le_of_quadratic_nonneg {a b c : ℝ} (hc : 0 ≤ c)
    (h : ∀ t : ℝ, 0 ≤ a + 2 * b * t + c * t ^ 2) : b ^ 2 ≤ a * c := by
  rcases eq_or_lt_of_le hc with hzero | hpos
  · have hb : b = 0 := by
      by_contra hb
      have hval : a + 2 * b * (-(a + 1) / (2 * b)) + c * (-(a + 1) / (2 * b)) ^ 2 = -1 := by
        rw [← hzero]
        field_simp
        ring
      have hcon := h (-(a + 1) / (2 * b))
      rw [hval] at hcon
      linarith
    rw [hb, ← hzero]
    simp
  · have hcne : c ≠ 0 := ne_of_gt hpos
    have hcon := h (-b / c)
    have hval : a + 2 * b * (-b / c) + c * (-b / c) ^ 2 = a - b ^ 2 / c := by
      field_simp
      ring
    rw [hval, sub_nonneg, div_le_iff₀ hpos] at hcon
    linarith

/-- **Cauchy-Schwarz for the Bochner integral**. -/
theorem sq_integral_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable (fun ω => f ω ^ 2) μ) (hg : Integrable (fun ω => g ω ^ 2) μ)
    (hfg : Integrable (fun ω => f ω * g ω) μ) :
    (∫ ω, f ω * g ω ∂μ) ^ 2 ≤ (∫ ω, f ω ^ 2 ∂μ) * ∫ ω, g ω ^ 2 ∂μ := by
  refine sq_le_of_quadratic_nonneg (integral_nonneg fun ω => sq_nonneg _) fun t => ?_
  have hexp : (∫ ω, (f ω + t * g ω) ^ 2 ∂μ)
      = (∫ ω, f ω ^ 2 ∂μ) + 2 * (∫ ω, f ω * g ω ∂μ) * t + (∫ ω, g ω ^ 2 ∂μ) * t ^ 2 := by
    rw [show (fun ω => (f ω + t * g ω) ^ 2)
        = fun ω => f ω ^ 2 + 2 * t * (f ω * g ω) + t ^ 2 * g ω ^ 2 from by
      funext ω; ring]
    have hb2 : Integrable (fun ω => 2 * t * (f ω * g ω)) μ := hfg.const_mul (2 * t)
    have hc2 : Integrable (fun ω => t ^ 2 * g ω ^ 2) μ := hg.const_mul (t ^ 2)
    have hab : Integrable (fun ω => f ω ^ 2 + 2 * t * (f ω * g ω)) μ := hf.add hb2
    rw [integral_add hab hc2, integral_add hf hb2, integral_const_mul, integral_const_mul]
    ring
  rw [← hexp]
  exact integral_nonneg fun ω => sq_nonneg _

/-- the same bound with square roots, as `(potprod)` uses it. -/
theorem abs_integral_mul_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f g : Ω → ℝ}
    (hf : Integrable (fun ω => f ω ^ 2) μ) (hg : Integrable (fun ω => g ω ^ 2) μ)
    (hfg : Integrable (fun ω => f ω * g ω) μ) :
    |∫ ω, f ω * g ω ∂μ|
      ≤ Real.sqrt (∫ ω, f ω ^ 2 ∂μ) * Real.sqrt (∫ ω, g ω ^ 2 ∂μ) := by
  have h := sq_integral_mul_le hf hg hfg
  have hnn : (0:ℝ) ≤ ∫ ω, f ω ^ 2 ∂μ := integral_nonneg fun ω => sq_nonneg _
  have hsq := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul hnn] at hsq

/-- Cauchy-Schwarz for a measurable product dominated by the product of
square roots of two integrable nonnegative functions. -/
theorem abs_integral_le_sqrt_mul_of_abs_le {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g h : Ω → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hm : Measurable h)
    (hf0 : ∀ ω, 0 ≤ f ω) (hg0 : ∀ ω, 0 ≤ g ω)
    (hbound : ∀ ω, |h ω| ≤ Real.sqrt (f ω)*Real.sqrt (g ω)) :
    Integrable h μ ∧
      |∫ ω,h ω ∂μ| ≤ Real.sqrt (∫ ω,f ω ∂μ)*Real.sqrt (∫ ω,g ω ∂μ) := by
  have hfs : Integrable (fun ω => (Real.sqrt (f ω))^2) μ := by
    simpa only [Real.sq_sqrt (hf0 _)] using hf
  have hgs : Integrable (fun ω => (Real.sqrt (g ω))^2) μ := by
    simpa only [Real.sq_sqrt (hg0 _)] using hg
  have hfg : Integrable (fun ω => Real.sqrt (f ω)*Real.sqrt (g ω)) μ := by
    refine Integrable.mono' ((hf.add hg).const_mul (1/2))
      (hf.aemeasurable.sqrt.mul hg.aemeasurable.sqrt).aestronglyMeasurable ?_
    filter_upwards [] with ω
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))]
    have h := sq_nonneg (Real.sqrt (f ω)-Real.sqrt (g ω))
    rw [sub_sq,Real.sq_sqrt (hf0 ω),Real.sq_sqrt (hg0 ω)] at h
    change _ ≤ (1/2)*(f ω+g ω)
    linarith
  have hi : Integrable h μ := Integrable.mono' hfg hm.aestronglyMeasurable (Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs]; exact hbound ω)
  refine ⟨hi,(abs_integral_le_integral_abs).trans ?_⟩
  refine (integral_mono hi.abs hfg hbound).trans ?_
  have hc := abs_integral_mul_le hfs hgs hfg
  simp only [Real.sq_sqrt (hf0 _),Real.sq_sqrt (hg0 _)] at hc
  exact (le_abs_self _).trans hc

end OrientedLines
