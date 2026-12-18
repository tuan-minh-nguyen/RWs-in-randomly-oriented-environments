module

public import Mathlib.Probability.Moments.Variance
public import OrientedLines.Analysis.TaylorBound

/-!
# The replacement estimate `(ibp)`

Step 2 of Proposition 3.1 interpolates between the fine variables and a Gaussian vector of
the same covariance, and the estimate that drives the interpolation is `(ibp)`: for a
variable `ξ` supported in `[-1,1]` whose odd moments vanish, and a function `a` with three
derivatives,

`|𝐄[ξ a(ξ)] - 𝐄[ξ²] 𝐄[a'(ξ)]| ≤ (2/3) 𝐄[ξ⁴] ‖a'''‖_∞`.

The manuscript states it for a symmetric `ξ`, which is what makes the first and third
moments vanish; those two vanishings are all the proof uses, so they are the hypotheses
taken here. The proof is the manuscript's: expand `a` to third order and `a'` to first
order about the origin, so that the two main terms cancel against `𝐄[ξ²] a'(0)`, and bound
the two Taylor errors by `𝐄[ξ⁴]/6` and `𝐄[ξ²]²/2`; the bound `(𝐄[ξ²])² ≤ 𝐄[ξ⁴]`, which is
the nonnegativity of the variance of `ξ²`, combines them into `(2/3) 𝐄[ξ⁴]`.

## Main results

* `OrientedLines.sq_integral_sq_le_integral_pow_four`: `(𝐄[ξ²])² ≤ 𝐄[ξ⁴]`.
* `OrientedLines.abs_integral_mul_sub_le`: the estimate `(ibp)`.
-/

public section

open MeasureTheory ProbabilityTheory Set

namespace OrientedLines

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- a function continuous on `[-1,1]` is integrable against a variable supported there: it is
bounded on the interval, and measurable along the variable through the restriction. -/
theorem integrable_comp_of_abs_le {ξ : Ω → ℝ} (hξ : Measurable ξ) (hb : ∀ ω, |ξ ω| ≤ 1)
    {F : ℝ → ℝ} (hF : ContinuousOn F (Icc (-1:ℝ) 1)) :
    Integrable (fun ω => F (ξ ω)) μ := by
  obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn hF
  have hr : Continuous ((Icc (-1:ℝ) 1).domRestrict F) :=
    continuousOn_iff_continuous_domRestrict.1 hF
  have hcod : Measurable fun ω => (⟨ξ ω, abs_le.1 (hb ω)⟩ : Icc (-1:ℝ) 1) := hξ.subtype_mk
  exact Integrable.of_bound ((hr.measurable.comp hcod).aestronglyMeasurable) C
    (Filter.Eventually.of_forall fun ω => hC _ (abs_le.1 (hb ω)))

/-- the square of the second moment is at most the fourth moment: the nonnegativity of the
variance of `ξ²`. -/
theorem sq_integral_sq_le_integral_pow_four {ξ : Ω → ℝ} (hξ : Measurable ξ)
    (hb : ∀ ω, |ξ ω| ≤ 1) :
    (∫ ω, ξ ω ^ 2 ∂μ) ^ 2 ≤ ∫ ω, ξ ω ^ 4 ∂μ := by
  have hmem : MemLp (fun ω => ξ ω ^ 2) 2 μ := by
    obtain ⟨C, hC⟩ := (isCompact_Icc (a := (-1:ℝ)) (b := 1)).exists_bound_of_continuousOn
      (f := fun x : ℝ => x ^ 2) (continuous_pow 2).continuousOn
    exact MemLp.of_bound (((continuous_pow 2).measurable.comp hξ).aestronglyMeasurable) C
      (Filter.Eventually.of_forall fun ω => hC _ (abs_le.1 (hb ω)))
  have hv := variance_nonneg (fun ω => ξ ω ^ 2) μ
  rw [variance_eq_sub hmem] at hv
  simp only [Pi.pow_apply] at hv
  have hfour : ∫ ω, (ξ ω ^ 2) ^ 2 ∂μ = ∫ ω, ξ ω ^ 4 ∂μ := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    ring
  rw [hfour] at hv
  linarith

/-- **the replacement estimate `(ibp)`**. -/
theorem abs_integral_mul_sub_le {ξ : Ω → ℝ} (hξ : Measurable ξ) (hb : ∀ ω, |ξ ω| ≤ 1)
    (hodd1 : ∫ ω, ξ ω ∂μ = 0) (hodd3 : ∫ ω, ξ ω ^ 3 ∂μ = 0)
    {a a₁ a₂ a₃ : ℝ → ℝ} {M : ℝ}
    (h1 : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt a (a₁ x) x)
    (h2 : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt a₁ (a₂ x) x)
    (h3 : ∀ x ∈ Icc (-1:ℝ) 1, HasDerivAt a₂ (a₃ x) x)
    (hM : ∀ x ∈ Icc (-1:ℝ) 1, |a₃ x| ≤ M) :
    |(∫ ω, ξ ω * a (ξ ω) ∂μ) - (∫ ω, ξ ω ^ 2 ∂μ) * ∫ ω, a₁ (ξ ω) ∂μ|
      ≤ 2 / 3 * (∫ ω, ξ ω ^ 4 ∂μ) * M := by
  have hM0 : 0 ≤ M := le_trans (abs_nonneg _) (hM 0 (by norm_num))
  have hmem : ∀ ω, ξ ω ∈ Icc (-1:ℝ) 1 := fun ω => abs_le.1 (hb ω)
  have hca : ContinuousOn a (Icc (-1:ℝ) 1) :=
    fun x hx => ((h1 x hx).differentiableAt.continuousAt).continuousWithinAt
  have hca1 : ContinuousOn a₁ (Icc (-1:ℝ) 1) :=
    fun x hx => ((h2 x hx).differentiableAt.continuousAt).continuousWithinAt
  set T : ℝ → ℝ := fun x => a 0 + a₁ 0 * x + a₂ 0 * x ^ 2 / 2 with hT
  set R : ℝ → ℝ := fun x => a x - T x with hR
  set R₁ : ℝ → ℝ := fun x => a₁ x - (a₁ 0 + a₂ 0 * x) with hR₁
  have hcR : ContinuousOn R (Icc (-1:ℝ) 1) := by
    rw [hR, hT]
    exact hca.sub (Continuous.continuousOn (by fun_prop))
  have hcR₁ : ContinuousOn R₁ (Icc (-1:ℝ) 1) := by
    rw [hR₁]
    exact hca1.sub (Continuous.continuousOn (by fun_prop))
  have hTay : ∀ x ∈ Icc (-1:ℝ) 1, |R x| ≤ M * |x| ^ 3 / 6 := abs_sub_taylor_le h1 h2 h3 hM
  have hTay₁ : ∀ x ∈ Icc (-1:ℝ) 1, |R₁ x| ≤ M * x ^ 2 / 2 := abs_sub_taylor_one_le h2 h3 hM
  -- integrability of every integrand in play
  have iξ : Integrable (fun ω => ξ ω) μ :=
    integrable_comp_of_abs_le hξ hb continuous_id.continuousOn
  have iξ2 : Integrable (fun ω => ξ ω ^ 2) μ :=
    integrable_comp_of_abs_le hξ hb (continuous_pow 2).continuousOn
  have iξ3 : Integrable (fun ω => ξ ω ^ 3) μ :=
    integrable_comp_of_abs_le hξ hb (continuous_pow 3).continuousOn
  have iξ4 : Integrable (fun ω => ξ ω ^ 4) μ :=
    integrable_comp_of_abs_le hξ hb (continuous_pow 4).continuousOn
  have iR : Integrable (fun ω => ξ ω * R (ξ ω)) μ :=
    integrable_comp_of_abs_le (F := fun x => x * R x) hξ hb
      (continuousOn_id.mul hcR)
  have iR₁ : Integrable (fun ω => R₁ (ξ ω)) μ := integrable_comp_of_abs_le hξ hb hcR₁
  have ia : Integrable (fun ω => ξ ω * a (ξ ω)) μ :=
    integrable_comp_of_abs_le (F := fun x => x * a x) hξ hb
      (continuousOn_id.mul hca)
  have ia1 : Integrable (fun ω => a₁ (ξ ω)) μ := integrable_comp_of_abs_le hξ hb hca1
  -- the first expansion
  have hsplit : (∫ ω, ξ ω * a (ξ ω) ∂μ)
      = a₁ 0 * (∫ ω, ξ ω ^ 2 ∂μ) + ∫ ω, ξ ω * R (ξ ω) ∂μ := by
    have hpt : ∀ ω, ξ ω * a (ξ ω)
        = (a 0 * ξ ω + a₁ 0 * ξ ω ^ 2 + a₂ 0 / 2 * ξ ω ^ 3) + ξ ω * R (ξ ω) := by
      intro ω; simp only [hR, hT]; ring
    have i12 : Integrable (fun ω => a 0 * ξ ω + a₁ 0 * ξ ω ^ 2) μ :=
      (iξ.const_mul (a 0)).add (iξ2.const_mul (a₁ 0))
    have i123 : Integrable
        (fun ω => a 0 * ξ ω + a₁ 0 * ξ ω ^ 2 + a₂ 0 / 2 * ξ ω ^ 3) μ :=
      i12.add (iξ3.const_mul (a₂ 0 / 2))
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_add i123 iR, integral_add i12 (iξ3.const_mul (a₂ 0 / 2)),
      integral_add (iξ.const_mul (a 0)) (iξ2.const_mul (a₁ 0)),
      integral_const_mul (a 0), integral_const_mul (a₁ 0),
      integral_const_mul (a₂ 0 / 2), hodd1, hodd3]
    ring
  -- the second expansion
  have hsplit₁ : (∫ ω, a₁ (ξ ω) ∂μ) = a₁ 0 + ∫ ω, R₁ (ξ ω) ∂μ := by
    have hpt : ∀ ω, a₁ (ξ ω) = (a₁ 0 + a₂ 0 * ξ ω) + R₁ (ξ ω) := by
      intro ω; simp only [hR₁]; ring
    have ic : Integrable (fun _ : Ω => a₁ 0) μ := integrable_const _
    have i12 : Integrable (fun ω => a₁ 0 + a₂ 0 * ξ ω) μ := ic.add (iξ.const_mul (a₂ 0))
    rw [integral_congr_ae (Filter.Eventually.of_forall hpt),
      integral_add i12 iR₁, integral_add ic (iξ.const_mul (a₂ 0)),
      integral_const_mul (a₂ 0), hodd1, integral_const]
    simp
  -- the two main terms cancel
  have hkey : (∫ ω, ξ ω * a (ξ ω) ∂μ) - (∫ ω, ξ ω ^ 2 ∂μ) * ∫ ω, a₁ (ξ ω) ∂μ
      = (∫ ω, ξ ω * R (ξ ω) ∂μ) - (∫ ω, ξ ω ^ 2 ∂μ) * ∫ ω, R₁ (ξ ω) ∂μ := by
    rw [hsplit, hsplit₁]; ring
  -- the cubic error
  have hbdR : |∫ ω, ξ ω * R (ξ ω) ∂μ| ≤ M / 6 * ∫ ω, ξ ω ^ 4 ∂μ := by
    have hpt : ∀ ω, |ξ ω * R (ξ ω)| ≤ M / 6 * ξ ω ^ 4 := by
      intro ω
      have h := hTay _ (hmem ω)
      have habs : |ξ ω| ^ 4 = ξ ω ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
      calc |ξ ω * R (ξ ω)| = |ξ ω| * |R (ξ ω)| := abs_mul _ _
        _ ≤ |ξ ω| * (M * |ξ ω| ^ 3 / 6) := by gcongr
        _ = M / 6 * |ξ ω| ^ 4 := by ring
        _ = M / 6 * ξ ω ^ 4 := by rw [habs]
    calc |∫ ω, ξ ω * R (ξ ω) ∂μ| ≤ ∫ ω, |ξ ω * R (ξ ω)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ ω, M / 6 * ξ ω ^ 4 ∂μ :=
          integral_mono iR.abs (iξ4.const_mul _) hpt
      _ = M / 6 * ∫ ω, ξ ω ^ 4 ∂μ := integral_const_mul _ _
  -- the quadratic error
  have hbdR₁ : |∫ ω, R₁ (ξ ω) ∂μ| ≤ M / 2 * ∫ ω, ξ ω ^ 2 ∂μ := by
    have hpt : ∀ ω, |R₁ (ξ ω)| ≤ M / 2 * ξ ω ^ 2 := by
      intro ω
      have h := hTay₁ _ (hmem ω)
      calc |R₁ (ξ ω)| ≤ M * ξ ω ^ 2 / 2 := h
        _ = M / 2 * ξ ω ^ 2 := by ring
    calc |∫ ω, R₁ (ξ ω) ∂μ| ≤ ∫ ω, |R₁ (ξ ω)| ∂μ := abs_integral_le_integral_abs
      _ ≤ ∫ ω, M / 2 * ξ ω ^ 2 ∂μ := integral_mono iR₁.abs (iξ2.const_mul _) hpt
      _ = M / 2 * ∫ ω, ξ ω ^ 2 ∂μ := integral_const_mul _ _
  -- assemble
  have hsq : (0:ℝ) ≤ ∫ ω, ξ ω ^ 2 ∂μ :=
    integral_nonneg fun ω => by positivity
  have hcs := sq_integral_sq_le_integral_pow_four (μ := μ) hξ hb
  rw [hkey]
  calc |(∫ ω, ξ ω * R (ξ ω) ∂μ) - (∫ ω, ξ ω ^ 2 ∂μ) * ∫ ω, R₁ (ξ ω) ∂μ|
      ≤ |∫ ω, ξ ω * R (ξ ω) ∂μ| + |(∫ ω, ξ ω ^ 2 ∂μ) * ∫ ω, R₁ (ξ ω) ∂μ| := abs_sub _ _
    _ = |∫ ω, ξ ω * R (ξ ω) ∂μ| + (∫ ω, ξ ω ^ 2 ∂μ) * |∫ ω, R₁ (ξ ω) ∂μ| := by
        rw [abs_mul, abs_of_nonneg hsq]
    _ ≤ M / 6 * (∫ ω, ξ ω ^ 4 ∂μ) + (∫ ω, ξ ω ^ 2 ∂μ) * (M / 2 * ∫ ω, ξ ω ^ 2 ∂μ) := by
        gcongr
    _ = M / 6 * (∫ ω, ξ ω ^ 4 ∂μ) + M / 2 * (∫ ω, ξ ω ^ 2 ∂μ) ^ 2 := by ring
    _ ≤ M / 6 * (∫ ω, ξ ω ^ 4 ∂μ) + M / 2 * (∫ ω, ξ ω ^ 4 ∂μ) := by gcongr
    _ = 2 / 3 * (∫ ω, ξ ω ^ 4 ∂μ) * M := by ring

end OrientedLines
