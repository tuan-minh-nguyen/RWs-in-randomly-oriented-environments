module

public import Mathlib.Probability.Moments.SubGaussian
public import OrientedLines.Model.LineVariables

/-!
# Sub-Gaussian bounds for the line sums

The moment estimates `(signmom)` of Section 3 rest on the exponential bound

`𝐄 e^{t ∑_b a_b ξ_b} ≤ e^{t² ∑_b a_b² / 2}`

for the line variables `ξ_b`, which are independent and take the values `±1` with equal
probability. This module proves it for a finite array, from Hoeffding's lemma and the
independence of the line variables. The manuscript extends it to square-summable arrays by
Fatou's lemma, which is not formalised here.

## Main results

* `OrientedLines.hasSubgaussianMGF_lineSum`: the exponential bound.
* `OrientedLines.measureReal_lineSum_ge_le`: the Gaussian tail bound it gives.
* `OrientedLines.hasSubgaussianMGF_of_ae_tendsto`: the bound passes to an almost sure limit
  of finite line sums, by Fatou's lemma, which is how the manuscript reaches the
  square-summable arrays.
* `OrientedLines.hasSubgaussianMGF_of_ae_tendsto_lp`: the same for a square-summable array,
  with the constant its squared `ℓ²` norm.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace OrientedLines

variable {dfix : ℕ}

/-- a multiple of one line variable is sub-Gaussian with the square of the coefficient -/
theorem hasSubgaussianMGF_smul_lineVar (a : ℝ) (k : LineIndex dfix) :
    HasSubgaussianMGF (fun ω => a * lineVar k ω) (‖a‖₊ ^ 2) (environmentLaw dfix) := by
  have hmem : ∀ᵐ ω ∂(environmentLaw dfix),
      a * lineVar k ω ∈ Set.Icc (-|a|) |a| := by
    refine Filter.Eventually.of_forall fun ω => ?_
    have habs : |a * lineVar k ω| ≤ |a| := by
      rw [abs_mul]
      calc |a| * |lineVar k ω| ≤ |a| * 1 :=
            mul_le_mul_of_nonneg_left (abs_lineVar_le k ω) (abs_nonneg a)
        _ = |a| := mul_one _
    exact abs_le.1 habs
  have hint : (environmentLaw dfix)[fun ω => a * lineVar k ω] = 0 := by
    rw [integral_const_mul, integral_lineVar, mul_zero]
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero
    ((measurable_const.mul (measurable_lineVar k)).aemeasurable) hmem hint
  have hconst : (‖|a| - -|a|‖₊ / 2) ^ 2 = ‖a‖₊ ^ 2 := by
    have : |a| - -|a| = 2 * |a| := by ring
    rw [this]
    have h2 : ‖(2 : ℝ) * |a|‖₊ = 2 * ‖a‖₊ := by
      rw [nnnorm_mul]
      congr 1
      · simp
      · simp [nnnorm]
    rw [h2]
    congr 1
    field_simp
  rwa [hconst] at h

/-- **the exponential bound of `(signmom)`** for a finite array of coefficients. -/
theorem hasSubgaussianMGF_lineSum (a : LineIndex dfix → ℝ) (s : Finset (LineIndex dfix)) :
    HasSubgaussianMGF (fun ω => ∑ k ∈ s, a k * lineVar k ω)
      (∑ k ∈ s, ‖a k‖₊ ^ 2) (environmentLaw dfix) := by
  refine HasSubgaussianMGF.sum_of_iIndepFun ?_ fun k _ => hasSubgaussianMGF_smul_lineVar (a k) k
  exact (iIndepFun_lineVar dfix).comp (fun k => fun x => a k * x)
    fun k => measurable_const.mul measurable_id

/-- **the Gaussian tail bound** for a finite line sum, by Chernoff's inequality. -/
theorem measureReal_lineSum_ge_le (a : LineIndex dfix → ℝ) (s : Finset (LineIndex dfix))
    {ε : ℝ} (hε : 0 ≤ ε) :
    (environmentLaw dfix).real {ω | ε ≤ ∑ k ∈ s, a k * lineVar k ω}
      ≤ Real.exp (-ε ^ 2 / (2 * ∑ k ∈ s, ‖a k‖₊ ^ 2)) :=
  (hasSubgaussianMGF_lineSum a s).measure_ge_le hε

/-! ### Passage to a limit of finite sums -/

/-- **the exponential bound passes to an almost sure limit of finite line sums**, by Fatou's
lemma: this is the step by which the manuscript reaches square-summable arrays. -/
theorem hasSubgaussianMGF_of_ae_tendsto {X : Environment dfix → ℝ} {c : ℝ≥0}
    {s : ℕ → Finset (LineIndex dfix)} {a : LineIndex dfix → ℝ}
    (hX : AEStronglyMeasurable X (environmentLaw dfix))
    (hbd : ∀ n, ∑ k ∈ s n, ‖a k‖₊ ^ 2 ≤ c)
    (hae : ∀ᵐ ω ∂(environmentLaw dfix),
      Filter.Tendsto (fun n => ∑ k ∈ s n, a k * lineVar k ω) Filter.atTop (nhds (X ω))) :
    HasSubgaussianMGF X c (environmentLaw dfix) := by
  set μ := environmentLaw dfix with hμ
  set Xn : ℕ → Environment dfix → ℝ := fun n ω => ∑ k ∈ s n, a k * lineVar k ω with hXn
  have hmeasn : ∀ (t : ℝ) (n : ℕ),
      Measurable fun ω => ENNReal.ofReal (Real.exp (t * Xn n ω)) := by
    intro t n
    refine ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp ?_)
    exact measurable_const.mul
      (Finset.measurable_sum _ fun k _ => measurable_const.mul (measurable_lineVar k))
  have hfin : ∀ (t : ℝ) (n : ℕ), ∫⁻ ω, ENNReal.ofReal (Real.exp (t * Xn n ω)) ∂μ
      ≤ ENNReal.ofReal (Real.exp (c * t ^ 2 / 2)) := by
    intro t n
    have hsub := hasSubgaussianMGF_lineSum a (s n)
    have hint := hsub.integrable_exp_mul t
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)]
    refine ENNReal.ofReal_le_ofReal (le_trans (hsub.mgf_le t) (Real.exp_le_exp.2 ?_))
    have hle : ((∑ k ∈ s n, ‖a k‖₊ ^ 2 : ℝ≥0) : ℝ) ≤ (c : ℝ) := by
      exact_mod_cast hbd n
    nlinarith [sq_nonneg t, hle]
  have hkey : ∀ t : ℝ, ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂μ
      ≤ ENNReal.ofReal (Real.exp (c * t ^ 2 / 2)) := by
    intro t
    have hcongr : ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂μ
        = ∫⁻ ω, Filter.liminf
            (fun n => ENNReal.ofReal (Real.exp (t * Xn n ω))) Filter.atTop ∂μ := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with ω hω
      have hcont : Filter.Tendsto
          (fun n => ENNReal.ofReal (Real.exp (t * Xn n ω))) Filter.atTop
          (nhds (ENNReal.ofReal (Real.exp (t * X ω)))) := by
        refine ENNReal.continuous_ofReal.continuousAt.tendsto.comp ?_
        exact (Real.continuous_exp.continuousAt.tendsto).comp
          (hω.const_mul t)
      exact hcont.liminf_eq.symm
    rw [hcongr]
    refine le_trans (lintegral_liminf_le fun n => hmeasn t n) ?_
    exact Filter.liminf_le_of_frequently_le'
      (Filter.Frequently.of_forall fun n => hfin t n)
  refine ⟨fun t => ?_, fun t => ?_⟩
  · refine ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
      hX, ?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    refine lt_of_le_of_lt (le_of_eq ?_) (lt_of_le_of_lt (hkey t) ENNReal.ofReal_lt_top)
    refine lintegral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
    show ‖Real.exp (t * X ω)‖ₑ = ENNReal.ofReal (Real.exp (t * X ω))
    rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  · have hint : Integrable (fun ω => Real.exp (t * X ω)) μ := by
      refine ⟨(Real.continuous_exp.comp
        (continuous_const.mul continuous_id)).comp_aestronglyMeasurable hX, ?_⟩
      rw [hasFiniteIntegral_iff_enorm]
      refine lt_of_le_of_lt (le_of_eq ?_) (lt_of_le_of_lt (hkey t) ENNReal.ofReal_lt_top)
      refine lintegral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      show ‖Real.exp (t * X ω)‖ₑ = ENNReal.ofReal (Real.exp (t * X ω))
      rw [← ofReal_norm, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    have hmgf : ENNReal.ofReal (mgf X μ t)
        = ∫⁻ ω, ENNReal.ofReal (Real.exp (t * X ω)) ∂μ :=
      ofReal_integral_eq_lintegral_ofReal hint
        (Filter.Eventually.of_forall fun ω => (Real.exp_pos _).le)
    have hle : ENNReal.ofReal (mgf X μ t) ≤ ENNReal.ofReal (Real.exp (c * t ^ 2 / 2)) := by
      rw [hmgf]
      exact hkey t
    exact (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 hle

theorem sum_nnnorm_sq_le (c : lp (fun _ : LineIndex dfix => ℝ) 2)
    (s : Finset (LineIndex dfix)) : ∑ k ∈ s, ‖c k‖₊ ^ 2 ≤ ‖c‖₊ ^ 2 := by
  have h := lp.sum_rpow_le_norm_rpow (p := 2) (by norm_num) c s
  have htwo : ((2 : ℝ≥0∞).toReal) = (2 : ℝ) := by norm_num
  rw [htwo] at h
  have hcast : ((∑ k ∈ s, ‖c k‖₊ ^ 2 : ℝ≥0) : ℝ) ≤ ((‖c‖₊ ^ 2 : ℝ≥0) : ℝ) := by
    push_cast
    refine le_trans (le_of_eq ?_) (le_trans h (le_of_eq ?_))
    · exact Finset.sum_congr rfl fun k _ => by
        rw [← Real.rpow_natCast ‖c k‖ 2]
        norm_num
    · rw [← Real.rpow_natCast ‖c‖ 2]
      norm_num
  exact_mod_cast hcast

/-- **the exponential bound for a square-summable array**, at an almost sure limit of its
partial sums: the form `(signmom)` takes in the manuscript. -/
theorem hasSubgaussianMGF_of_ae_tendsto_lp {X : Environment dfix → ℝ}
    {s : ℕ → Finset (LineIndex dfix)} (c : lp (fun _ : LineIndex dfix => ℝ) 2)
    (hX : AEStronglyMeasurable X (environmentLaw dfix))
    (hae : ∀ᵐ ω ∂(environmentLaw dfix),
      Filter.Tendsto (fun n => ∑ k ∈ s n, c k * lineVar k ω) Filter.atTop (nhds (X ω))) :
    HasSubgaussianMGF X (‖c‖₊ ^ 2) (environmentLaw dfix) :=
  hasSubgaussianMGF_of_ae_tendsto hX (fun n => sum_nnnorm_sq_le c (s n)) hae

end OrientedLines
