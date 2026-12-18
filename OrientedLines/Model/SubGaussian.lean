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
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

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

end OrientedLines
