module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Topology.MetricSpace.Pseudo.Basic

/-! # Almost-sure convergence from summable second moments -/

@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal Topology

namespace OrientedLines.Analysis

/-- If the second moments are summable, then the variables tend to zero
almost surely. No independence is needed. -/
theorem ae_tendsto_zero_of_summable_secondMoment {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (X : ℕ → Ω → ℝ)
    (hI : ∀ n, Integrable (fun ω => X n ω ^ 2) μ)
    (hS : Summable (fun n => ∫ ω, X n ω ^ 2 ∂μ)) :
    ∀ᵐ ω ∂μ, Tendsto (fun n => X n ω) atTop (𝓝 0) := by
  have hTail (ε : ℝ) (hε : 0 < ε) :
      ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, |X n ω| < ε := by
    let E n := {ω | ε ≤ |X n ω|}
    have hs : Summable (fun n => (∫ ω, X n ω ^ 2 ∂μ) / ε ^ 2) := by
      simpa only [div_eq_mul_inv] using hS.mul_right ((ε ^ 2)⁻¹)
    have hb (n : ℕ) : μ (E n) ≤ ENNReal.ofReal ((∫ ω, X n ω ^ 2 ∂μ) / ε ^ 2) := by
      have hh : Integrable (fun ω => X n ω ^ 2 / ε ^ 2) μ := (hI n).div_const _
      rw [← integral_div]
      apply hh.measure_le_integral (Eventually.of_forall fun _ => by positivity)
      intro ω hω
      change ε ≤ |X n ω| at hω
      rw [le_div_iff₀ (sq_pos_of_pos hε), one_mul, ← sq_abs (X n ω)]
      exact pow_le_pow_left₀ hε.le hω 2
    have hfin : (∑' n, μ (E n)) ≠ ∞ :=
      (lt_of_le_of_lt (ENNReal.tsum_le_tsum hb) hs.tsum_ofReal_lt_top).ne
    filter_upwards [ae_eventually_notMem hfin] with ω hω
    exact hω.mono fun n hn => lt_of_not_ge hn
  have hN (j : ℕ) : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, |X n ω| < 1 / ((j : ℝ) + 1) :=
    hTail _ (by positivity)
  filter_upwards [ae_all_iff.2 hN] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_gt ε⁻¹
  have hle : 1 / ((j : ℝ) + 1) ≤ ε := by
    rw [div_le_iff₀ (by positivity)]
    have h := mul_le_mul_of_nonneg_left hj.le hε.le
    rw [mul_inv_cancel₀ hε.ne'] at h
    linarith only [h, hε.le]
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hω j)
  exact ⟨N, fun n hn => by rw [Real.dist_eq, sub_zero]; exact (hN n hn).trans_le hle⟩

end OrientedLines.Analysis
