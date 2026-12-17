-- Ported to the Lean module system from RWs-in-square-ice, SquareIce/Probability/Whitt/FunctionalCLT.lean.
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

The interpolation estimate is adapted from facebookresearch/atlas-lean,
commit 5faf17acdf1a0302c05c508b386ff2b86804bebd,
MathlibExt/Probability/Martingale/MartingaleTightness.lean, lines 1195–1222.
See THIRD_PARTY_NOTICES.md for the upstream notice and licence.
-/
module

public import OrientedLines.Whitt.ContinuousLimit
public import OrientedLines.Whitt.Polygon
public import OrientedLines.Whitt.PartialSums
public import OrientedLines.Whitt.Scalar.SmallSteps
public import Mathlib.Probability.BrownianMotion.Basic

/-! # Convergence of interpolated martingale sums on the unit interval -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set Topology
open scoped ENNReal NNReal ProbabilityTheory

namespace OrientedLines.Whitt

noncomputable section

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]

/-- We transfer finite-dimensional convergence of the partial sums to the
linearly interpolated paths, using the largest step to bound the error. -/
theorem tendstoInDistribution_arrayPolygon (A : Scalar.MartDiffArray P)
    (hk : Tendsto A.k atTop atTop)
    (hQV : ∀ t ∈ Set.Icc (0 : ℝ) 1, TendstoInMeasure P
      (fun n ω => ∑ j ∈ Finset.range ⌊(A.k n : ℝ) * t⌋₊, A.condVar n j ω)
      atTop (fun _ => t))
    (hjump : ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n => P {ω | ∃ i < A.k n, ε < |A.d n i ω|}) atTop (𝓝 0))
    {Z : Ω' → C(Set.Icc (0 : ℝ) 1, ℝ)} (hZ : AEMeasurable Z Q)
    (hfdd : ∀ I : Finset (Set.Icc (0 : ℝ) 1), TendstoInDistribution
      (fun n ω (t : I) => ∑ j ∈ Finset.range ⌊(A.k n : ℝ) * (t : ℝ)⌋₊, A.d n j ω)
      atTop (fun ω (t : I) => Z ω t) (fun _ => P) Q) :
    TendstoInDistribution (fun n => arrayPolygon (A.k n) (A.d n)) atTop Z (fun _ => P) Q := by
  have hpoly (n : ℕ) := measurable_arrayPolygon (A.k n) (A.d n)
    (fun i => (A.adapted n i).measurable.mono ((A.𝓕 n).le _) le_rfl)
  refine tendstoInDistribution_continuousPath (fun n => (hpoly n).aemeasurable) hZ
    (isTightMeasureSet_arrayPolygon_of_martingaleDifference hk A.adapted A.mgdiff A.memLp
      hQV hjump) ?_
  intro I
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ (hfdd I) ?_
    (fun n => (measurable_pi_iff.2 fun (t : I) =>
      (continuous_eval_const (t : Set.Icc (0 : ℝ) 1)).measurable.comp (hpoly n)).aemeasurable)
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hδ : 0 < ε / 2 := half_pos hε
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hjump _ hδ)
    (fun _ => zero_le) fun n => measure_mono fun ω hω => ?_
  by_contra h
  simp only [Set.mem_ofPred_eq, not_exists, not_and, not_lt] at h hω
  apply (not_lt.mpr hω)
  rw [Pi.zero_apply, sub_zero]
  refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hδ.le).mpr fun t => ?_) (half_lt_self hε)
  simp only [Pi.sub_apply, Finset.restrict, Real.norm_eq_abs]
  rw [abs_sub_comm]
  exact abs_sum_sub_arrayPolygon_le (A.k n) (A.d n) ω hδ.le h t

/-- The martingale functional central limit theorem on the unit interval,
for linear interpolations of triangular arrays. The variance condition is
pointwise in time. The limit is a real Brownian motion. -/
theorem tendstoInDistribution_brownian (A : Scalar.MartDiffArray P)
    (hk : Tendsto A.k atTop atTop)
    (hQV : ∀ t ∈ Set.Icc (0 : ℝ) 1, TendstoInMeasure P
      (fun n ω => ∑ j ∈ Finset.range ⌊(A.k n : ℝ) * t⌋₊, A.condVar n j ω)
      atTop (fun _ => t))
    (hL : ∀ ε, 0 < ε → TendstoInMeasure P (fun n => A.lindeberg n ε) atTop 0)
    {B : ℝ≥0 → Ω' → ℝ} (hB : IsPreBrownianReal B Q)
    (hBm : ∀ t, Measurable (B t)) (hBc : ∀ ω, Continuous (B · ω)) :
    TendstoInDistribution (fun n => arrayPolygon (A.k n) (A.d n)) atTop
      (fun ω => (⟨fun t => B ⟨t.val, t.property.1⟩ ω,
        (hBc ω).comp (continuous_subtype_val.subtype_mk fun t => t.property.1)⟩ :
          C(Set.Icc (0 : ℝ) 1, ℝ))) (fun _ => P) Q := by
  refine tendstoInDistribution_arrayPolygon A hk hQV (A.smallSteps_of_lindeberg hL)
    (measurable_continuousPath (fun t => hBm _)).aemeasurable ?_
  intro I
  let t : I → ℝ≥0 := fun s => ⟨s.val.val, s.val.property.1⟩
  exact tendstoInDistribution_partialSums A (fun s : I => s.val) hQV hL
    (hB.isGaussianProcess.comp_right t) (fun i => hB.integral_eval (t i))
    (fun i j => hB.covariance_eval (t i) (t j))

end
end OrientedLines.Whitt
