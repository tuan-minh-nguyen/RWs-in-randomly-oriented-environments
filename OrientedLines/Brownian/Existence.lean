/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.

Adapted for Lean 4.33.1 from facebookresearch/atlas-lean, commit
5faf17acdf1a0302c05c508b386ff2b86804bebd, MathlibExt/Probability/
BrownianMotionExistence.lean, BrownianQuadraticVariation.lean (fourth moment),
and OrnsteinUhlenbeck.lean (pre-Brownian law).
See THIRD_PARTY_NOTICES.md for the full licence.

Ported to the Lean module system from RWs-in-square-ice,
SquareIce/Probability/Whitt/Brownian/Existence.lean.
-/
module

public import Mathlib.Probability.BrownianMotion.Basic
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Def
public import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
public import OrientedLines.Brownian.KolmogorovExtension
public import OrientedLines.Brownian.ContinuousModification

/-!
# Existence of a real Brownian motion

We extend the finite-dimensional Brownian laws by the Daniell–Kolmogorov
theorem. Using the fourth moment of the Gaussian increments, we construct
a continuous modification. See Karatzas and Shreve, Brownian Motion and
Stochastic Calculus, 2nd ed., Section 2.2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace OrientedLines.Brownian

/-- For `Z ~ N(0, v)`, we compute the fourth moment `E Z⁴ = 3 v²`. -/
private lemma integral_pow_four_gaussianReal (v : ℝ≥0) :
    ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 v = 3 * (v : ℝ) ^ 2 := by
  change (∫ x, ((fun x : ℝ ↦ x) ^ 4) x ∂gaussianReal 0 v) = _
  rw [← iteratedDeriv_mgf_zero (by simp), mgf_fun_id_gaussianReal]
  simp only [zero_mul, zero_add]
  have h1 : deriv (fun t : ℝ ↦ Real.exp (v * t ^ 2 / 2)) =
      fun t ↦ v * t * Real.exp (v * t ^ 2 / 2) := by
    ext t
    rw [_root_.deriv_exp (by fun_prop)]
    simp only [deriv_div_const, differentiableAt_const, differentiableAt_fun_id,
      Nat.cast_ofNat, DifferentiableAt.fun_pow, deriv_fun_mul, deriv_const', zero_mul,
      deriv_fun_pow, Nat.add_one_sub_one, pow_one, deriv_id'', mul_one, zero_add]
    ring
  have h2 : deriv (fun t : ℝ ↦ v * t * Real.exp (v * t ^ 2 / 2)) =
      fun t ↦ (v + (v : ℝ) ^ 2 * t ^ 2) * Real.exp (v * t ^ 2 / 2) := by
    ext t
    rw [deriv_fun_mul (by fun_prop) (by fun_prop), h1]
    simp
    ring
  have h3 : deriv (fun t : ℝ ↦ (v + (v : ℝ) ^ 2 * t ^ 2) *
      Real.exp (v * t ^ 2 / 2)) =
      fun t ↦ (3 * (v : ℝ) ^ 2 * t + (v : ℝ) ^ 3 * t ^ 3) *
        Real.exp (v * t ^ 2 / 2) := by
    ext t
    rw [deriv_fun_mul (by fun_prop) (by fun_prop), h1]
    simp
    ring
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_succ,
    iteratedDeriv_one, h1, h2, h3]
  rw [deriv_fun_mul (by fun_prop) (by fun_prop), h1]
  rw [deriv_fun_add (by fun_prop) (by fun_prop)]
  simp [deriv_fun_pow]

/-- The evaluation maps on path space have the Brownian finite-dimensional laws. -/
private theorem exists_isPreBrownianReal_eval :
    ∃ μ : Measure (ℝ≥0 → ℝ), IsPreBrownianReal (fun t f ↦ f t) μ := by
  obtain ⟨μ, hμ⟩ := OrientedLines.Brownian.kolmogorov_extension
    (α := fun _ : ℝ≥0 ↦ ℝ) BrownianReal.projectiveFamily
    BrownianReal.isProjectiveMeasureFamily_projectiveFamily
  exact ⟨μ, ⟨fun I ↦ ⟨(Finset.measurable_restrict I).aemeasurable, hμ I⟩⟩⟩

/-- The fourth moment of each Brownian increment is three times
the square of the elapsed time. -/
private theorem isKolmogorovProcess_of_preBrownian {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {B : ℝ≥0 → Ω → ℝ} (hB : IsPreBrownianReal B P)
    (hm : ∀ t, Measurable (B t)) : IsKolmogorovProcess B P 4 2 3 := by
  refine IsKolmogorovProcess.mk_of_secondCountableTopology hm (fun s t => ?_) (by norm_num)
    (by norm_num)
  have hlaw := hB.hasLaw_sub s t
  have hint : Integrable (fun x : ℝ => x ^ 4) (gaussianReal 0 (nndist s.1 t.1)) := by
    have h := (memLp_id_gaussianReal (μ := 0) (v := nndist s.1 t.1) 4).integrable_norm_pow
      (by norm_num)
    refine h.congr (ae_of_all _ fun x => ?_)
    simp only [id_eq, Real.norm_eq_abs]
    norm_num [Even.pow_abs ⟨2, rfl⟩]
  have h1 : ∀ ω, edist (B s ω) (B t ω) ^ (4 : ℝ) = ENNReal.ofReal ((B s ω - B t ω) ^ 4) := by
    intro ω
    rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
    congr 1
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_abs,
      abs_of_nonneg (by positivity)]
  simp_rw [h1]
  have h2 : ∫⁻ ω, ENNReal.ofReal ((B s ω - B t ω) ^ 4) ∂P =
      ∫⁻ x, ENNReal.ofReal (x ^ 4) ∂(gaussianReal 0 (nndist s.1 t.1)) := by
    rw [← hlaw.lintegral_comp (f := fun x : ℝ => ENNReal.ofReal (x ^ 4)) (by fun_prop)]
    rfl
  rw [h2, ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x => by positivity),
    integral_pow_four_gaussianReal, edist_dist,
    ENNReal.ofReal_rpow_of_nonneg dist_nonneg (by norm_num),
    show ((3 : ℝ≥0) : ℝ≥0∞) = ENNReal.ofReal 3 by simp,
    ← ENNReal.ofReal_mul (by norm_num)]
  apply le_of_eq
  congr 1
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, coe_nndist, Real.dist_eq,
    NNReal.dist_eq, sq_abs, sq_abs]
  rfl

/-- We realise standard Brownian motion with continuous paths on a probability space. -/
theorem exists_isBrownianReal :
    ∃ μ : Measure (ℝ≥0 → ℝ), ∃ B : ℝ≥0 → (ℝ≥0 → ℝ) → ℝ,
      IsBrownianReal B μ ∧ (∀ t, Measurable (B t)) ∧ (∀ ω, Continuous (B · ω)) := by
  obtain ⟨μ, hB⟩ := exists_isPreBrownianReal_eval
  have : IsProbabilityMeasure μ := hB.isGaussianProcess.isProbabilityMeasure
  obtain ⟨W, hWm, hWc, hWB⟩ := exists_continuous_modification
    (isKolmogorovProcess_of_preBrownian hB (fun t => measurable_pi_apply t))
    (by norm_num : (1 : ℝ) < 2)
  exact ⟨μ, W, { toIsPreBrownianReal := hB.congr fun t ↦ (hWB t).symm
                 cont := ae_of_all _ hWc }, hWm, hWc⟩

end OrientedLines.Brownian
