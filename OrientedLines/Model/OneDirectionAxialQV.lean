module

public import OrientedLines.Model.OneDirectionDyadicBracket
public import OrientedLines.Model.OneDirectionSkeletonMartingale
import OrientedLines.Model.OneDirectionCorrectorMax
import OrientedLines.Analysis.SummableSecondMoment
import Mathlib.Analysis.PSeries

/-!
# The axial predictable variance on dyadic prefixes

The global rate-bracket mean is combined with centered concentration and
the exact square of the low-frequency compensator at each jump.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Set Filter OrientedLines.Analysis
open scoped ENNReal NNReal Topology
namespace OrientedLines

local instance axialQVPositivePeriod : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The residual low-frequency drift of the one-direction cutoff corrector. -/
noncomputable def axialLowFreqAt (R : ℝ) (hR : 1 ≤ R) : EnvL2 1 :=
  realPartLp (lowFreqDrift (⟨0, by decide⟩ : OrientedAxis 1) (ballComplCutoff (T := 2 * Real.pi)
    (fun _ : {j : Axis // j ≠ 0} => by norm_num :
      ∀ _ : {j : Axis // j ≠ 0}, 0 < (1 / 2 : ℝ))
    (inv_pos.mpr (zero_lt_one.trans_le hR))))

private theorem integral_axialLowFreqAt_sq {R : ℝ} (hR : 1 ≤ R) :
    (∫ ω, axialLowFreqAt R hR ω ^ 2 ∂environmentLaw 1) = R⁻¹ ^ 2 / (4 * Real.pi) :=
  realLowFreqDrift_secondMoment (⟨0, by decide⟩ : OrientedAxis 1) hR

def envAtSkeleton (n : ℕ) (p : Environment 1 × (ℕ → Choice)) : Environment 1 :=
  translate (walkState 0 p.2 n) p.1

theorem measurable_envAtSkeleton (n : ℕ) : Measurable (envAtSkeleton n) := by
  have h : Measurable (fun p : Environment 1 × Lattice => translate p.2 p.1) :=
    measurable_from_prod_countable_left measurable_translate
  exact h.comp (measurable_fst.prodMk ((measurable_walkState 0 n).comp measurable_snd))

theorem map_envAtSkeleton (n : ℕ) :
    (annealedSkeletonLaw 1 0).map (envAtSkeleton n) = environmentLaw 1 := by
  rw [← map_annealedSkeleton (dfix := 1) 0,
    Measure.map_map (measurable_envAtSkeleton n) (measurable_id.prodMap measurable_snd)]
  exact map_annealedEnvAtJump n

private theorem integral_skeleton_env_sq (v : EnvL2 1) (n : ℕ) :
    (∫ p, v (envAtSkeleton n p) ^ 2 ∂annealedSkeletonLaw 1 0) =
      ∫ ω, v ω ^ 2 ∂environmentLaw 1 := by
  have hM := map_envAtSkeleton n
  have hf := (Lp.memLp v).integrable_sq.aestronglyMeasurable
  have h := integral_map (μ := annealedSkeletonLaw 1 0)
    (f := fun ω : Environment 1 => v ω ^ 2) (measurable_envAtSkeleton n).aemeasurable (hM.symm ▸ hf)
  rw [hM] at h
  exact h.symm

private theorem integrable_skeleton_env_sq (v : EnvL2 1) (n : ℕ) :
    Integrable (fun p => v (envAtSkeleton n p) ^ 2) (annealedSkeletonLaw 1 0) :=
  ((Lp.memLp v).comp_measurePreserving
    (⟨measurable_envAtSkeleton n, map_envAtSkeleton n⟩ :
      MeasurePreserving (envAtSkeleton n) (annealedSkeletonLaw 1 0) (environmentLaw 1))).integrable_sq

/-- The sum of squared discrete compensators, before time normalization. -/
noncomputable def axialVarianceCorrection (R : ℝ) (hR : 1 ≤ R) (N : ℕ)
    (p : Environment 1 × (ℕ → Choice)) : ℝ :=
  (∑ k ∈ Finset.range N, axialLowFreqAt R hR (envAtSkeleton k p) ^ 2) / 9

theorem integral_axialVarianceCorrection {R : ℝ} (hR : 1 ≤ R) (N : ℕ) :
    (∫ p, axialVarianceCorrection R hR N p ∂annealedSkeletonLaw 1 0) =
      (N : ℝ) * R⁻¹ ^ 2 / (36 * Real.pi) := by
  simp only [axialVarianceCorrection]
  rw [integral_div,
    integral_finsetSum _ fun k _ => integrable_skeleton_env_sq _ k]
  simp_rw [integral_skeleton_env_sq, integral_axialLowFreqAt_sq]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  ring

theorem ae_tendsto_zero_of_nonnegative_summable_mean {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} (X : ℕ → Ω → ℝ) (hn : ∀ k ω, 0 ≤ X k ω)
    (hi : ∀ k, Integrable (X k) μ) (hs : Summable (fun k => ∫ ω, X k ω ∂μ)) :
    ∀ᵐ ω ∂μ, Tendsto (fun k => X k ω) atTop (𝓝 0) := by
  have he (k : ℕ) (ω : Ω) : (Real.sqrt (X k ω)) ^ 2 = X k ω := Real.sq_sqrt (hn k ω)
  have h₁ (k : ℕ) : Integrable (fun ω => (Real.sqrt (X k ω)) ^ 2) μ := by simpa only [he] using hi k
  have h₂ : Summable (fun k => ∫ ω, (Real.sqrt (X k ω)) ^ 2 ∂μ) := by simpa only [he] using hs
  filter_upwards [ae_tendsto_zero_of_summable_secondMoment _ h₁ h₂] with ω hω
  have h := hω.pow 2
  simpa only [he, zero_pow (by decide : (2 : ℕ) ≠ 0)] using h

/-- The small discrete compensation term vanishes almost surely on
dyadic prefixes at the bracket normalization. -/
theorem ae_quenched_axialVarianceCorrection_dyadic (R : ℕ → ℝ) (hR : ∀ k, 1 ≤ R k)
    (N : ℕ → ℕ) {M : ℝ} (hM : 1 ≤ M)
    (hN : ∀ᶠ k : ℕ in atTop, (N k : ℝ) ≤ M * 2 ^ k)
    (hcut : ∀ᶠ k : ℕ in atTop, (k : ℝ) + 1 ≤ R k ^ 2) :
    ∀ᵐ ω ∂environmentLaw 1, ∀ᵐ C ∂skeletonLaw ω 0,
      Tendsto (fun k : ℕ => axialVarianceCorrection (R k) (hR k) (N k) (ω,C) /
        ((2 : ℝ) ^ k * (k+1))) atTop (𝓝 0) := by
  let X k (p : Environment 1 × (ℕ → Choice)) :=
    axialVarianceCorrection (R k) (hR k) (N k) p / ((2 : ℝ) ^ k * ((k : ℝ)+1))
  let μ := annealedSkeletonLaw 1 0
  have hpos (k : ℕ) (p : Environment 1 × (ℕ → Choice)) : 0 ≤ X k p := by
    dsimp [X, axialVarianceCorrection]
    positivity
  have hI (k : ℕ) : Integrable (X k) μ := by
    dsimp only [X, axialVarianceCorrection]
    have H : Integrable (fun p => ∑ n ∈ Finset.range (N k),
        axialLowFreqAt (R k) (hR k) (envAtSkeleton n p) ^ 2) μ :=
      integrable_finsetSum _ fun n _ => integrable_skeleton_env_sq (axialLowFreqAt (R k) (hR k)) n
    exact (H.div_const (9 : ℝ)).div_const _
  have hGeom : Summable (fun k : ℕ => M / (36 * Real.pi) / ((k : ℝ) + 1) ^ 2) := by
    have h : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.2 (by norm_num)
    simpa only [Nat.cast_add, Nat.cast_one, mul_one_div] using
      ((summable_nat_add_iff 1).2 h).mul_left (M / (36 * Real.pi))
  have hB : Summable (fun k => ∫ p, X k p ∂μ) := by
    apply hGeom.of_norm_bounded_eventually_nat
    filter_upwards [hN, hcut] with k hk hRk
    rw [Real.norm_of_nonneg (integral_nonneg (hpos k))]
    dsimp only [X, μ]
    rw [integral_div, integral_axialVarianceCorrection]
    let T : ℝ := (2 : ℝ) ^ k
    let S : ℝ := (k : ℝ) + 1
    have hT : 0 < T := by dsimp [T]; positivity
    have hS : 0 < S := by dsimp [S]; positivity
    have hRinv : (R k)⁻¹ ^ 2 ≤ S⁻¹ := by
      rw [inv_pow]
      exact inv_anti₀ hS hRk
    change _ / (T * S) ≤ _
    calc
      _ ≤ ((M * T) * S⁻¹ / (36 * Real.pi)) / (T * S) := by
        gcongr
      _ = _ := by
        change _ = M / (36 * Real.pi) / S ^ 2
        field_simp [hT.ne', hS.ne', Real.pi_pos.ne']
  have h := ae_tendsto_zero_of_nonnegative_summable_mean X hpos hI hB
  simpa only [μ, X, annealedSkeletonLaw, skeletonKernel_apply] using Measure.ae_ae_of_ae_compProd h

private theorem axialRateBracketMean_error {R : ℝ} (hR : 1 ≤ R) :
    0 ≤ axialRateBracketMean (axialCorrectorAt R hR) - (2 / Real.pi) * Real.log R ∧
      axialRateBracketMean (axialCorrectorAt R hR) - (2 / Real.pi) * Real.log R ≤
        1 + Real.pi ^ 2 := by
  have h := (realFourierCorrector_onevar_integrals (⟨0, by decide⟩ : OrientedAxis 1) hR).2.1
  let u := axialCorrectorAt R hR
  let g (j : {j : Axis // j ≠ 0}) := transLp (unitVec j.1) u - u
  have h₂ (j : {j : Axis // j ≠ 0}) : Integrable (fun ω => (g j) ω ^ 2) (environmentLaw 1) :=
    (Lp.memLp (g j)).integrable_sq
  have hh :
      0 ≤ (∫ ω, ∑ j, (g j) ω ^ 2 ∂environmentLaw 1) - (2 / Real.pi) * Real.log R ∧
      (∫ ω, ∑ j, (g j) ω ^ 2 ∂environmentLaw 1) - (2 / Real.pi) * Real.log R ≤ Real.pi ^ 2 := by
    simpa only [g, u, axialCorrectorAt, sq_abs] using h
  rw [integral_finsetSum _ fun j _ => h₂ j] at hh
  change 0 ≤ 1 + (∑ j, ∫ ω, (g j) ω ^ 2 ∂environmentLaw 1) - (2 / Real.pi) * Real.log R ∧
    1 + (∑ j, ∫ ω, (g j) ω ^ 2 ∂environmentLaw 1) - (2 / Real.pi) * Real.log R ≤ 1 + Real.pi ^ 2
  exact ⟨by linarith only [hh.1], by linarith only [hh.2]⟩

private theorem tendsto_axialRateBracketMean (R : ℕ → ℝ) (hR : ∀ n, 1 ≤ R n)
    (hlog : Tendsto (fun n : ℕ => Real.log (R n) / (n + 1)) atTop (𝓝 (Real.log 2 / 2))) :
    Tendsto (fun n : ℕ => axialRateBracketMean (axialCorrectorAt (R n) (hR n)) / (n + 1))
      atTop (𝓝 (Real.log 2 / Real.pi)) := by
  have hS : Tendsto (fun n : ℕ => (n : ℝ) + 1) atTop atTop :=
    tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
  have hInv := tendsto_inv_atTop_zero.comp hS
  let e (n : ℕ) := axialRateBracketMean (axialCorrectorAt (R n) (hR n)) -
    (2 / Real.pi) * Real.log (R n)
  have hErr : Tendsto (fun n : ℕ => e n / ((n : ℝ) + 1)) atTop (𝓝 0) := by
    have hUpper : Tendsto (fun n : ℕ => (1 + Real.pi ^ 2) / ((n : ℝ) + 1)) atTop (𝓝 0) := by
      simpa only [Function.comp_apply, div_eq_mul_inv, mul_zero] using
        (tendsto_const_nhds (x := (1 + Real.pi ^ 2))).mul hInv
    refine squeeze_zero (fun n => div_nonneg (axialRateBracketMean_error (hR n)).1 (by positivity))
      (fun n => div_le_div_of_nonneg_right (axialRateBracketMean_error (hR n)).2 (by positivity))
      hUpper
  have h := ((tendsto_const_nhds (x := (2 / Real.pi))).mul hlog).add hErr
  rw [add_zero, show (2 / Real.pi) * (Real.log 2 / 2) = Real.log 2 / Real.pi by ring] at h
  refine h.congr fun n => ?_
  dsimp [e]
  ring

/-- Axial predictable bracket on the original jump skeleton, using the exact
discrete conditional covariance rather than replacing it with the rate density. -/
noncomputable def axialPredictableVarianceSum (R : ℝ) (hR : 1 ≤ R) (N : ℕ)
    (p : Environment 1 × (ℕ → Choice)) : ℝ :=
  (∑ k ∈ Finset.range N, correctedJumpRateProduct (axialCorrectorAt R hR) (envAtSkeleton k p) 0 0) / 3
    - axialVarianceCorrection R hR N p

private theorem ae_bracket_axial_decomposition {R : ℝ} (hR : 1 ≤ R) :
    ∀ᵐ ω ∂environmentLaw 1, ∀ N : ℕ, ∀ C : ℕ → Choice,
      axialPredictableVarianceSum R hR N (ω,C) =
        (N * axialRateBracketMean (axialCorrectorAt R hR) +
          axialCenteredRateBracketSum R hR N (ω,C)) / 3 - axialVarianceCorrection R hR N (ω,C) := by
  let u := axialCorrectorAt R hR
  let K := ballComplCutoff (T := 2 * Real.pi)
    (fun _ : {j : Axis // j ≠ 0} => by norm_num :
      ∀ _ : {j : Axis // j ≠ 0}, 0 < (1 / 2 : ℝ))
    (inv_pos.mpr (zero_lt_one.trans_le hR))
  have h : ∀ᵐ ω ∂environmentLaw 1, ∀ x : Lattice,
      correctedJumpRateProduct u (translate x ω) 0 0 =
        axialRateBracketMean u + axialCenteredRateBracket u (translate x ω) :=
    ae_all_iff.2 fun x => (measurePreserving_translate (dfix := 1) x).quasiMeasurePreserving.ae
      (ae_axialRateBracket_centered K)
  filter_upwards [h] with ω hω N C
  simp only [axialPredictableVarianceSum, envAtSkeleton, axialCenteredRateBracketSum, ←
    show u = axialCorrectorAt R hR from rfl]
  simp_rw [hω, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]

/-- At deterministic prefixes with (N_n / 2^n) tending to (3t), the actual
predictable axial variance divided by (2^n(n+1)) converges to
(t log(2) / pi). Equivalently the usual (2^n log(2^n)) normalization
gives (t/pi). -/
theorem ae_quenched_axialPredictableVariance_dyadic
    (R : ℕ → ℝ) (hR : ∀ k, 1 ≤ R k) (N : ℕ → ℕ) {t M : ℝ}
    (hM : 1 ≤ M) (hN : ∀ᶠ k : ℕ in atTop, 0 < N k ∧ (N k : ℝ) ≤ M * 2 ^ k)
    (hNt : Tendsto (fun k : ℕ => (N k : ℝ) / 2 ^ k) atTop (𝓝 (3 * t)))
    (hcut : ∀ᶠ k : ℕ in atTop, R k ^ 2 ≤ (2 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2)
    (hcut' : ∀ᶠ k : ℕ in atTop, (k : ℝ) + 1 ≤ R k ^ 2)
    (hlog : Tendsto (fun k : ℕ => Real.log (R k) / (k + 1)) atTop (𝓝 (Real.log 2 / 2))) :
    ∀ᵐ ω ∂environmentLaw 1, ∀ᵐ C ∂skeletonLaw ω 0,
      Tendsto (fun k : ℕ => axialPredictableVarianceSum (R k) (hR k) (N k) (ω,C) /
        ((2 : ℝ) ^ k * (k+1))) atTop (𝓝 (t * Real.log 2 / Real.pi)) := by
  have hDet := (hNt.mul (tendsto_axialRateBracketMean R hR hlog)).div_const 3
  have hA := ae_all_iff.2 fun k => ae_bracket_axial_decomposition (hR k)
  filter_upwards [ae_quenched_centeredAxialBracket_dyadic R hR N hM hN hcut,
    ae_quenched_axialVarianceCorrection_dyadic R hR N hM (hN.mono fun _ h => h.2) hcut',
    hA] with ω h₁ h₂ h₃
  filter_upwards [h₁, h₂] with C hC hV
  have h := (hDet.add (hC.div_const 3)).sub hV
  rw [zero_div, add_zero, sub_zero, show (3 * t * (Real.log 2 / Real.pi)) / 3 =
    t * Real.log 2 / Real.pi by ring] at h
  refine h.congr fun k => ?_
  rw [h₃ k (N k) C]
  have hTk : (2 : ℝ) ^ k ≠ 0 := by positivity
  have hSk : (k : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hTk, hSk]

end OrientedLines
