module

public import OrientedLines.Model.LowFrequencySmoothing
import OrientedLines.Model.CenteredGradientAverage
import OrientedLines.Model.TransverseHeatPairs

/-!
# Eighth moments of the accumulated low-frequency drift

Conditional on the marks, the sum is a single linear scenery field.
Its energy is at most a positive heat-pair count, whose fourth moment
is controlled by the occupation estimate.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Set Filter OrientedLines.Analysis
open scoped ENNReal NNReal Topology
namespace OrientedLines

local instance residualMomentPositivePeriod : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩
private abbrev Free := {j : Axis // j ≠ 0}
private noncomputable abbrev μT := torusMeasure Free (2 * Real.pi)

private noncomputable def residualMomentConstant : ℝ :=
  2 * Real.exp (1 / 2) * ((8 : ℕ).factorial : ℝ) * 81 * 384

private theorem norm_realPartLp_le {dfix : ℕ} (f : Lp ℂ 2 (environmentLaw dfix)) :
    ‖realPartLp f‖ ≤ ‖f‖ := by
  apply Lp.norm_le_norm_of_ae_le
  filter_upwards [coeFn_realPartLp f] with ω hω
  rw [hω, Real.norm_eq_abs]
  exact Complex.abs_re_le_norm _

private theorem integral_fixed_mark_residual_eight {R : ℝ} (hR : 1 ≤ R)
    (N : ℕ) (m : ℕ → TransverseMark) :
    (∫ ω, (∑ k ∈ Finset.range N, axialLowFreqAt R hR
      (translate (liftMarkPlane (markPlaneState m k)) ω)) ^ 8 ∂environmentLaw 1) ≤
      2 * Real.exp (1 / 2) * ((8 : ℕ).factorial : ℝ) * 81 * markHeatPair (lowFreqHeatTime R) N m ^ 4 := by
  let i : OrientedAxis 1 := ⟨0, by decide⟩
  let K := ballComplCutoff (T := 2 * Real.pi)
    (fun _ : Free => by norm_num : ∀ _ : Free, 0 < (1 / 2 : ℝ))
    (inv_pos.mpr (zero_lt_one.trans_le hR))
  let a := torusCharLp (T := 2 * Real.pi) (0 : TorusIndex 0) - indicatorLp K
  let y := markPlaneState m
  let W := ∑ k ∈ Finset.range N, charMul (y k) a
  let v := realPartLp (multiplierField i W)
  have ha : v =ᵐ[environmentLaw 1] fun ω =>
      ∑ k ∈ Finset.range N, axialLowFreqAt R hR (translate (liftMarkPlane (y k)) ω) :=
    ae_lineField_shiftSum_eq a y N
  have hPow : (fun ω => v ω ^ 8) =ᵐ[environmentLaw 1]
      fun ω => (∑ k ∈ Finset.range N, axialLowFreqAt R hR (translate (liftMarkPlane (y k)) ω)) ^ 8 :=
    ha.mono fun _ h => congrArg (fun z : ℝ => z ^ 8) h
  change (∫ ω, (∑ k ∈ Finset.range N, axialLowFreqAt R hR
    (translate (liftMarkPlane (y k)) ω)) ^ 8 ∂environmentLaw 1) ≤ _
  rw [← integral_congr_ae hPow]
  have h := integral_abs_realPartLp_multiplierField_pow_le (i := i) W (by decide : (8 : ℕ) ≠ 0)
  have hI : (∫ ω, v ω ^ 8 ∂environmentLaw 1) ≤
      2 * Real.exp (1 / 2) * ((8 : ℕ).factorial : ℝ) * ‖v‖ ^ 8 := by
    simpa only [v, show ∀ z : ℝ, |z| ^ 8 = z ^ 8 by
      intro z; rw [← abs_pow, abs_of_nonneg (by positivity)]] using h
  have hv : ‖v‖ ≤ ‖W‖ :=
    (norm_realPartLp_le (multiplierField i W)).trans_eq (norm_multiplierField_eq (i := i) W)
  have hW : ‖W‖ ^ 2 ≤ 3 * markHeatPair (lowFreqHeatTime R) N m :=
    lowFreq_shift_sum_energy_le hR y N
  have hS := (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans hW
  have hpow := pow_le_pow_left₀ (sq_nonneg ‖v‖) hS 4
  rw [← pow_mul, mul_pow, show (2 : ℕ)*4 = 8 by decide, show (3 : ℝ)^4 = 81 by norm_num] at hpow
  exact hI.trans ((mul_le_mul_of_nonneg_left hpow (by positivity)).trans_eq (by ring))

private theorem memLp_eight_axialLowFreqAt {R : ℝ} (hR : 1 ≤ R) :
    MemLp (axialLowFreqAt R hR) 8 (environmentLaw 1) := by
  let i : OrientedAxis 1 := ⟨0, by decide⟩
  let K := ballComplCutoff (T := 2 * Real.pi)
    (fun _ : Free => by norm_num : ∀ _ : Free, 0 < (1 / 2 : ℝ))
    (inv_pos.mpr (zero_lt_one.trans_le hR))
  let a := torusCharLp (T := 2 * Real.pi) (0 : TorusIndex 0) - indicatorLp K
  change MemLp (realPartLp (multiplierField i a)) 8 (environmentLaw 1)
  exact (hasSubgaussianMGF_realPartLp_multiplierField (i := i) a).memLp 8

/-- A fixed-prefix eighth moment for the accumulated residual. -/
theorem integral_markResidual_eight_le {R : ℝ} (hR : 1 ≤ R) (N : ℕ) :
    let q := lowFreqHeatTime R
    (∫ p, (∑ k ∈ Finset.range N, markScenery (axialLowFreqAt R hR) k p) ^ 8
      ∂(environmentLaw 1).prod markLaw) ≤
      2 * Real.exp (1 / 2) * ((8 : ℕ).factorial : ℝ) * 81 * 384 * (N : ℝ)^4 *
        ((3 * Real.pi / 8 + 1) * ((q : ℝ)⁻¹ + Real.log (1 + (N : ℝ) / q)))^4 := by
  let q := lowFreqHeatTime R
  let v := axialLowFreqAt R hR
  let C := 2 * Real.exp (1 / 2) * ((8 : ℕ).factorial : ℝ) * 81
  have hC : 0 ≤ C := by dsimp only [C]; positivity
  have hq : 0 < q := by
    unfold q lowFreqHeatTime
    have hh : 1 ≤ ⌈R ^ 2⌉₊ := Nat.one_le_ceil_iff.2 (pow_pos (zero_lt_one.trans_le hR) _)
    omega
  have h8 : MemLp (fun p => ∑ k ∈ Finset.range N, markScenery v k p) 8
      ((environmentLaw 1).prod markLaw) :=
    memLp_finsetSum _ fun k _ => memLp_markScenery_of_memLp v (memLp_eight_axialLowFreqAt hR) k
  have hI : Integrable (fun p => (∑ k ∈ Finset.range N, markScenery v k p) ^ 8)
      ((environmentLaw 1).prod markLaw) := by
    simpa only [Real.norm_eq_abs, show ∀ z : ℝ, |z| ^ 8 = z ^ 8 by
      intro z; rw [← abs_pow, abs_of_nonneg (by positivity)]] using
        h8.integrable_norm_pow (by decide : (8 : ℕ) ≠ 0)
  have hM : Measurable (markHeatPair q N) :=
    Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun l _ =>
      (measurable_of_countable (transverseMarkMass q)).comp
        ((measurable_markPlaneState l).sub (measurable_markPlaneState k))
  have hHi : Integrable (fun m => markHeatPair q N m ^ 4) markLaw :=
    Integrable.of_bound (hM.pow_const _).aestronglyMeasurable (((N : ℝ)^2)^4)
      (Eventually.of_forall fun m => by
        rw [Real.norm_of_nonneg (pow_nonneg (markHeatPair_bounds q N m).1 _)]
        exact pow_le_pow_left₀ (markHeatPair_bounds q N m).1 (markHeatPair_bounds q N m).2 _)
  change (∫ p, (∑ k ∈ Finset.range N, markScenery v k p) ^ 8 ∂_) ≤ _
  rw [integral_prod_symm _ hI]
  have hL := integral_mono hI.integral_prod_right (hHi.const_mul C)
    (fun m => integral_fixed_mark_residual_eight hR N m)
  refine hL.trans ?_
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left (integral_markHeatPair_four_le hq N) hC).trans_eq (by
    dsimp only [C]; ring)

private theorem ae_axialLowFreqAt_plane {R : ℝ} (hR : 1 ≤ R) :
    ∀ᵐ ω ∂environmentLaw 1, ∀ x,
      axialLowFreqAt R hR (translate x ω) =
        axialLowFreqAt R hR (translate (liftMarkPlane (transversePart 0 x)) ω) := by
  let i : OrientedAxis 1 := ⟨0, by decide⟩
  let K := ballComplCutoff (T := 2 * Real.pi)
    (fun _ : Free => by norm_num : ∀ _ : Free, 0 < (1 / 2 : ℝ))
    (inv_pos.mpr (zero_lt_one.trans_le hR))
  let w := torusCharLp (T := 2 * Real.pi) (0 : TorusIndex 0) - indicatorLp K
  exact ae_multiplier_plane i rfl w

theorem integrable_skeletonResidual_block_eight {R : ℝ} (hR : 1 ≤ R) (a N : ℕ) :
    Integrable (fun p : Environment 1 × (ℕ → Choice) =>
      (∑ k ∈ Finset.range N, axialLowFreqAt R hR (envAtSkeleton (a+k) p)) ^ 8)
      (annealedSkeletonLaw 1 0) := by
  have h := memLp_skeletonScenery_block_of_memLp (axialLowFreqAt R hR)
    (memLp_eight_axialLowFreqAt hR) (ae_axialLowFreqAt_plane hR) a N
  simpa only [envAtSkeleton, Real.norm_eq_abs, show ∀ z : ℝ, |z| ^ 8 = z ^ 8 by
    intro z; rw [← abs_pow, abs_of_nonneg (by positivity)]] using
      h.integrable_norm_pow (by decide : (8 : ℕ) ≠ 0)

/-- The eighth moment of every translated block of the low-frequency drift
under the original annealed skeleton law. -/
theorem integral_skeletonResidual_block_eight_le {R : ℝ} (hR : 1 ≤ R) (a N : ℕ) :
    let q := lowFreqHeatTime R
    (∫ p : Environment 1 × (ℕ → Choice),
      (∑ k ∈ Finset.range N, axialLowFreqAt R hR (envAtSkeleton (a+k) p)) ^ 8
        ∂annealedSkeletonLaw 1 0) ≤
      2 * Real.exp (1 / 2) * ((8 : ℕ).factorial : ℝ) * 81 * 384 * (N : ℝ)^4 *
        ((3 * Real.pi / 8 + 1) * ((q : ℝ)⁻¹ + Real.log (1 + (N : ℝ) / q)))^4 := by
  simp only [envAtSkeleton]
  rw [integral_skeletonScenery_block_pow_eq _ (ae_axialLowFreqAt_plane hR) a N 8,
    integral_markScenery_block_pow _ a N 8]
  exact integral_markResidual_eight_le hR N

end OrientedLines
