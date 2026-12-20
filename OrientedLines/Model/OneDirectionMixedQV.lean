module

public import OrientedLines.Model.MarkScenerySpectral
public import OrientedLines.Model.OneDirectionAxialQV
import OrientedLines.Analysis.SummableSecondMoment
import Mathlib.Analysis.PSeries

/-!
# The mixed axial-transverse predictable covariances

The cross density is a centered spatial difference of the corrector.
Its squared multiplier has a factor of the transverse symbol, so the
sum of temporal correlations can be bounded without spatial truncation.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Set Filter OrientedLines.Analysis
open scoped ENNReal NNReal Topology
namespace OrientedLines

local instance mixedQVPositivePeriod : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private abbrev Free := {j : Axis // j ≠ 0}
private abbrev Torus := Free → AddCircle (2 * Real.pi)
private noncomputable abbrev μT := torusMeasure Free (2 * Real.pi)

/-- Half the difference of the forward and backward translates of (u). -/
noncomputable def centeredAxisDifference (u : EnvL2 1) (j : Axis) : EnvL2 1 :=
  (1 / 2 : ℝ) • (transLp (unitVec j) u - transLp (-unitVec j) u)

theorem ae_centeredAxisDifference (u : EnvL2 1) (j : Axis) :
    centeredAxisDifference u j =ᵐ[environmentLaw 1] fun ω =>
      (u (translate (unitVec j) ω) - u (translate (-unitVec j) ω)) / 2 := by
  let F := transLp (unitVec j) u
  let B := transLp (-unitVec j) u
  filter_upwards [Lp.coeFn_smul (1 / 2 : ℝ) (F - B), Lp.coeFn_sub F B,
    coeFn_transLp (unitVec j) u, coeFn_transLp (-unitVec j) u] with ω h₁ h₂ h₃ h₄
  change ((1 / 2 : ℝ) • (F - B)) ω = _
  rw [h₁, Pi.smul_apply, h₂, Pi.sub_apply, h₃, h₄, smul_eq_mul]
  ring

private noncomputable def mixedMultiplier (j : Free) (m : Lp ℂ 2 μT) : Lp ℂ 2 μT :=
  (1 / 2 : ℂ) • (charMul (Pi.single j 1) m - charMul (-Pi.single j 1) m)

private theorem mixedMultiplier_field (j : Free) (m : Lp ℂ 2 μT) :
    let i : OrientedAxis 1 := ⟨0, by decide⟩
    multiplierField i (mixedMultiplier j m) =
      (1 / 2 : ℂ) •
        (translateLpC (unitVec j.1) (multiplierField i m) -
          translateLpC (-unitVec j.1) (multiplierField i m)) := by
  let i : OrientedAxis 1 := ⟨0, by decide⟩
  change multiplierField i (mixedMultiplier j m) = _
  rw [mixedMultiplier, multiplierField_smul, multiplierField_sub, translateLpC_multiplierField,
    translateLpC_multiplierField, transversePart_neg, transversePart_unitVec_of_ne j.2]

private theorem centeredAxisDifference_multiplierField (j : Free) (m : Lp ℂ 2 μT) :
    let i : OrientedAxis 1 := ⟨0, by decide⟩
    centeredAxisDifference (realPartLp (multiplierField i m)) j.1 =
      realPartLp (multiplierField i (mixedMultiplier j m)) := by
  let i : OrientedAxis 1 := ⟨0, by decide⟩
  change centeredAxisDifference (realPartLp (multiplierField i m)) j.1 = _
  rw [mixedMultiplier_field]
  have hh (A : Lp ℂ 2 (environmentLaw 1)) :
      realPartLp ((1 / 2 : ℂ) • A) = (1 / 2 : ℝ) • realPartLp A := by
    have h : (1 / 2 : ℝ) • A = (1 / 2 : ℂ) • A := by
      rw [RCLike.real_smul_eq_coe_smul (K := ℂ)]
      norm_num
    rw [← h, map_smul]
  rw [hh, map_sub, realPartLp_translate, realPartLp_translate]
  rfl

private theorem mixedMultiplier_real (j : Free) (m : Lp ℂ 2 μT)
    (h : ∀ᵐ ω ∂environmentLaw 1,
      (multiplierField (⟨0, by decide⟩ : OrientedAxis 1) m ω).im = 0) :
    ∀ᵐ ω ∂environmentLaw 1,
      (multiplierField (⟨0, by decide⟩ : OrientedAxis 1) (mixedMultiplier j m) ω).im = 0 := by
  let i : OrientedAxis 1 := ⟨0, by decide⟩
  let F := translateLpC (unitVec j.1) (multiplierField i m)
  let B := translateLpC (-unitVec j.1) (multiplierField i m)
  rw [mixedMultiplier_field]
  filter_upwards [ae_im_translateLpC (unitVec j.1) _ h, ae_im_translateLpC (-unitVec j.1) _ h,
    Lp.coeFn_smul (1 / 2 : ℂ) (F - B), Lp.coeFn_sub F B] with ω hF hB he hS
  change (((1 / 2 : ℂ) • (F - B)) ω).im = _
  rw [he, Pi.smul_apply, hS, Pi.sub_apply, smul_eq_mul, Complex.mul_im, Complex.sub_im, hF, hB]
  norm_num

private theorem mixedMultiplier_dom (j : Free) (m : Lp ℂ 2 μT) :
    ∀ᵐ θ ∂μT,
      ‖mixedMultiplier j m θ‖ ^ 2 ≤
        2 * denom (fun _ => (1 / 2 : ℝ)) θ * ‖m θ‖ ^ 2 := by
  let F := charMul (Pi.single j 1) m
  let B := charMul (-Pi.single j 1) m
  filter_upwards [coeFn_charMul_single j m, coeFn_charMul (-Pi.single j 1) m,
    Lp.coeFn_sub F B, Lp.coeFn_smul (1 / 2 : ℂ) (F - B)] with θ h₁ h₂ h₃ h₄
  let z := fourier 1 (θ j)
  have he : mixedMultiplier j m θ = (1 / 2 : ℂ) * ((z - (starRingEnd ℂ) z) * m θ) := by
    change ((1 / 2 : ℂ) • (F - B)) θ = _
    rw [h₄, Pi.smul_apply, h₃, Pi.sub_apply, h₁, h₂, torusChar_neg, torusChar_single,
      smul_eq_mul, sub_mul]
  have hn : ‖z - (starRingEnd ℂ) z‖ ≤ 2 * ‖1 - z‖ := by
    have h : z - (starRingEnd ℂ) z = (z - 1) - ((starRingEnd ℂ) z - 1) := by ring
    rw [h]
    calc
      _ ≤ ‖z - 1‖ + ‖(starRingEnd ℂ) z - 1‖ := norm_sub_le _ _
      _ = _ := by
        have hconj : ‖(starRingEnd ℂ) z - 1‖ = ‖z - 1‖ := by
          have h' := Complex.norm_conj (z - 1)
          rw [map_sub, map_one] at h'
          exact h'
        rw [hconj, ← two_mul, norm_sub_rev z 1]
  have hd : ‖1 - z‖ ^ 2 ≤ 2 * denom (fun _ => (1 / 2 : ℝ)) θ := by
    have h : (1 / 2 : ℝ) * ‖1 - z‖ ^ 2 ≤ denom (fun _ => (1 / 2 : ℝ)) θ :=
      Finset.single_le_sum (f := fun k => (1 / 2 : ℝ) * ‖1 - fourier 1 (θ k)‖ ^ 2)
        (fun _ _ => by positivity) (Finset.mem_univ j)
    linarith only [h]
  rw [he, norm_mul, norm_mul, mul_pow, mul_pow]
  have hz := pow_le_pow_left₀ (norm_nonneg _) hn 2
  have hh : ‖(1 / 2 : ℂ)‖ ^ 2 * ‖z - (starRingEnd ℂ) z‖ ^ 2 ≤ ‖1 - z‖ ^ 2 := by
    rw [← Complex.ofReal_ofNat 2, ← Complex.ofReal_one, ← Complex.ofReal_div, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1/2)]
    have hr := mul_le_mul_of_nonneg_left hz (by norm_num : (0 : ℝ) ≤ (1 / 2) ^ 2)
    exact hr.trans_eq (by
      let a : ℝ := ‖1 - z‖
      change (1 / 2 : ℝ) ^ 2 * (2 * a) ^ 2 = a ^ 2
      ring)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hh.trans hd) (sq_nonneg _)

private noncomputable def mixedRateAt (R : ℝ) (hR : 1 ≤ R) (j : Free) : EnvL2 1 :=
  centeredAxisDifference (axialCorrectorAt R hR) j.1

/-- The sum of the mixed rate covariances on the original jump skeleton. -/
noncomputable def mixedRateSum (R : ℝ) (hR : 1 ≤ R) (j : {j : Axis // j ≠ 0}) (N : ℕ)
    (p : Environment 1 × (ℕ → Choice)) : ℝ :=
  ∑ k ∈ Finset.range N, centeredAxisDifference (axialCorrectorAt R hR) j.1 (envAtSkeleton k p)

private theorem mixedRateSum_secondMoment {R : ℝ} (hR : 1 ≤ R) (j : Free) (N : ℕ) :
    MemLp (mixedRateSum R hR j N) 2 (annealedSkeletonLaw 1 0) ∧
      (∫ p, mixedRateSum R hR j N p ^ 2 ∂annealedSkeletonLaw 1 0) ≤
        2 * Real.pi ^ 3 * N * R ^ 2 := by
  let i : OrientedAxis 1 := ⟨0, by decide⟩
  let K := ballComplCutoff (T := 2 * Real.pi)
    (fun _ : {j : Axis // j ≠ 0} => by norm_num :
      ∀ _ : {j : Axis // j ≠ 0}, 0 < (1 / 2 : ℝ))
    (inv_pos.mpr (zero_lt_one.trans_le hR))
  let u := inverseCutLp K
  have hK : ∀ θ, -θ ∈ K.set ↔ θ ∈ K.set := ballComplCutoff_neg_mem _ _
  have hreal : ∀ᵐ ω ∂environmentLaw 1, (multiplierField i u ω).im = 0 :=
    ae_im_fourierCorrector_eq_zero (i := i) K hK
  have hU : ‖u‖ ^ 2 ≤ Real.pi ^ 3 / 16 * R ^ 2 := by
    have h := (realFourierCorrector_onevar i hR).1
    change ‖realPartLp (multiplierField i u)‖ ^ 2 ≤ _ at h
    have hNorm : ‖realPartLp (multiplierField i u)‖ = ‖u‖ :=
      (norm_realPartLp_eq (multiplierField i u) hreal).trans (norm_multiplierField_eq (i := i) u)
    rwa [hNorm] at h
  let f := mixedRateAt R hR j
  have hf : f = realPartLp (multiplierField i (mixedMultiplier j u)) :=
    centeredAxisDifference_multiplierField j u
  have hplane : ∀ᵐ ω ∂environmentLaw 1, ∀ x : Lattice,
      f (translate x ω) = f (translate (liftMarkPlane (transversePart 0 x)) ω) := by
    rw [hf]
    exact ae_multiplier_plane i rfl _
  refine ⟨memLp_skeletonScenery_sum f hplane N, ?_⟩
  change (∫ p : Environment 1 × Skeleton,
    (∑ k ∈ Finset.range N, f (translate (walkState 0 p.2 k) p.1)) ^ 2 ∂annealedSkeletonLaw 1 0) ≤ _
  rw [integral_skeletonScenery_sum_sq_eq f hplane, hf]
  have h := integral_markScenery_sum_sq_spectral_le (mixedMultiplier j u) u
    (mixedMultiplier_real j u hreal) (by norm_num : (0 : ℝ) ≤ 2) (mixedMultiplier_dom j u) N
  refine h.trans ?_
  calc
    _ ≤ 16 * (N : ℝ) * 2 * (Real.pi ^ 3 / 16 * R ^ 2) := by gcongr
    _ = _ := by ring

/-- All mixed axial-transverse rate-covariance sums vanish after division
by the dyadic time scale. This is stronger than the mixed normalization
in Theorem 1.1, which has an additional square root of a logarithm. -/
theorem ae_quenched_mixedRateSum_dyadic (R : ℕ → ℝ) (hR : ∀ k, 1 ≤ R k)
    (j : {j : Axis // j ≠ 0}) (N : ℕ → ℕ) {M : ℝ} (hM : 0 ≤ M)
    (hN : ∀ᶠ k : ℕ in atTop, (N k : ℝ) ≤ M * 2 ^ k)
    (hcut : ∀ᶠ k : ℕ in atTop, R k ^ 2 ≤ (2 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2) :
    ∀ᵐ ω ∂environmentLaw 1, ∀ᵐ C ∂skeletonLaw ω 0,
      Tendsto (fun k : ℕ => mixedRateSum (R k) (hR k) j (N k) (ω,C) / (2 : ℝ) ^ k)
        atTop (𝓝 0) := by
  let X k (p : Environment 1 × Skeleton) := mixedRateSum (R k) (hR k) j (N k) p / (2 : ℝ) ^ k
  let μ := annealedSkeletonLaw 1 0
  have hI (k : ℕ) : Integrable (fun p => X k p ^ 2) μ := by
    dsimp only [X]
    simp_rw [div_pow]
    exact ((mixedRateSum_secondMoment (hR k) j (N k)).1.integrable_sq).div_const _
  let B : ℝ := 2 * Real.pi ^ 3 * M
  have hS : Summable (fun k : ℕ => B / ((k : ℝ) + 1) ^ 2) := by
    have h : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.2 (by norm_num)
    simpa only [Nat.cast_add, Nat.cast_one, mul_one_div] using ((summable_nat_add_iff 1).2 h).mul_left B
  have hSum : Summable (fun k => ∫ p, X k p ^ 2 ∂μ) := by
    apply hS.of_norm_bounded_eventually_nat
    filter_upwards [hN, hcut] with k hNk hRk
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    dsimp only [X, μ]
    simp_rw [div_pow]
    rw [integral_div]
    let T : ℝ := (2 : ℝ) ^ k
    let S : ℝ := (k : ℝ) + 1
    have hT : 0 < T := by dsimp [T]; positivity
    have hS' : 0 < S := by dsimp [S]; positivity
    have hV := (mixedRateSum_secondMoment (hR k) j (N k)).2
    change _ / T ^ 2 ≤ B / S ^ 2
    refine (div_le_div_of_nonneg_right hV (sq_nonneg _)).trans ?_
    calc
      _ ≤ (2 * Real.pi ^ 3 * (M * T) * (T / S ^ 2)) / T ^ 2 := by gcongr
      _ = _ := by dsimp only [B]; field_simp [hT.ne', hS'.ne']
  have h := ae_tendsto_zero_of_summable_secondMoment X hI hSum
  simpa only [μ, X, annealedSkeletonLaw, skeletonKernel_apply] using Measure.ae_ae_of_ae_compProd h

end OrientedLines
