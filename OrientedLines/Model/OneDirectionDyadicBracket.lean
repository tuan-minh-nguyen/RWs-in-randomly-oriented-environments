module

public import OrientedLines.Model.OneDirectionBracketAverage
import OrientedLines.Analysis.SummableSecondMoment
import Mathlib.Analysis.PSeries

/-!
# Dyadic concentration of the centered axial rate bracket

Only (R_n^2 / 2^n) needs to be summable for this part. The centering
and the discrete martingale compensation are kept separate.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Set Filter OrientedLines.Analysis
open scoped ENNReal NNReal Topology
namespace OrientedLines

local instance dyadicBracketPositivePeriod : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The sharp-cutoff corrector for the single axial orientation. -/
noncomputable def axialCorrectorAt (R : ℝ) (hR : 1 ≤ R) : EnvL2 1 :=
  realFourierCorrector (⟨0, by decide⟩ : OrientedAxis 1) (ballComplCutoff (T := 2 * Real.pi)
    (fun _ : {j : Axis // j ≠ 0} => by norm_num :
      ∀ _ : {j : Axis // j ≠ 0}, 0 < (1 / 2 : ℝ))
    (inv_pos.mpr (zero_lt_one.trans_le hR)))

private noncomputable abbrev gradAt (R : ℝ) (hR : 1 ≤ R) (j : {j : Axis // j ≠ 0}) : EnvL2 1 :=
  transLp (unitVec j.1) (axialCorrectorAt R hR) - axialCorrectorAt R hR

private noncomputable def A₄ : ℝ :=
  96 * Real.exp (1 / 2) * (2 / Real.pi + Real.pi ^ 2) ^ 2

private noncomputable def A₂ : ℝ := 2 / Real.pi + Real.pi ^ 2

private theorem sum_gradAt_four_le {R : ℝ} (hR : 1 ≤ R) :
    (∑ j, ∫ ω, gradAt R hR j ω ^ 4 ∂environmentLaw 1) ≤ A₄ * (1 + Real.log R) ^ 2 :=
  sum_grad_four_le hR

private theorem sum_gradAt_two_le {R : ℝ} (hR : 1 ≤ R) :
    (∑ j, ‖gradAt R hR j‖ ^ 2) ≤ A₂ * (1 + Real.log R) := by
  have h := (realFourierCorrector_onevar (⟨0, by decide⟩ : OrientedAxis 1) hR).2.1.2
  change (∑ j, ‖gradAt R hR j‖ ^ 2) - 2 / Real.pi * Real.log R ≤ Real.pi ^ 2 at h
  unfold A₂
  have h₁ : 0 ≤ 2 / Real.pi := by positivity
  have h₂ : 0 ≤ Real.pi ^ 2 * Real.log R := mul_nonneg (sq_nonneg _) (Real.log_nonneg hR)
  nlinarith only [h, h₁, h₂]

/-- The centered rate bracket accumulated over the first (N) jumps. -/
noncomputable def axialCenteredRateBracketSum (R : ℝ) (hR : 1 ≤ R) (N : ℕ)
    (p : Environment 1 × (ℕ → Choice)) : ℝ :=
  ∑ k ∈ Finset.range N,
    axialCenteredRateBracket (axialCorrectorAt R hR) (translate (walkState 0 p.2 k) p.1)

private theorem integral_axialCenteredRateBracketSum_sq_bound {R : ℝ} (hR : 1 ≤ R)
    (N : ℕ) (hN : 0 < N) :
    (∫ p, axialCenteredRateBracketSum R hR N p ^ 2 ∂annealedSkeletonLaw 1 0) ≤
      2 * N * A₄ * (1 + Real.log R) ^ 2 +
        8 * N * (3 * Real.pi / 8 + 1) * (1 + Real.log N) * (Real.pi * R) ^ 2 *
          A₂ * (1 + Real.log R) := by
  refine (integral_axialCenteredRateBracket_sum_sq_le hR N hN).2.trans ?_
  have hlog : 0 ≤ 1 + Real.log N := by
    have hN' : (1 : ℝ) ≤ N := by exact_mod_cast hN
    linarith only [Real.log_nonneg hN']
  have h₄ := sum_gradAt_four_le hR
  have h₂ := sum_gradAt_two_le hR
  calc
    _ ≤ 2 * N * (A₄ * (1 + Real.log R) ^ 2) +
        8 * N * (3 * Real.pi / 8 + 1) * (1 + Real.log N) * (Real.pi * R) ^ 2 *
          (A₂ * (1 + Real.log R)) := by gcongr <;> assumption
    _ = _ := by ring

private theorem integrable_axialCenteredRateBracketSum_sq {R : ℝ} (hR : 1 ≤ R) (N : ℕ) :
    Integrable (fun p => axialCenteredRateBracketSum R hR N p ^ 2) (annealedSkeletonLaw 1 0) := by
  by_cases hN : 0 < N
  · exact (integral_axialCenteredRateBracket_sum_sq_le hR N hN).1.integrable_sq
  · have he : N = 0 := by omega
    subst N
    simp [axialCenteredRateBracketSum]

private theorem normalizedBracket_secondMoment_bound {M R : ℝ} (hM : 1 ≤ M) (hR : 1 ≤ R)
    (k N : ℕ) (hN : 0 < N) (hNT : (N : ℝ) ≤ M * 2 ^ k)
    (hRT : R ^ 2 ≤ (2 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2) :
    let A := 2 * M * A₄ * (1 + Real.log 2) ^ 2
    let B := 8 * M * (3 * Real.pi / 8 + 1) * (1 + Real.log M + Real.log 2) *
      Real.pi ^ 2 * A₂ * (1 + Real.log 2)
    (∫ p, (axialCenteredRateBracketSum R hR N p / ((2 : ℝ) ^ k * (k + 1))) ^ 2
      ∂annealedSkeletonLaw 1 0) ≤ A * (1 / 2 : ℝ) ^ k + B / ((k : ℝ) + 1) ^ 2 := by
  let T : ℝ := (2 : ℝ) ^ k
  let S : ℝ := (k : ℝ) + 1
  let A := 2 * M * A₄ * (1 + Real.log 2) ^ 2
  let B := 8 * M * (3 * Real.pi / 8 + 1) * (1 + Real.log M + Real.log 2) *
    Real.pi ^ 2 * A₂ * (1 + Real.log 2)
  have hT : 0 < T := by dsimp [T]; positivity
  have hS : 1 ≤ S := by dsimp [S]; exact le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hSpos : 0 < S := zero_lt_one.trans_le hS
  have hR' : R ≤ T := by
    have hR2 : R ≤ R ^ 2 := by nlinarith only [sq_nonneg (R - 1), hR]
    have h1 : 1 ≤ S ^ 2 := by nlinarith only [sq_nonneg (S - 1), hS]
    exact hR2.trans (hRT.trans (div_le_self hT.le h1))
  have hg : 1 + Real.log R ≤ (1 + Real.log 2) * S := by
    have h := Real.log_le_log (zero_lt_one.trans_le hR) hR'
    have hT' : Real.log T = (k : ℝ) * Real.log 2 := Real.log_pow ..
    rw [hT'] at h
    dsimp only [S]
    nlinarith only [h, Nat.cast_nonneg (α := ℝ) k,
      Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hlogN := Real.log_le_log (zero_lt_one.trans_le hN1) hNT
  rw [Real.log_mul (zero_lt_one.trans_le hM).ne' hT.ne', show Real.log T = (k : ℝ) * Real.log 2
    from Real.log_pow ..] at hlogN
  have hlgN : 1 + Real.log N ≤ (1 + Real.log M + Real.log 2) * S := by
    dsimp only [S]
    nlinarith only [hlogN, Nat.cast_nonneg (α := ℝ) k, Real.log_nonneg hM,
      Real.log_pos (by norm_num : (1 : ℝ) < 2),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) k) (Real.log_nonneg hM)]
  have hD : 0 < (T * S) ^ 2 := by positivity
  have hraw : (∫ p, axialCenteredRateBracketSum R hR N p ^ 2 ∂annealedSkeletonLaw 1 0) ≤
      T * S ^ 2 * A + T * S ^ 2 * B * R ^ 2 := by
    refine (integral_axialCenteredRateBracketSum_sq_bound hR N hN).trans ?_
    calc
      _ ≤ 2 * (M * T) * A₄ * ((1 + Real.log 2) * S) ^ 2 +
          8 * (M * T) * (3 * Real.pi / 8 + 1) * ((1 + Real.log M + Real.log 2) * S) *
            (Real.pi * R) ^ 2 * A₂ * ((1 + Real.log 2) * S) := by
        have hA₄ : 0 ≤ A₄ := by dsimp [A₄]; positivity
        have hA₂ : 0 ≤ A₂ := by dsimp [A₂]; positivity
        have hLgR : 0 ≤ 1 + Real.log R := by linarith only [Real.log_nonneg hR]
        have hLgN : 0 ≤ 1 + Real.log N := by linarith only [Real.log_nonneg hN1]
        have hLgM : 0 ≤ 1 + Real.log M + Real.log 2 := by
          linarith only [Real.log_nonneg hM, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
        gcongr
      _ = _ := by dsimp only [A, B]; ring
  change (∫ p, (axialCenteredRateBracketSum R hR N p / (T * S)) ^ 2 ∂annealedSkeletonLaw 1 0) ≤ _
  rw [show (fun p => (axialCenteredRateBracketSum R hR N p / (T * S)) ^ 2) =
    (fun p => (axialCenteredRateBracketSum R hR N p) ^ 2 / (T * S) ^ 2) from
      funext fun _ => div_pow .., integral_div]
  refine (div_le_div_of_nonneg_right hraw hD.le).trans ?_
  have hA : 0 ≤ A := by dsimp [A, A₄]; positivity
  have hB : 0 ≤ B := by
    have hLm : 0 ≤ 1 + Real.log M + Real.log 2 := by
      linarith only [Real.log_nonneg hM, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
    dsimp [B, A₂]
    positivity
  have hpow : (1 / 2 : ℝ) ^ k = T⁻¹ := by rw [one_div, inv_pow]
  rw [hpow]
  have he : (T * S ^ 2 * A + T * S ^ 2 * B * R ^ 2) / (T * S) ^ 2 =
      A * T⁻¹ + B * (R ^ 2 / T) := by
    field_simp [hT.ne', hSpos.ne']
  rw [he]
  have hb : R ^ 2 / T ≤ (S ^ 2)⁻¹ := by
    rw [div_le_iff₀ hT, ← div_eq_inv_mul]
    exact hRT
  rw [div_eq_mul_inv]
  exact add_le_add_right (mul_le_mul_of_nonneg_left hb hB) _

/-- Almost-sure quenched dyadic concentration of the centered axial bracket
on all deterministic prefixes covered by a fixed time-scale bound. The
linear interpolation and the small discrete centering term are not part of
this assertion. -/
theorem ae_quenched_centeredAxialBracket_dyadic (R : ℕ → ℝ) (hR : ∀ k, 1 ≤ R k)
    (N : ℕ → ℕ) {M : ℝ} (hM : 1 ≤ M)
    (hN : ∀ᶠ k : ℕ in atTop, 0 < N k ∧ (N k : ℝ) ≤ M * 2 ^ k)
    (hcut : ∀ᶠ k : ℕ in atTop, R k ^ 2 ≤ (2 : ℝ) ^ k / ((k : ℝ) + 1) ^ 2) :
    ∀ᵐ ω ∂environmentLaw 1, ∀ᵐ C ∂skeletonLaw ω 0,
      Tendsto (fun k : ℕ =>
        axialCenteredRateBracketSum (R k) (hR k) (N k) (ω,C) / ((2 : ℝ) ^ k * (k+1)))
        atTop (𝓝 0) := by
  let A := 2 * M * A₄ * (1 + Real.log 2) ^ 2
  let B := 8 * M * (3 * Real.pi / 8 + 1) * (1 + Real.log M + Real.log 2) *
    Real.pi ^ 2 * A₂ * (1 + Real.log 2)
  let X (k : ℕ) (p : Environment 1 × (ℕ → Choice)) :=
    axialCenteredRateBracketSum (R k) (hR k) (N k) p / ((2 : ℝ) ^ k * (k+1))
  let μ := annealedSkeletonLaw 1 0
  have hI (k : ℕ) : Integrable (fun p => X k p ^ 2) μ := by
    dsimp only [X]
    simp_rw [div_pow]
    exact (integrable_axialCenteredRateBracketSum_sq (hR k) (N k)).div_const _
  have hB : Summable (fun k : ℕ => B / ((k : ℝ) + 1) ^ 2) := by
    have h : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) :=
      Real.summable_one_div_nat_pow.2 (by norm_num)
    have h' := (summable_nat_add_iff 1).2 h
    simpa only [Nat.cast_add, Nat.cast_one, mul_one_div] using h'.mul_left B
  have hS : Summable (fun k : ℕ => A * (1 / 2 : ℝ) ^ k + B / ((k : ℝ) + 1) ^ 2) :=
    ((summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left A).add hB
  have hsum : Summable (fun k => ∫ p, X k p ^ 2 ∂μ) := by
    apply hS.of_norm_bounded_eventually_nat
    filter_upwards [hN, hcut] with k hk hc
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
    exact normalizedBracket_secondMoment_bound hM (hR k) k (N k) hk.1 hk.2 hc
  have ha := ae_tendsto_zero_of_summable_secondMoment X hI hsum
  simpa only [μ, X, annealedSkeletonLaw, skeletonKernel_apply] using
    Measure.ae_ae_of_ae_compProd ha

end OrientedLines
