module

public import OrientedLines.Model.OneDirectionResidualMoments
public import OrientedLines.Model.OneDirectionCutoffSchedule
import OrientedLines.Analysis.DyadicEighthMaximal
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Analysis.PSeries

/-!
# Uniform removal of the low-frequency drift on the actual skeleton

A fourth-moment estimate for heat pairs gives an eighth-moment
estimate for every translated block. The dyadic maximal inequality
then gives a summable bound, uniformly up to each fixed multiple of
the dyadic time scale.
-/

@[expose] public section
open MeasureTheory Filter Finset Set
open scoped ENNReal Topology BigOperators
namespace OrientedLines

private abbrev Ω := Environment 1 × (ℕ → Choice)
private noncomputable abbrev μ := annealedSkeletonLaw 1 0
private noncomputable def B (b : ℕ) : ℝ :=
  (3 * Real.pi / 8 + 1) * (17 + Real.log (1 + (2 : ℝ)^b))

private theorem B_nonneg (b : ℕ) : 0 ≤ B b := by
  unfold B
  have h : 0 ≤ Real.log (1 + (2 : ℝ)^b) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  positivity

private theorem heatFactor_le (n b L : ℕ) (hL : L ≤ 2^(n+b)) :
    let q := (lowFreqHeatTime (axialDyadicRadius n) : ℝ)
    (3 * Real.pi / 8 + 1) * (q⁻¹ + Real.log (1 + (L : ℝ) / q)) ≤
      B b * Real.sqrt (Real.sqrt ((n : ℝ)+1)) := by
  let S := (n : ℝ)+1
  let q := (lowFreqHeatTime (axialDyadicRadius n) : ℝ)
  let Q := Real.sqrt (Real.sqrt S)
  have hS : 1 ≤ S := le_add_of_nonneg_left (Nat.cast_nonneg _)
  have hS₀ : 0 < S := zero_lt_one.trans_le hS
  have hQ : 1 ≤ Q := by
    dsimp [Q]
    have h : 1 ≤ Real.sqrt S := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hS
    simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt h
  have hQ₀ : 0 < Q := zero_lt_one.trans_le hQ
  have hlogQ : Real.log Q = Real.log S / 4 := by
    dsimp [Q]
    rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hS₀.le]
    ring
  have hlog : Real.log S ≤ 4 * Q := by
    linarith only [Real.log_le_sub_one_of_pos hQ₀, hlogQ]
  have hqR : axialDyadicRadius n ^ 2 ≤ q := by
    unfold q lowFreqHeatTime
    rw [Nat.cast_mul, Nat.cast_ofNat]
    exact (Nat.le_ceil _).trans (by linarith [Nat.cast_nonneg (α := ℝ) ⌈axialDyadicRadius n ^ 2⌉₊])
  have hq : 1 ≤ q :=
    ((by norm_num : (1 : ℝ)^2 = 1) ▸
      pow_le_pow_left₀ zero_le_one (axialDyadicRadius_ge_one n) 2).trans hqR
  have hq₀ : 0 < q := zero_lt_one.trans_le hq
  have hqinv : q⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hq
  have hLS : (L : ℝ) ≤ (2 : ℝ)^n * 2^b := by
    rw [← pow_add]
    exact_mod_cast hL
  have hqS : (2 : ℝ)^n ≤ q * S^4 :=
    (div_le_iff₀ (pow_pos hS₀ 4)).1 ((axialDyadicRadius_sq_lower n).trans hqR)
  have hratio : (L : ℝ) / q ≤ (2 : ℝ)^b * S^4 := by
    rw [div_le_iff₀ hq₀]
    calc
      _ ≤ (2 : ℝ)^n * 2^b := hLS
      _ ≤ q * S^4 * 2^b := mul_le_mul_of_nonneg_right hqS (by positivity)
      _ = _ := by ring
  have hS4 : 1 ≤ S^4 := one_le_pow₀ hS
  have htotal : 1 + (L : ℝ)/q ≤ (1 + (2 : ℝ)^b) * S^4 := by
    rw [add_mul, one_mul]
    exact add_le_add hS4 hratio
  have hlog2 := Real.log_le_log (by positivity : 0 < 1 + (L : ℝ)/q) htotal
  rw [Real.log_mul (by positivity : 1 + (2 : ℝ)^b ≠ 0) (pow_pos hS₀ 4).ne',
    Real.log_pow] at hlog2
  have hb : 0 ≤ Real.log (1 + (2 : ℝ)^b) :=
    Real.log_nonneg (le_add_of_nonneg_right (by positivity))
  change (3 * Real.pi / 8 + 1) * (q⁻¹ + Real.log (1 + (L : ℝ) / q)) ≤ B b * Q
  unfold B
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh := mul_le_mul_of_nonneg_left hQ (show 0 ≤ 1 + Real.log (1+(2:ℝ)^b) by linarith)
  nlinarith only [hqinv, hlog2, hlog, hh]

/-- Partial sums of the low-frequency field of the original walk. -/
noncomputable def axialResidualSum (n N : ℕ) (p : Environment 1 × (ℕ → Choice)) : ℝ :=
  ∑ k ∈ Finset.range N,
    axialLowFreqAt (axialDyadicRadius n) (axialDyadicRadius_ge_one n) (envAtSkeleton k p)

private lemma axialResidualSum_add_sub (n a L : ℕ) (p : Ω) :
    axialResidualSum n (a+L) p - axialResidualSum n a p =
      ∑ k ∈ Finset.range L,
        axialLowFreqAt (axialDyadicRadius n) (axialDyadicRadius_ge_one n) (envAtSkeleton (a+k) p) := by
  unfold axialResidualSum
  rw [Finset.sum_range_add, add_sub_cancel_left]

private noncomputable def C : ℝ :=
  2 * Real.exp (1/2) * ((8:ℕ).factorial : ℝ) * 81 * 384

private theorem C_nonneg : 0 ≤ C := by unfold C; positivity

private lemma fourth_sqrt_sqrt (S : ℝ) (hS : 0 ≤ S) :
    (Real.sqrt (Real.sqrt S))^4 = S := by
  rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt hS]

private theorem integral_residual_block_le (n b a L : ℕ) (hL : L ≤ 2^(n+b)) :
    (∫ p, (axialResidualSum n (a+L) p - axialResidualSum n a p)^8 ∂μ) ≤
      (C * B b^4 * ((n : ℝ)+1)) * (L : ℝ)^4 := by
  simp_rw [axialResidualSum_add_sub]
  have h := integral_skeletonResidual_block_eight_le (axialDyadicRadius_ge_one n) a L
  dsimp only at h
  refine h.trans ?_
  have hh := pow_le_pow_left₀ (show 0 ≤ (3 * Real.pi / 8 + 1) *
    ((lowFreqHeatTime (axialDyadicRadius n) : ℝ)⁻¹ +
      Real.log (1 + (L : ℝ) / (lowFreqHeatTime (axialDyadicRadius n) : ℝ))) by
      apply mul_nonneg (by positivity)
      exact add_nonneg (by positivity) (Real.log_nonneg (by
        exact le_add_of_nonneg_right (by positivity)))) (heatFactor_le n b L hL) 4
  rw [mul_pow (B b), fourth_sqrt_sqrt _ (by positivity)] at hh
  exact (mul_le_mul_of_nonneg_left hh (show 0 ≤ C*(L:ℝ)^4 by positivity [C_nonneg])).trans_eq (by ring)

private noncomputable def normTime (n : ℕ) : ℝ :=
  Real.sqrt ((2 : ℝ)^n * ((n : ℝ)+1))

private noncomputable def bad (n b : ℕ) (ε : ℝ) : Set Ω :=
  { p | ∃ k ≤ 2^(n+b), ε * normTime n ≤ |axialResidualSum n k p| }

private theorem measure_bad_le (n b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    μ (bad n b ε) ≤ ENNReal.ofReal
      ((2 * 8^8 * C * B b^4 * ((2 : ℝ)^b)^4 / ε^8) / ((n : ℝ)+1)^3) := by
  have hN : 0 < normTime n := by unfold normTime; positivity
  let A := C * B b^4 * ((n:ℝ)+1)
  have hA : 0 ≤ A := by
    dsimp only [A]
    positivity [C_nonneg, B_nonneg b]
  have h := OrientedLines.Analysis.measure_max_dyadic_eight_le μ (axialResidualSum n)
    (n+b) hA (mul_pos hε hN)
    (fun j hj i hi => by
      rw [Nat.succ_mul]
      simp_rw [axialResidualSum_add_sub]
      exact integrable_skeletonResidual_block_eight (axialDyadicRadius_ge_one n) _ _)
    (fun j hj i hi => by
      rw [Nat.succ_mul]
      have hh := integral_residual_block_le n b (i*2^(n+b-j)) (2^(n+b-j))
        (Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _))
      push_cast at hh
      exact hh)
  have hzero (p : Ω) : axialResidualSum n 0 p = 0 := by simp [axialResidualSum]
  simp_rw [hzero, sub_zero] at h
  refine h.trans_eq ?_
  congr 1
  have hn : ((n : ℝ)+1) ≠ 0 := by positivity
  have htwo : (2 : ℝ)^n ≠ 0 := by positivity
  have hN₈ : normTime n ^ 8 = (((2 : ℝ)^n) * ((n : ℝ)+1))^4 := by
    unfold normTime
    rw [show (8 : ℕ) = 2*4 by decide, pow_mul, Real.sq_sqrt (by positivity)]
  rw [mul_pow, hN₈, pow_add]
  dsimp only [A]
  field_simp [hε.ne', hn, htwo]

private theorem ae_residual_lt (b : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᵐ p : Ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ k ≤ 2^(n+b),
      |axialResidualSum n k p| < ε * normTime n := by
  let K := 2 * 8^8 * C * B b^4 * ((2 : ℝ)^b)^4 / ε^8
  have hK : 0 ≤ K := by
    dsimp only [K]
    positivity [C_nonneg, B_nonneg b]
  have hmain : Summable (fun n : ℕ => K / ((n : ℝ)+1)^3) := by
    have h : Summable (fun n : ℕ => 1 / (n : ℝ)^3) :=
      (Real.summable_one_div_nat_pow).2 (by norm_num)
    simpa only [Nat.cast_add, Nat.cast_one, mul_one_div] using
      ((summable_nat_add_iff 1).2 h).mul_left K
  have hSum : (∑' n, μ (bad n b ε)) ≠ ∞ := by
    have hreal : Summable (fun n => (μ (bad n b ε)).toReal) := by
      apply hmain.of_norm_bounded_eventually_nat
      exact Eventually.of_forall fun n => by
        rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (measure_bad_le n b hε)).trans_eq
          (ENNReal.toReal_ofReal (by positivity))
    have h := hreal.tsum_ofReal_lt_top
    simp_rw [ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
    exact h.ne
  filter_upwards [ae_eventually_notMem hSum] with p hp
  filter_upwards [hp] with n hn k hk
  exact lt_of_not_ge fun h => hn ⟨k, hk, h⟩

/-- Almost sure compact-horizon removal of the residual on the original
quenched skeleton, with one exceptional set for every dyadic horizon. -/
theorem ae_quenched_axialResidualSum_dyadic :
    ∀ᵐ ω ∂environmentLaw 1, ∀ᵐ c ∂skeletonLaw ω 0,
      ∀ b : ℕ, ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ k ≤ 2^(n+b),
        |axialResidualSum n k (ω,c)| < ε * Real.sqrt ((2 : ℝ)^n * ((n : ℝ)+1)) := by
  have h := ae_all_iff.2 (fun b : ℕ => ae_all_iff.2 (fun j : ℕ =>
    ae_residual_lt b (ε := 1 / ((j : ℝ)+1)) (by positivity)))
  have hh : ∀ᵐ p : Ω ∂μ, ∀ b : ℕ, ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop, ∀ k ≤ 2^(n+b),
      |axialResidualSum n k p| < ε * Real.sqrt ((2 : ℝ)^n * ((n : ℝ)+1)) := by
    filter_upwards [h] with p hp b ε hε
    obtain ⟨j, hj⟩ := exists_nat_gt (1/ε)
    have hεj : 1 / ((j : ℝ)+1) ≤ ε := by
      apply (div_le_iff₀ (by positivity)).2
      have h' := (div_lt_iff₀ hε).1 hj
      nlinarith only [h']
    filter_upwards [hp b j] with n hn k hk
    exact (hn k hk).trans_le (mul_le_mul_of_nonneg_right hεj (by unfold normTime; positivity))
  simpa only [μ, annealedSkeletonLaw, skeletonKernel_apply] using Measure.ae_ae_of_ae_compProd hh

end OrientedLines
