module

public import OrientedLines.Model.TransversePairCount
public import OrientedLines.Analysis.CutoffMultiplier
import OrientedLines.Analysis.FourierEnergy
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Fourier inversion for the transverse mark chain

The one-step multiplier is `1 - λ/3` because an axial mark is a holding step
for the transverse walk.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Finset AddCircle
open scoped ENNReal

namespace OrientedLines

open OrientedLines.Analysis

local instance transverseReturnPositivePeriod : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private abbrev J := {j : Axis // j ≠ 0}

private theorem card_transverse : Fintype.card J = 2 := by
  change Fintype.card {j : Axis // ¬ j = 0} = 2
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  decide

theorem torusChar_add' {ι : Type*} [Fintype ι] {P : ℝ} [Fact (0 < P)]
    (a b : ι → ℤ) (θ : ι → AddCircle P) :
    torusChar (a + b) θ = torusChar a θ * torusChar b θ := by
  simp only [torusChar, Pi.add_apply, fourier_add, Finset.prod_mul_distrib]

private theorem torusChar_sum' {ι κ : Type*} [Fintype ι] {P : ℝ} [Fact (0 < P)]
    (s : Finset κ) (f : κ → ι → ℤ) (θ : ι → AddCircle P) :
    torusChar (∑ k ∈ s, f k) θ = ∏ k ∈ s, torusChar (f k) θ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk ih => rw [Finset.sum_insert hk, Finset.prod_insert hk, torusChar_add', ih]

private theorem transverseMarkChar_bool (θ : J → AddCircle (2 * Real.pi)) (j : J) :
    (∑ ε : Bool, torusChar (fun k : J => transverseMarkJump (some (j, ε)) k.1) θ) =
      2 - ((‖1 - fourier 1 (θ j)‖ ^ 2 : ℝ) : ℂ) := by
  classical
  let z := fourier (T := 2 * Real.pi) 1 (θ j)
  have hplus : (fun k : J => transverseMarkJump (some (j, true)) k.1) = Pi.single j 1 := by
    funext k
    by_cases hk : k = j
    · subst k
      simp [transverseMarkJump, spatialJump, sgn, unitVec]
    · have hne : k.1 ≠ j.1 := fun h => hk (Subtype.ext h)
      simp [transverseMarkJump, spatialJump, sgn, unitVec, Pi.single_eq_of_ne hk,
        Pi.single_eq_of_ne hne]
  have hminus : (fun k : J => transverseMarkJump (some (j, false)) k.1) = -Pi.single j 1 := by
    funext k
    by_cases hk : k = j
    · subst k
      simp [transverseMarkJump, spatialJump, sgn, unitVec]
    · have hne : k.1 ≠ j.1 := fun h => hk (Subtype.ext h)
      simp [transverseMarkJump, spatialJump, sgn, unitVec, Pi.single_eq_of_ne hk,
        Pi.single_eq_of_ne hne]
  rw [Fintype.sum_bool, hplus, hminus, torusChar_neg, torusChar_single]
  change z + (starRingEnd ℂ) z = 2 - ((‖1 - z‖ ^ 2 : ℝ) : ℂ)
  have hz : ‖z‖ = 1 := by simp [z, fourier_apply, Circle.norm_coe]
  have hmul : z * (starRingEnd ℂ) z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]
    norm_num
  have hh := conj_sub_one_mul_one_sub z
  linear_combination hh + hmul

private theorem transverseMark_charIntegral (θ : J → AddCircle (2 * Real.pi)) :
    (∫ m, torusChar (fun j : J => transverseMarkJump m j.1) θ ∂transverseMarkPMF.toMeasure) =
      (1 : ℂ) - ((denom (fun _ => (1 / 2 : ℝ)) θ : ℝ) : ℂ) / 3 := by
  classical
  rw [PMF.integral_eq_sum, Fintype.sum_option]
  have h0 : (fun j : J => transverseMarkJump none j.1) = 0 := rfl
  rw [h0, torusChar_zero, Fintype.sum_prod_type]
  have h3 : (transverseMarkPMF none).toReal = 1 / 3 := by
    change ((1 : ℝ≥0∞) / 3).toReal = _
    norm_num [ENNReal.toReal_div]
  have h6 (m : J × Bool) : (transverseMarkPMF (some m)).toReal = 1 / 6 := by
    change ((1 : ℝ≥0∞) / 6).toReal = _
    norm_num [ENNReal.toReal_div]
  simp only [h3, h6, Complex.real_smul, mul_one]
  have hs : (∑ j : J, ∑ ε : Bool,
      ((1 / 6 : ℝ) : ℂ) * torusChar (fun k : J => transverseMarkJump (some (j, ε)) k.1) θ) =
      ((1 / 6 : ℝ) : ℂ) * ∑ j : J, (2 - ((‖1 - fourier 1 (θ j)‖ ^ 2 : ℝ) : ℂ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, transverseMarkChar_bool]
  rw [hs, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, card_transverse,
    denom_eq_sum]
  simp only [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat]
  rw [← Finset.mul_sum]
  ring

/-- The characteristic function of the transverse displacement after
the first (n) original marks. -/
theorem integral_transverseMarkChar (n : ℕ)
    (θ : {j : Axis // j ≠ 0} → AddCircle (2 * Real.pi)) :
    (∫ m : ℕ → TransverseMark, torusChar (fun j : {j : Axis // j ≠ 0} =>
        ∑ k ∈ Finset.range n, transverseMarkJump (m k) j.1) θ
      ∂(Measure.infinitePi fun _ : ℕ => transverseMarkPMF.toMeasure)) =
      (1 - ((denom (fun _ => (1 / 2 : ℝ)) θ : ℝ) : ℂ) / 3) ^ n := by
  classical
  let μ := Measure.infinitePi fun _ : ℕ => transverseMarkPMF.toMeasure
  let f (m : ℕ → TransverseMark) (j : J) :=
    ∑ k ∈ Finset.range n, transverseMarkJump (m k) j.1
  have hchar (m : ℕ → TransverseMark) : torusChar (f m) θ =
      ∏ k ∈ Finset.range n, torusChar (fun j : J => transverseMarkJump (m k) j.1) θ := by
    have hh : f m = ∑ k ∈ Finset.range n, fun j : J => transverseMarkJump (m k) j.1 := by
      funext j
      rw [Finset.sum_apply]
    rw [hh, torusChar_sum']
  change (∫ m, torusChar (f m) θ ∂μ) = _
  simp_rw [hchar]
  let X := fun (k : Finset.range n) (m : ℕ → TransverseMark) =>
    torusChar (fun j : J => transverseMarkJump (m k) j.1) θ
  have hX (k : Finset.range n) : Measurable (X k) :=
    (measurable_of_countable (fun m : TransverseMark =>
      torusChar (fun j : J => transverseMarkJump m j.1) θ)).comp (measurable_pi_apply k.1)
  have hi := (iIndepFun_infinitePi (P := fun _ : ℕ => transverseMarkPMF.toMeasure)
    (X := fun _ (m : TransverseMark) => m) (fun _ => measurable_id)).precomp
      (g := fun k : Finset.range n => k.1) Subtype.val_injective
  have hiX : iIndepFun X μ := hi.comp
    (fun _ m => torusChar (fun j : J => transverseMarkJump m j.1) θ)
    (fun _ => measurable_of_countable _)
  have heq (m : ℕ → TransverseMark) : (∏ k ∈ Finset.range n,
      torusChar (fun j : J => transverseMarkJump (m k) j.1) θ) = ∏ k, X k m :=
    (Finset.prod_coe_sort (Finset.range n)
      (fun k => torusChar (fun j : J => transverseMarkJump (m k) j.1) θ)).symm
  simp_rw [heq]
  rw [hiX.integral_fun_prod_eq_prod_integral (fun k => (hX k).aestronglyMeasurable)]
  have hstep (k : Finset.range n) : (∫ m, X k m ∂μ) =
      1 - ((denom (fun _ => (1 / 2 : ℝ)) θ : ℝ) : ℂ) / 3 := by
    have hm : Measurable (fun m : TransverseMark =>
        torusChar (fun j : J => transverseMarkJump m j.1) θ) := measurable_of_countable _
    let G := fun m : TransverseMark => torusChar (fun j : J => transverseMarkJump m j.1) θ
    calc
      _ = ∫ m, G m ∂Measure.map (fun m : ℕ → TransverseMark => m k.1) μ :=
        (integral_map (μ := μ) (φ := fun m : ℕ → TransverseMark => m k.1) (f := G)
          (measurable_pi_apply k.1).aemeasurable hm.aestronglyMeasurable).symm
      _ = _ := by
        change (∫ m, G m ∂Measure.map (fun m : ℕ → TransverseMark => m k.1)
          (Measure.infinitePi fun _ : ℕ => transverseMarkPMF.toMeasure)) = _
        rw [Measure.infinitePi_map_eval]
        exact transverseMark_charIntegral θ
  simp only [hstep, Finset.prod_const, Finset.card_univ, Fintype.card_coe, Finset.card_range]

/-- The mass at a specified transverse site after (n) original marks. -/
noncomputable def transverseMarkMass (n : ℕ) (x : {j : Axis // j ≠ 0} → ℤ) : ℝ :=
  (Measure.infinitePi fun _ : ℕ => transverseMarkPMF.toMeasure).real
    {m | (fun j : {j : Axis // j ≠ 0} =>
      ∑ k ∈ Finset.range n, transverseMarkJump (m k) j.1) = x}

/-- The full Fourier inversion, retaining the phase for the endpoint. -/
theorem transverseMarkMass_fourier (n : ℕ) (x : {j : Axis // j ≠ 0} → ℤ) :
    ((transverseMarkMass n x : ℝ) : ℂ) =
      ∫ θ : {j : Axis // j ≠ 0} → AddCircle (2 * Real.pi),
        torusChar (-x) θ *
          (1 - ((denom (fun _ => (1 / 2 : ℝ)) θ : ℝ) : ℂ) / 3) ^ n
          ∂torusMeasure {j : Axis // j ≠ 0} (2 * Real.pi) := by
  classical
  let μ := Measure.infinitePi fun _ : ℕ => transverseMarkPMF.toMeasure
  let ν := torusMeasure J (2 * Real.pi)
  let f (m : ℕ → TransverseMark) (j : J) :=
    ∑ k ∈ Finset.range n, transverseMarkJump (m k) j.1
  have hfm : Measurable f := by
    refine measurable_pi_lambda _ fun j => Finset.measurable_sum _ fun k _ => ?_
    exact (measurable_of_countable (fun x => transverseMarkJump x j.1)).comp
      (measurable_pi_apply k)
  let H := fun p : (ℕ → TransverseMark) × (J → AddCircle (2 * Real.pi)) => torusChar (f p.1 - x) p.2
  have hH : Measurable H := by
    have hm : Measurable (fun p : (J → ℤ) × (J → AddCircle (2 * Real.pi)) => torusChar p.1 p.2) :=
      measurable_from_prod_countable_right fun a => (continuous_torusChar a).measurable
    change Measurable ((fun p : (J → ℤ) × (J → AddCircle (2 * Real.pi)) =>
      torusChar p.1 p.2) ∘ (fun p : (ℕ → TransverseMark) × (J → AddCircle (2 * Real.pi)) =>
        (f p.1 - x, p.2)))
    exact hm.comp (((hfm.comp measurable_fst).sub_const x).prodMk measurable_snd)
  have hHi : Integrable H (μ.prod ν) := by
    refine (integrable_const (1 : ℝ)).mono' hH.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    change ‖torusChar (f p.1 - x) p.2‖ ≤ 1
    rw [norm_torusChar]
  have hleft : ((transverseMarkMass n x : ℝ) : ℂ) = ∫ p, H p ∂μ.prod ν := by
    rw [integral_prod H hHi]
    let S := {m : ℕ → TransverseMark | f m = x}
    have hS : MeasurableSet S := hfm (measurableSet_singleton x)
    have hh : (fun m => ∫ θ, H (m, θ) ∂ν) = S.indicator (fun _ => (1 : ℂ)) := by
      funext m
      change (∫ θ, torusChar (f m - x) θ ∂ν) = _
      rw [integral_torusChar]
      simp only [S, Set.indicator, mem_ofPred_eq, sub_eq_zero]
    rw [hh, integral_indicator_const _ hS]
    simp [transverseMarkMass, S, f, μ, Complex.real_smul]
  rw [hleft, integral_prod_symm H hHi]
  apply integral_congr_ae
  filter_upwards with θ
  have hchar (m : ℕ → TransverseMark) : H (m, θ) =
      torusChar (-x) θ * torusChar (f m) θ := by
    change torusChar (f m - x) θ = _
    rw [sub_eq_neg_add, torusChar_add']
  simp_rw [hchar]
  rw [integral_const_mul, integral_transverseMarkChar]


theorem transverseMarkMass_zero (n : ℕ) : transverseMarkMass n 0 = transverseReturn n := by
  unfold transverseMarkMass transverseReturn
  congr 1
  ext m
  simp only [mem_ofPred_eq]
  constructor
  · intro h
    funext j
    by_cases hj : j = 0
    · subst j
      simp [transverseMarkJump_axial, Finset.sum_apply]
    · simpa only [Finset.sum_apply, Pi.zero_apply] using congrFun h (⟨j, hj⟩ : J)
  · intro h
    funext j
    simpa only [Finset.sum_apply, Pi.zero_apply] using congrFun h j.1

/-- The lazy transverse return probability is the normalized Fourier integral
of the corresponding power of the one-step symbol. -/
theorem transverseReturn_fourier (n : ℕ) :
    transverseReturn n =
      ∫ θ : {j : Axis // j ≠ 0} → AddCircle (2 * Real.pi),
        (1 - denom (fun _ => (1 / 2 : ℝ)) θ / 3) ^ n
          ∂torusMeasure {j : Axis // j ≠ 0} (2 * Real.pi) := by
  apply Complex.ofReal_injective
  rw [← transverseMarkMass_zero, transverseMarkMass_fourier, ← integral_complex_ofReal]
  simp only [neg_zero, torusChar_zero, one_mul]
  congr 1
  funext θ
  push_cast
  rfl

theorem transverse_denom_bounds (θ : {j : Axis // j ≠ 0} → AddCircle (2 * Real.pi)) :
    0 ≤ denom (fun _ => (1 / 2 : ℝ)) θ ∧ denom (fun _ => (1 / 2 : ℝ)) θ ≤ 4 := by
  unfold denom
  constructor
  · exact Finset.sum_nonneg fun j _ => by positivity
  · calc
      _ ≤ ∑ _j : J, (2 : ℝ) := Finset.sum_le_sum fun j _ => by
        have h : ‖(1 : ℂ) - fourier 1 (θ j)‖ ≤ 2 := by
          have hz : ‖fourier 1 (θ j)‖ = 1 := by simp [fourier_apply, Circle.norm_coe]
          simpa only [norm_one, hz, one_add_one_eq_two] using norm_sub_le (1 : ℂ) (fourier 1 (θ j))
        nlinarith only [h, norm_nonneg ((1 : ℂ) - fourier 1 (θ j)),
          mul_nonneg (sub_nonneg.mpr h) (by positivity : 0 ≤ 2 + ‖(1 : ℂ) - fourier 1 (θ j)‖)]
      _ = _ := by norm_num [card_transverse]

private theorem abs_symbol_pow_le (n : ℕ) {a : ℝ} (ha4 : a ≤ 4) :
    |1 - a / 3| ^ n ≤ Real.exp (-(n : ℝ) / 3 * a) + (1 / 3 : ℝ) ^ n := by
  by_cases h : a ≤ 3
  · have h₀ : 0 ≤ 1 - a / 3 := by linarith
    have h₁ : 1 - a / 3 ≤ Real.exp (-a / 3) := by
      simpa only [sub_eq_neg_add, neg_div] using Real.add_one_le_exp (-a / 3)
    rw [abs_of_nonneg h₀]
    have hh := pow_le_pow_left₀ h₀ h₁ n
    rw [← Real.exp_nat_mul, show (n : ℝ) * (-a / 3) = -(n : ℝ) / 3 * a by ring] at hh
    exact hh.trans (le_add_of_nonneg_right (by positivity))
  · have h₀ : 1 - a / 3 ≤ 0 := by linarith only [lt_of_not_ge h]
    rw [abs_of_nonpos h₀]
    exact (pow_le_pow_left₀ (neg_nonneg.mpr h₀) (by linarith only [ha4]) _).trans
      (le_add_of_nonneg_left (Real.exp_nonneg _))

/-- A heat bound uniform in the endpoint for the actual transverse mark
chain. The extra geometric term accounts for the negative part of the
discrete one-step multiplier. -/
theorem transverseMarkMass_le (n : ℕ) (hn : 0 < n) (x : {j : Axis // j ≠ 0} → ℤ) :
    transverseMarkMass n x ≤ (3 * Real.pi) / (8 * n) + (1 / 3 : ℝ) ^ n := by
  let ν := torusMeasure J (2 * Real.pi)
  let lambdaSym := fun θ : J → AddCircle (2 * Real.pi) => denom (fun _ => (1 / 2 : ℝ)) θ
  let f := fun θ : J → AddCircle (2 * Real.pi) =>
    torusChar (-x) θ * (1 - (lambdaSym θ : ℂ) / 3) ^ n
  have hrepr : (transverseMarkMass n x : ℂ) = ∫ θ, f θ ∂ν := transverseMarkMass_fourier n x
  have hleft : transverseMarkMass n x ≤ ∫ θ, ‖f θ‖ ∂ν := by
    calc
      _ = ‖(transverseMarkMass n x : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ transverseMarkMass n x from ENNReal.toReal_nonneg)]
      _ ≤ _ := by rw [hrepr]; exact norm_integral_le_integral_norm f
  have hnorm (θ : J → AddCircle (2 * Real.pi)) :
      ‖f θ‖ = |1 - lambdaSym θ / 3| ^ n := by
    dsimp only [f]
    rw [norm_mul, norm_torusChar, one_mul, norm_pow, ← Complex.ofReal_ofNat 3,
      ← Complex.ofReal_div, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs]
  have hfc : Continuous f :=
    (continuous_torusChar _).mul
      ((continuous_const.sub ((Complex.continuous_ofReal.comp (continuous_denom _)).div_const 3)).pow n)
  have hfi : Integrable (fun θ => ‖f θ‖) ν := by
    refine Integrable.of_bound hfc.norm.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun θ => ?_)
    rw [norm_norm, hnorm]
    have h := transverse_denom_bounds θ
    change 0 ≤ lambdaSym θ ∧ lambdaSym θ ≤ 4 at h
    have hA : |1 - lambdaSym θ / 3| ≤ 1 := abs_le.mpr ⟨by linarith [h.2], by linarith [h.1]⟩
    exact (pow_le_pow_left₀ (abs_nonneg _) hA n).trans_eq (one_pow n)
  have hei : Integrable (fun θ => Real.exp (-(n : ℝ) / 3 * lambdaSym θ)) ν := by
    refine Integrable.of_bound (Real.continuous_exp.comp
      (continuous_const.mul (continuous_denom _))).aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun θ => ?_)
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff]
    have h := (transverse_denom_bounds θ).1
    change 0 ≤ lambdaSym θ at h
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by norm_num)) h
  apply hleft.trans
  calc
    _ ≤ ∫ θ, Real.exp (-(n : ℝ) / 3 * lambdaSym θ) + (1 / 3 : ℝ) ^ n ∂ν :=
      integral_mono hfi (hei.add (integrable_const _)) fun θ => by
        rw [hnorm]
        exact abs_symbol_pow_le n (transverse_denom_bounds θ).2
    _ = (∫ θ, Real.exp (-(n : ℝ) / 3 * lambdaSym θ) ∂ν) + (1 / 3 : ℝ) ^ n := by
      rw [integral_add hei (integrable_const _)]
      simp
    _ ≤ _ := by
      have ht : 0 < (n : ℝ) / 3 := by positivity
      have h := transverse_heat_integral_le (t := (n : ℝ) / 3) card_transverse ht
      rw [← neg_div] at h
      apply add_le_add_left _ _
      refine h.trans_eq ?_
      ring

end OrientedLines
