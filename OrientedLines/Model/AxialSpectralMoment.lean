module

public import OrientedLines.Model.TransverseReturnFourier
public import OrientedLines.Analysis.FourierEnergy
import OrientedLines.Analysis.PoissonPairPolynomial
import OrientedLines.Model.PathMoments
import OrientedLines.Model.PathMean
public import OrientedLines.Model.Cases
public import Mathlib.Probability.Moments.Covariance

/-!
# Exact annealed longitudinal second moment in the one-direction model

This assertion uses the actual marked clock and does not depend on a
functional limit theorem or on martingale bracket convergence.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Set AddCircle Filter
open scoped ENNReal NNReal Topology

namespace OrientedLines

open OrientedLines.Analysis

local instance axialSpectrumPositivePeriod : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private abbrev J := {j : Axis // j ≠ 0}

private theorem hJ : Fintype.card J = 2 := by
  change Fintype.card {j : Axis // ¬ j = 0} = 2
  rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  decide

private noncomputable def lamT (θ : J → AddCircle (2 * Real.pi)) : ℝ :=
  denom (fun _ => (1 / 2 : ℝ)) θ

private noncomputable def wT (θ : J → AddCircle (2 * Real.pi)) : ℝ := 1 - lamT θ / 3

private theorem lamT_nonneg (θ : J → AddCircle (2 * Real.pi)) : 0 ≤ lamT θ := by
  unfold lamT denom
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (by norm_num) (sq_nonneg _)

private theorem lamT_le (θ : J → AddCircle (2 * Real.pi)) : lamT θ ≤ 4 := by
  unfold lamT denom
  calc
    _ ≤ ∑ _j : J, (1 / 2 : ℝ) * (2 : ℝ) ^ 2 := by
      apply Finset.sum_le_sum
      intro j _
      have hh := norm_sub_le (1 : ℂ) (fourier (T := 2 * Real.pi) 1 (θ j))
      have hz : ‖fourier (T := 2 * Real.pi) 1 (θ j)‖ = 1 :=
        by rw [fourier_apply]; exact Circle.norm_coe _
      rw [norm_one, hz] at hh
      gcongr
      simpa only [fourier_apply, one_zsmul, one_add_one_eq_two] using hh
    _ = _ := by norm_num [hJ]

private theorem abs_wT_le (θ : J → AddCircle (2 * Real.pi)) : |wT θ| ≤ 1 := by
  rw [abs_le]
  dsimp only [wT]
  constructor <;> linarith [lamT_nonneg θ, lamT_le θ]

private theorem continuous_wT : Continuous wT :=
  continuous_const.sub ((continuous_denom _).div_const _)

private theorem torus_ae_nonzero : ∀ᵐ θ ∂torusMeasure J (2 * Real.pi), θ ≠ 0 := by
  classical
  apply ae_iff.mpr
  simp only [not_ne_iff]
  change torusMeasure J (2 * Real.pi) {0} = 0
  rw [← measureReal_eq_zero_iff]
  apply le_antisymm _ (by positivity)
  let m := (torusMeasure J (2 * Real.pi)).real {0}
  by_contra! hm
  change 0 < m at hm
  let a := min 1 (2 * Real.pi * m)
  have ha : 0 < a := lt_min (by norm_num) (by positivity)
  have ha₁ : a ≤ 1 := min_le_left _ _
  let K := ballComplCutoff (T := 2 * Real.pi)
    (fun _ : J => by norm_num : ∀ _ : J, 0 < (1 / 2 : ℝ)) (Real.sqrt_pos.2 ha)
  have hsub : ({0} : Set (J → AddCircle (2 * Real.pi))) ⊆ K.setᶜ := by
    intro θ hθ
    have hθ' : θ = 0 := hθ
    subst θ
    change 0 ∉ K.set
    dsimp only [K]
    rw [ballComplCutoff_set]
    simp only [mem_ofPred_eq, Pi.zero_apply, norm_zero, zero_pow (by decide : 2 ≠ 0),
      Finset.sum_const_zero, not_le, Real.sq_sqrt ha.le]
    exact ha
  have hb : m ≤ (torusMeasure J (2 * Real.pi)).real K.setᶜ := measureReal_mono hsub
  have hk : (torusMeasure J (2 * Real.pi)).real K.setᶜ = a / (4 * Real.pi) :=
    cutoff_compl_measure_real hJ ha ha₁
  rw [hk] at hb
  have hle := (le_div_iff₀ (by positivity : 0 < 4 * Real.pi)).mp hb
  have hamin : a ≤ 2 * Real.pi * m := min_le_right _ _
  nlinarith only [hle, hamin, mul_pos Real.pi_pos hm]

private theorem integrable_div_symbol_pair_poly
    (r : ℝ≥0) (hN : Integrable (fun n : ℕ => (n : ℝ) ^ 2) (poissonMeasure r)) :
    Integrable (fun p : ℕ × (J → AddCircle (2 * Real.pi)) => pairPolynomial p.1 (wT p.2))
      ((poissonMeasure r).prod (torusMeasure J (2 * Real.pi))) := by
  have hh : Measurable (fun p : ℕ × (J → AddCircle (2 * Real.pi)) =>
      pairPolynomial p.1 (wT p.2)) := by
    refine measurable_from_prod_countable_right fun n => ?_
    dsimp only [pairPolynomial]
    exact Finset.measurable_sum _ fun l _ => Finset.measurable_sum _ fun j _ =>
      continuous_wT.measurable.pow_const _
  refine (hN.comp_fst _).mono' hh.aestronglyMeasurable (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  exact abs_pairPolynomial_le p.1 (abs_wT_le p.2)

private theorem finite_sum_pair_integral (n : ℕ) :
    (∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
      if k = l then (1 / 3 : ℝ) else
        (1 / 9 : ℝ) * transverseReturn (max k l - (min k l + 1))) =
      n / 3 + (2 / 9) *
        ∫ θ, pairPolynomial n (wT θ) ∂torusMeasure J (2 * Real.pi) := by
  classical
  let ν := torusMeasure J (2 * Real.pi)
  let G := fun k l (θ : J → AddCircle (2 * Real.pi)) => if k = l then (0 : ℝ)
    else wT θ ^ (max k l - (min k l + 1))
  have hGi (k l : ℕ) : Integrable (G k l) ν := by
    by_cases h : k = l
    · simp only [G, h]
      exact integrable_zero _ _ _
    · simp only [G, if_neg h]
      refine (integrable_const (1 : ℝ)).mono'
        (continuous_wT.measurable.pow_const _).aestronglyMeasurable
        (Filter.Eventually.of_forall fun θ => ?_)
      rw [Real.norm_eq_abs, abs_pow]
      exact pow_le_one₀ (abs_nonneg _) (abs_wT_le θ)
  have hsplit (k l : ℕ) :
      (if k = l then (1 / 3 : ℝ) else (1 / 9) *
        transverseReturn (max k l - (min k l + 1))) =
        (if k = l then 1 / 3 else 0) + (1 / 9) * ∫ θ, G k l θ ∂ν := by
    by_cases h : k = l
    · simp [G, h]
    · simp only [if_neg h, G, zero_add, transverseReturn_fourier]
      rfl
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
  have hdiag : (∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
      if k = l then (1 / 3 : ℝ) else 0) = n / 3 := by
    calc
      _ = ∑ _k ∈ Finset.range n, (1 / 3 : ℝ) := by
        apply Finset.sum_congr rfl
        intro k hk
        simp [Finset.sum_ite_eq, Finset.mem_range.mp hk]
      _ = _ := by simp [nsmul_eq_mul, div_eq_mul_inv]
  rw [hdiag]
  simp_rw [← integral_finsetSum _ fun l _ => hGi _ l]
  rw [← integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hGi k l]
  have heq (θ : J → AddCircle (2 * Real.pi)) :
      (∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, G k l θ) = 2 * pairPolynomial n (wT θ) :=
    sum_symmetric_pairPolynomial n (wT θ)
  simp_rw [heq]
  rw [integral_const_mul]
  ring

/-- Exact spectral formula for the one-direction annealed longitudinal
second moment. The value of the quotient at the zero frequency is immaterial. -/
theorem axial_secondMoment_spectral {t : ℝ} (ht : 0 ≤ t) :
    (∫ p : Environment 1 × WalkSpace,
      (continuousPath 0 p.2 t 0 : ℝ) ^ 2 ∂annealedLaw 1 0) =
      t + 2 * ∫ θ : {j : Axis // j ≠ 0} → AddCircle (2 * Real.pi),
        (Real.exp (-t * denom (fun _ => (1 / 2 : ℝ)) θ) - 1 +
          t * denom (fun _ => (1 / 2 : ℝ)) θ) /
          (denom (fun _ => (1 / 2 : ℝ)) θ) ^ 2
          ∂torusMeasure {j : Axis // j ≠ 0} (2 * Real.pi) := by
  classical
  let r : ℝ≥0 := ⟨3 * t, by positivity⟩
  let ν := torusMeasure J (2 * Real.pi)
  let P := poissonMeasure r
  let b := fun n : ℕ => ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
    if k = l then (1 / 3 : ℝ) else
      (1 / 9) * transverseReturn (max k l - (min k l + 1))
  let H := fun p : ℕ × (J → AddCircle (2 * Real.pi)) => pairPolynomial p.1 (wT p.2)
  have hN : Integrable (fun n : ℕ => (n : ℝ) ^ 2) P := by
    have hm := measurable_count t
    rw [show P = (gapLaw.map (fun g : ClockSpace => (realizedJumpClock g).count t)) from
      (map_count_eq_poisson ht).symm, integrable_map_measure (measurable_of_countable
      (fun n : ℕ => (n : ℝ) ^ 2)).aestronglyMeasurable hm.aemeasurable]
    exact (memLp_two_of_lintegral_sq _ hm (lintegral_count_sq_lt_top ht)).integrable_sq
  have hH : Integrable H (P.prod ν) := integrable_div_symbol_pair_poly r hN
  have hc : Integrable (fun n : ℕ => (n : ℝ) / 3) P := by
    refine hN.mono' (measurable_of_countable _).aestronglyMeasurable
      (Filter.Eventually.of_forall fun n => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    cases n with
    | zero => norm_num
    | succ n =>
        have h : 1 ≤ (n.succ : ℝ) := by exact_mod_cast Nat.succ_pos n
        nlinarith only [h, sq_nonneg ((n.succ : ℝ) - 1)]
  have hF : Integrable (fun n => ∫ θ, H (n, θ) ∂ν) P := hH.integral_prod_left
  rw [integral_sq_axial_eq_poisson_sum ht]
  change (∑' n : ℕ, (Real.exp (-r) * (r : ℝ) ^ n / (n.factorial : ℝ)) • b n) =
    t + 2 * ∫ θ, (Real.exp (-t * lamT θ) - 1 + t * lamT θ) / lamT θ ^ 2 ∂ν
  rw [← integral_poissonMeasure r b]
  simp_rw [b, finite_sum_pair_integral]
  change (∫ n : ℕ, (n : ℝ) / 3 + (2 / 9) * (∫ θ, H (n, θ) ∂ν) ∂P) = _
  rw [integral_add hc (hF.const_mul _), integral_const_mul, integral_div, poisson_integral_count,
    ← integral_prod H hH, integral_prod_symm H hH]
  have hr0 : (r : ℝ) = 3 * t := rfl
  have hrt : (r : ℝ) / 3 = t := by rw [hr0]; ring
  rw [hrt, ← integral_const_mul, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards [torus_ae_nonzero] with θ hθ
  have hposLam : 0 < lamT θ := denom_pos (fun _ : J => by norm_num) hθ
  have hw := poisson_integral_pairPolynomial_mul_sq r (abs_wT_le θ) hN
  change (1 - wT θ) ^ 2 * (∫ n, H (n, θ) ∂P) =
    Real.exp ((r : ℝ) * (wT θ - 1)) - 1 + (r : ℝ) * (1 - wT θ) at hw
  have h1 : 1 - wT θ = lamT θ / 3 := by simp only [wT]; ring
  have h2 : (r : ℝ) * (wT θ - 1) = -t * lamT θ := by rw [hr0]; dsimp only [wT]; ring
  have h3 : (r : ℝ) * (lamT θ / 3) = t * lamT θ := by rw [hr0]; ring
  rw [h1, h2, h3] at hw
  field_simp [hposLam.ne']
  simp only [neg_mul] at hw ⊢
  linear_combination 9 * hw

private theorem exp_neg_error_bounds {s : ℝ} (hs : 0 ≤ s) :
    0 ≤ Real.exp (-s) - 1 + s ∧ Real.exp (-s) - 1 + s ≤ s ^ 2 := by
  constructor
  · linarith only [Real.add_one_le_exp (-s)]
  · by_cases h : s ≤ 1
    · have hb := Real.abs_exp_sub_one_sub_id_le
        (x := -s) (by rw [abs_neg, abs_of_nonneg hs]; exact h)
      have hc := (le_abs_self (Real.exp (-s) - 1 - -s)).trans hb
      nlinarith only [hc]
    · have h₁ := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hs)
      nlinarith only [h₁, mul_nonneg hs (sub_nonneg.mpr (le_of_lt (lt_of_not_ge h)))]

/-- The one-direction longitudinal annealed second moment is
`(t/π) log t + O(t)`, with an explicit remainder. -/
theorem axial_secondMoment_log_bound {t : ℝ} (ht : 1 ≤ t) :
    |(∫ p : Environment 1 × WalkSpace,
      (continuousPath 0 p.2 t 0 : ℝ) ^ 2 ∂annealedLaw 1 0) -
      (t / Real.pi) * Real.log t| ≤
      (1 + Real.pi ^ 2 + 1 / (2 * Real.pi) + Real.pi ^ 3 / 8) * t := by
  classical
  let ν := torusMeasure J (2 * Real.pi)
  have hp : 0 < t := zero_lt_one.trans_le ht
  have ha : 0 < t⁻¹ := inv_pos.mpr hp
  have ha1 : t⁻¹ ≤ 1 := by simpa using inv_anti₀ zero_lt_one ht
  let K := ballComplCutoff (T := 2 * Real.pi)
    (fun _ : J => by norm_num : ∀ _ : J, 0 < (1 / 2 : ℝ)) (Real.sqrt_pos.2 ha)
  let f := fun θ => 2 * ((Real.exp (-(t * lamT θ)) - 1 + t * lamT θ) / lamT θ ^ 2)
  let G := K.set.indicator (fun θ => 2 / lamT θ)
  let B := K.set.indicator (fun θ => (lamT θ)⁻¹ ^ 2)
  let C := K.setᶜ.indicator (fun _ => 2 * t ^ 2)
  have hm : Measurable lamT := (continuous_denom _).measurable
  have hfM : Measurable f := by
    dsimp only [f]
    exact measurable_const.mul (((Real.continuous_exp.measurable.comp
      (measurable_const.mul hm).neg).sub measurable_const).add
      (measurable_const.mul hm) |>.div (hm.pow_const 2))
  have hfb (θ) : 0 ≤ f θ ∧ f θ ≤ 2 * t ^ 2 := by
    have h := exp_neg_error_bounds (mul_nonneg hp.le (lamT_nonneg θ))
    dsimp only [f]
    constructor
    · exact mul_nonneg (by norm_num) (div_nonneg h.1 (sq_nonneg _))
    · by_cases hz : lamT θ = 0
      · simp only [hz, zero_pow (by decide : 2 ≠ 0), div_zero, mul_zero]
        positivity
      · rw [← mul_div_assoc]
        apply (div_le_iff₀ (sq_pos_of_ne_zero hz)).mpr
        rw [mul_pow] at h
        nlinarith only [h.2]
  have hfi : Integrable f ν := by
    refine (integrable_const (2 * t ^ 2)).mono' hfM.aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (hfb θ).1]
    exact (hfb θ).2
  have hKpos {θ} (hθ : θ ∈ K.set) : 0 < lamT θ :=
    K.bound_pos.trans_le (K.le_denom θ hθ)
  have hKinv {θ} (hθ : θ ∈ K.set) : (lamT θ)⁻¹ ≤ K.bound⁻¹ :=
    inv_anti₀ K.bound_pos (K.le_denom θ hθ)
  have hGi : Integrable G ν := by
    refine (integrable_const (2 * K.bound⁻¹)).mono'
      ((measurable_const.div hm).indicator K.measurableSet').aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ => ?_)
    by_cases hθ : θ ∈ K.set
    · dsimp only [G]
      rw [indicator_of_mem hθ, div_eq_mul_inv, Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg (by norm_num) (inv_nonneg.mpr (hKpos hθ).le))]
      exact mul_le_mul_of_nonneg_left (hKinv hθ) (by norm_num)
    · dsimp only [G]
      rw [indicator_of_notMem hθ, norm_zero]
      exact mul_nonneg (by norm_num) (inv_nonneg.mpr K.bound_pos.le)
  have hBi : Integrable B ν := by
    refine (integrable_const (K.bound⁻¹ ^ 2)).mono'
      ((hm.inv.pow_const 2).indicator K.measurableSet').aestronglyMeasurable
      (Filter.Eventually.of_forall fun θ => ?_)
    by_cases hθ : θ ∈ K.set
    · dsimp only [B]
      rw [indicator_of_mem hθ, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (inv_nonneg.mpr (hKpos hθ).le) (hKinv hθ) 2
    · dsimp only [B]
      rw [indicator_of_notMem hθ, norm_zero]
      exact sq_nonneg _
  have hCi : Integrable C ν := (integrable_const _).indicator K.measurableSet'.compl
  have hd : ∀ θ, -2 * B θ ≤ f θ - t * G θ ∧ f θ - t * G θ ≤ C θ := by
    intro θ
    by_cases hθ : θ ∈ K.set
    · have hl := hKpos hθ
      have hE : 0 ≤ Real.exp (-(t * lamT θ)) := Real.exp_nonneg _
      have hE' : Real.exp (-(t * lamT θ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg hp.le hl.le))
      dsimp only [G, B, C, f]
      rw [indicator_of_mem hθ, indicator_of_mem hθ,
        indicator_of_notMem (show θ ∉ K.setᶜ from fun h => h hθ)]
      have hid : 2 * ((Real.exp (-(t * lamT θ)) - 1 + t * lamT θ) / lamT θ ^ 2) -
          t * (2 / lamT θ) = 2 * (Real.exp (-(t * lamT θ)) - 1) / lamT θ ^ 2 := by
        field_simp [hl.ne']
        ring
      rw [hid]
      constructor
      · rw [le_div_iff₀ (sq_pos_of_pos hl)]
        rw [show -2 * (lamT θ)⁻¹ ^ 2 * lamT θ ^ 2 = -2 by field_simp]
        linarith only [hE]
      · exact div_nonpos_of_nonpos_of_nonneg (by linarith only [hE']) (sq_nonneg _)
    · dsimp only [G, B, C]
      rw [indicator_of_notMem hθ, indicator_of_notMem hθ,
        indicator_of_mem (show θ ∈ K.setᶜ from hθ), mul_zero, mul_zero, sub_zero]
      exact hfb θ
  have hDi : Integrable (fun θ => f θ - t * G θ) ν := hfi.sub (hGi.const_mul _)
  have hlo := integral_mono (hBi.const_mul (-2 : ℝ)) hDi fun θ => (hd θ).1
  have hhi := integral_mono hDi hCi fun θ => (hd θ).2
  rw [integral_const_mul, integral_sub hfi (hGi.const_mul _),
    integral_const_mul t G] at hlo
  rw [integral_sub hfi (hGi.const_mul _), integral_const_mul t G] at hhi
  have hCint : (∫ θ, C θ ∂ν) = t / (2 * Real.pi) := by
    dsimp only [C]
    rw [integral_indicator_const _ K.measurableSet'.compl, smul_eq_mul]
    have hKmass : ν.real K.setᶜ = t⁻¹ / (4 * Real.pi) := cutoff_compl_measure_real hJ ha ha1
    rw [hKmass]
    field_simp [hp.ne', Real.pi_pos.ne']
    ring
  rw [hCint] at hhi
  have hG : 0 ≤ (∫ θ, G θ ∂ν) - Real.pi⁻¹ * Real.log t ∧
      (∫ θ, G θ ∂ν) - Real.pi⁻¹ * Real.log t ≤ Real.pi ^ 2 := by
    have h := cutoff_gradientEnergy hJ ha ha1
    dsimp only at h
    rw [show 1 / t⁻¹ = t by simp] at h
    exact h
  have hB : (∫ θ, B θ ∂ν) ≤ Real.pi ^ 3 / 16 * t := by
    have h := cutoff_inverseEnergy_le hJ ha ha1
    dsimp only at h
    rw [inv_inv] at h
    exact h
  have hGl := mul_le_mul_of_nonneg_left hG.1 hp.le
  have hGu := mul_le_mul_of_nonneg_left hG.2 hp.le
  have hBl := mul_le_mul_of_nonneg_left hB (by norm_num : (0 : ℝ) ≤ 2)
  rw [axial_secondMoment_spectral hp.le, ← integral_const_mul]
  simp_rw [neg_mul]
  change |t + (∫ θ, f θ ∂ν) - (t / Real.pi) * Real.log t| ≤ _
  rw [show t + (∫ θ, f θ ∂ν) - (t / Real.pi) * Real.log t =
     t + ((∫ θ, f θ ∂ν) - t * (∫ θ, G θ ∂ν)) +
       t * ((∫ θ, G θ ∂ν) - Real.pi⁻¹ * Real.log t) by ring]
  have hB' : - (Real.pi ^ 3 / 8 * t) ≤
      (∫ θ, f θ ∂ν) - t * (∫ θ, G θ ∂ν) := by
    linarith only [hlo, hBl]
  have htconst : (1 + Real.pi ^ 2 + 1 / (2 * Real.pi) + Real.pi ^ 3 / 8) * t =
      t + t * Real.pi ^ 2 + t / (2 * Real.pi) + Real.pi ^ 3 / 8 * t := by ring
  rw [htconst]
  apply abs_le.mpr
  constructor
  · linarith only [hB', hGl, show 0 ≤ t / (2 * Real.pi) by positivity,
      show 0 ≤ t * Real.pi ^ 2 by positivity, hp.le]
  · linarith only [hhi, hGu, show 0 ≤ Real.pi ^ 3 / 8 * t by positivity]

/-- The longitudinal entry of the annealed covariance in Theorem 1.1,
for one oriented axis, converges to `1/π`. -/
theorem axial_annealed_scaled_covariance_tendsto :
    Tendsto (fun T : ℝ≥0 =>
      cov[fun p : Environment 1 × WalkSpace =>
          scaledPath (spatialScale LineModel.one.dfix LineModel.one.logExponent T) T p.2 1 0,
        fun p : Environment 1 × WalkSpace =>
          scaledPath (spatialScale LineModel.one.dfix LineModel.one.logExponent T) T p.2 1 0;
        annealedLaw 1 0]) atTop (𝓝 Real.pi⁻¹) := by
  let c := 1 + Real.pi ^ 2 + 1 / (2 * Real.pi) + Real.pi ^ 3 / 8
  let V := fun T : ℝ≥0 => ∫ p : Environment 1 × WalkSpace,
    (continuousPath 0 p.2 T 0 : ℝ) ^ 2 ∂annealedLaw 1 0
  have hlog : Tendsto (fun T : ℝ≥0 => Real.log (T : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (NNReal.tendsto_coe_atTop.mpr tendsto_id)
  have hc : Tendsto (fun T : ℝ≥0 => c / Real.log (T : ℝ)) atTop (𝓝 0) := by
    have hconst : Tendsto (fun _ : ℝ≥0 => c) atTop (𝓝 c) := tendsto_const_nhds
    have h := hconst.mul (tendsto_inv_atTop_zero.comp hlog)
    simpa only [mul_zero, div_eq_mul_inv, Function.comp_apply] using h
  have hV : Tendsto (fun T : ℝ≥0 => V T / ((T : ℝ) * Real.log T)) atTop (𝓝 Real.pi⁻¹) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hc
    filter_upwards [eventually_ge_atTop (2 : ℝ≥0)] with T hT
    have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
    have ht : 1 < (T : ℝ) := (by norm_num : (1 : ℝ) < 2).trans_le hT'
    have hN : 0 < (T : ℝ) * Real.log T := mul_pos (zero_lt_one.trans ht) (Real.log_pos ht)
    have hM := axial_secondMoment_log_bound ht.le
    change ‖V T / ((T : ℝ) * Real.log T) - Real.pi⁻¹‖ ≤ c / Real.log T
    rw [Real.norm_eq_abs, show V T / ((T : ℝ) * Real.log T) - Real.pi⁻¹ =
      (V T - ((T : ℝ) / Real.pi) * Real.log T) / ((T : ℝ) * Real.log T) by
      field_simp [hN.ne', Real.pi_pos.ne', (Real.log_pos ht).ne'], abs_div, abs_of_pos hN]
    have hM' : |V T - ((T : ℝ) / Real.pi) * Real.log T| ≤ c * T := hM
    refine (div_le_div_of_nonneg_right hM' hN.le).trans_eq ?_
    field_simp [hN.ne', (Real.log_pos ht).ne', (zero_lt_one.trans ht).ne']
  refine hV.congr' ?_
  filter_upwards [eventually_ge_atTop (2 : ℝ≥0)] with T hT
  have hT' : (2 : ℝ) ≤ T := by exact_mod_cast hT
  have ht : 1 < (T : ℝ) := (by norm_num : (1 : ℝ) < 2).trans_le hT'
  let a := (Real.sqrt ((T : ℝ) * Real.log T))⁻¹
  have hx : (fun p : Environment 1 × WalkSpace =>
      scaledPath (spatialScale LineModel.one.dfix LineModel.one.logExponent T) T p.2 1 0) =
      fun p => a * (continuousPath 0 p.2 T 0 : ℝ) := by
    funext p
    rw [scaledPath_apply, spatialScale_one]
    simp [a]
  rw [hx]
  have hmean : (∫ p : Environment 1 × WalkSpace, a * (continuousPath 0 p.2 T 0 : ℝ)
      ∂annealedLaw 1 0) = 0 := by
    rw [integral_const_mul, integral_annealed_continuousPath T.coe_nonneg 0, mul_zero]
  rw [covariance]
  simp only [hmean, sub_zero]
  have hh : (fun p : Environment 1 × WalkSpace =>
      (a * (continuousPath 0 p.2 T 0 : ℝ)) * (a * (continuousPath 0 p.2 T 0 : ℝ))) =
      fun p => a ^ 2 * (continuousPath 0 p.2 T 0 : ℝ) ^ 2 := by funext p; ring
  rw [hh, integral_const_mul]
  change V T / ((T : ℝ) * Real.log T) = a ^ 2 * V T
  dsimp only [a]
  rw [inv_pow, Real.sq_sqrt (mul_nonneg T.coe_nonneg (Real.log_nonneg ht.le))]
  ring

end OrientedLines
