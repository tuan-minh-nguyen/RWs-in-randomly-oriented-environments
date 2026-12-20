module

public import OrientedLines.Model.OneDirectionMartingaleArray
import OrientedLines.Whitt.PartialSums

/-! # From dyadic prefix estimates to actual conditional variance of the axial array -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset Set OrientedLines.Analysis
open scoped Topology
namespace OrientedLines

local instance axialArrayQVPosPeriod : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The prefix at rescaled time (t) in a deterministic skeleton row. -/
noncomputable def axialArrayPrefix (H n : ℕ) (t : ℝ) : ℕ :=
  ⌊(axialArrayLength H n : ℝ) * t⌋₊

theorem tendsto_axialArrayPrefix {H : ℕ} {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n => (axialArrayPrefix H n t : ℝ) / (2 : ℝ)^n) atTop
      (𝓝 (3 * ((H : ℝ) * t))) := by
  have hT : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  have hl := (tendsto_const_nhds (x := (3:ℝ)*((H:ℝ)*t))).sub (tendsto_inv_atTop_zero.comp hT)
  rw [sub_zero] at hl
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds (fun n => ?_) (fun n => ?_)
  · have h := Nat.lt_floor_add_one ((axialArrayLength H n : ℝ)*t)
    have hT₀ : 0 < (2:ℝ)^n := by positivity
    change 3 * ((H:ℝ)*t) - ((2:ℝ)^n)⁻¹ ≤ (axialArrayPrefix H n t : ℝ) / (2:ℝ)^n
    rw [le_div_iff₀ hT₀, sub_mul, inv_mul_cancel₀ hT₀.ne']
    unfold axialArrayPrefix axialArrayLength
    push_cast [axialArrayLength] at h ⊢
    linarith only [h]
  · have h := Nat.floor_le (show 0 ≤ (axialArrayLength H n : ℝ)*t from mul_nonneg (by positivity) ht)
    rw [div_le_iff₀ (by positivity)]
    unfold axialArrayPrefix axialArrayLength
    push_cast [axialArrayLength] at h ⊢
    linarith only [h]

theorem eventually_axialArrayPrefix {H : ℕ} (hH : 0 < H) {t : ℝ} (ht : 0 < t) :
    ∀ᶠ n : ℕ in atTop, 0 < axialArrayPrefix H n t ∧
      (axialArrayPrefix H n t : ℝ) ≤ (1 + 3 * ((H:ℝ)*t)) * (2:ℝ)^n := by
  have h := tendsto_axialArrayPrefix (H := H) ht.le
  filter_upwards [(tendsto_order.1 h).1 0 (show 0 < 3 * ((H:ℝ)*t) by positivity),
    h.eventually_lt_const (show 3 * ((H:ℝ)*t) < 1 + 3 * ((H:ℝ)*t) by linarith)]
    with n hl hu
  constructor
  · have hh : 0 < (axialArrayPrefix H n t : ℝ) := by simpa only [zero_mul] using (lt_div_iff₀ (by positivity : 0 < (2:ℝ)^n)).1 hl
    exact_mod_cast hh
  · exact ((div_lt_iff₀ (by positivity : 0 < (2:ℝ)^n)).1 hu).le

/-- The actual standardised axial array on the unit time interval. -/
noncomputable def axialMartingaleArray (ω : Environment 1) (H : ℕ) :
    Whitt.Scalar.MartDiffArray (skeletonLaw ω 0) :=
  dyadicMartingaleArray ω 0 H (axialArrayScale H)

theorem ae_quenched_axialMartingaleArray_lindeberg {H : ℕ} (hH : 0 < H) :
    ∀ᵐ ω ∂environmentLaw 1, ∀ ε, 0 < ε →
      TendstoInMeasure (skeletonLaw ω 0) (fun n => (axialMartingaleArray ω H).lindeberg n ε) atTop 0 := by
  apply ae_quenched_dyadicMartingaleArray_lindeberg 0 H _ (Real.sqrt_pos.2 (axialVarianceFactor_pos hH))
  intro n
  unfold axialArrayScale axialDyadicScale
  gcongr
  exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg _))

private theorem ae_axial_raw_condVar :
    ∀ᵐ ω ∂environmentLaw 1, ∀ᵐ p ∂skeletonLaw ω 0, ∀ n k : ℕ,
      ((skeletonLaw ω 0)[fun q => dyadicMartingaleIncrement ω 0 n k q ^ 2 | skeletonFiltration k]) p =
        correctedJumpRateProduct (axialCorrectorAt (axialDyadicRadius n) (axialDyadicRadius_ge_one n))
          (envAtSkeleton k (ω,p)) 0 0 / 3 -
          (axialLowFreqAt (axialDyadicRadius n) (axialDyadicRadius_ge_one n) (envAtSkeleton k (ω,p)) / 3)^2 := by
  let i : OrientedAxis 1 := ⟨0, by decide⟩
  have h := ae_all_iff.2 fun n : ℕ =>
    ae_condExp_correctedSkeleton_cov i rfl (ballComplCutoff (T := 2 * Real.pi)
      (fun _ : {j : Axis // j ≠ 0} => by norm_num : ∀ _ : {j : Axis // j ≠ 0}, 0 < (1 / 2 : ℝ))
      (inv_pos.mpr (zero_lt_one.trans_le (axialDyadicRadius_ge_one n))))
  filter_upwards [h] with ω hω
  have hh := ae_all_iff.2 (fun n : ℕ => ae_all_iff.2 (fun k : ℕ => hω n 0 0 k))
  filter_upwards [hh] with p hp n k
  simpa only [dyadicMartingaleIncrement, axialDyadicMartingale, axialCorrectorAt, axialLowFreqAt,
    envAtSkeleton, i, pow_two, if_true, and_self] using hp n k

theorem ae_axial_condVar_sums (H : ℕ) :
    ∀ᵐ ω ∂environmentLaw 1, ∀ᵐ p ∂skeletonLaw ω 0, ∀ n N : ℕ,
      (∑ k ∈ Finset.range N, (axialMartingaleArray ω H).condVar n k p) =
        axialPredictableVarianceSum (axialDyadicRadius n) (axialDyadicRadius_ge_one n) N (ω,p) /
          axialArrayScale H n ^ 2 := by
  filter_upwards [ae_axial_raw_condVar] with ω hω
  let A := axialMartingaleArray ω H
  have hscale (n k : ℕ) : A.condVar n k =ᵐ[skeletonLaw ω 0] fun p =>
      (axialArrayScale H n)⁻¹ ^ 2 *
        ((skeletonLaw ω 0)[fun q => dyadicMartingaleIncrement ω 0 n k q ^ 2 | skeletonFiltration k]) p := by
    unfold Whitt.Scalar.MartDiffArray.condVar A axialMartingaleArray dyadicMartingaleArray
    simp_rw [mul_pow]
    exact Whitt.Scalar.condExp_const_mul _ _
  have hh := ae_all_iff.2 (fun n : ℕ => ae_all_iff.2 (hscale n))
  filter_upwards [hω,hh] with p hp hs n N
  simp_rw [show ∀ k, (axialMartingaleArray ω H).condVar n k p = _ from fun k => hs n k, hp n]
  rw [← Finset.mul_sum, inv_pow, ← div_eq_inv_mul]
  unfold axialPredictableVarianceSum axialVarianceCorrection
  simp_rw [div_pow, Finset.sum_sub_distrib, ← Finset.sum_div]
  norm_num

theorem ae_axial_condVar_rational {H : ℕ} (hH : 0 < H) (q : ℚ) :
    ∀ᵐ ω ∂environmentLaw 1, ∀ᵐ p ∂skeletonLaw ω 0,
      0 < q → Tendsto (fun n =>
        ∑ k ∈ Finset.range (axialArrayPrefix H n q), (axialMartingaleArray ω H).condVar n k p)
        atTop (𝓝 (q:ℝ)) := by
  by_cases hq : 0 < q
  · have hq' : 0 < (q:ℝ) := by exact_mod_cast hq
    let t := (H:ℝ)*(q:ℝ)
    have ht : 0 ≤ t := by positivity
    have h := ae_quenched_axialPredictableVariance_dyadic
      axialDyadicRadius axialDyadicRadius_ge_one
      (fun n => axialArrayPrefix H n q)
      (t := t) (M := 1 + 3*t) (le_add_of_nonneg_right (by positivity))
      (eventually_axialArrayPrefix hH hq') (tendsto_axialArrayPrefix hq'.le)
      (eventually_axialDyadicRadius_sq_bounds.mono fun _ h => h.2)
      (eventually_axialDyadicRadius_sq_bounds.mono fun _ h => h.1) tendsto_log_axialDyadicRadius
    filter_upwards [h, ae_axial_condVar_sums H] with ω hω he
    filter_upwards [hω,he] with p hp hep _
    have hL := hp.div_const (axialVarianceFactor H)
    rw [show t * Real.log 2 / Real.pi / axialVarianceFactor H = (q:ℝ) by
      unfold t axialVarianceFactor
      field_simp [show (H:ℝ) ≠ 0 by positivity, (Real.log_pos (by norm_num : (1:ℝ)<2)).ne', Real.pi_pos.ne']] at hL
    refine hL.congr fun n => ?_
    rw [hep, axialArrayScale_sq, div_div, mul_comm (axialVarianceFactor H)]
  · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ h => (hq h).elim

/-- Exact conditional variances of the axial martingale array converge,
for almost every environment, at all real times in the unit interval.
A countable rational grid suffices since the variance sums are increasing. -/
theorem ae_quenched_axialMartingaleArray_qv {H : ℕ} (hH : 0 < H) :
    ∀ᵐ ω ∂environmentLaw 1, ∀ t ∈ Icc (0:ℝ) 1,
      TendstoInMeasure (skeletonLaw ω 0)
        (fun n p => ∑ k ∈ Finset.range (axialArrayPrefix H n t), (axialMartingaleArray ω H).condVar n k p)
        atTop (fun _ => t) := by
  filter_upwards [ae_all_iff.2 (ae_axial_condVar_rational hH)] with ω hω t ht
  let A := axialMartingaleArray ω H
  apply tendstoInMeasure_of_tendsto_ae
  · intro n
    apply Finset.aestronglyMeasurable_fun_sum
    intro k hk
    exact (A.stronglyMeasurable_condVar n k).mono (skeletonFiltration.le k) |>.aestronglyMeasurable
  have hpos := ae_all_iff.2 (fun n : ℕ => ae_all_iff.2 (A.condVar_nonneg n))
  filter_upwards [ae_all_iff.2 hω,hpos] with p hp hnonneg
  by_cases hz : t = 0
  · subst t
    simpa only [axialArrayPrefix, mul_zero, Nat.floor_zero, Finset.range_zero, Finset.sum_empty] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0))
  have ht₀ := lt_of_le_of_ne ht.1 (Ne.symm hz)
  let F (n : ℕ) (s : ℝ) := ∑ k ∈ Finset.range (axialArrayPrefix H n s), A.condVar n k p
  have hmono (n : ℕ) : Monotone (F n) := by
    intro a b hab
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.floor_mono
      (mul_le_mul_of_nonneg_left hab (by positivity)))) (fun k _ _ => hnonneg n k)
  change Tendsto (fun n => F n t) atTop (𝓝 t)
  refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
  · obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn (max_lt ha ht₀ : max a 0 < t)
    have hq : 0 < q := by exact_mod_cast ((le_max_right a 0).trans_lt hq₁)
    filter_upwards [(tendsto_order.1 (hp q hq)).1 a ((le_max_left a 0).trans_lt hq₁)] with n hn
    exact hn.trans_le (hmono n hq₂.le)
  · obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn hb
    have hq : 0 < q := by exact_mod_cast (ht₀.trans hq₁)
    filter_upwards [(hp q hq).eventually_lt_const hq₂] with n hn
    exact (hmono n hq₁.le).trans_lt hn

end OrientedLines
