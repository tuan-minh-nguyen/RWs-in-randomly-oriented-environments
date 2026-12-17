module

public import Mathlib.Probability.BorelCantelli
public import Mathlib.Probability.CDF
public import OrientedLines.Model.Walk

/-!
# The holding times form a clock almost surely

The holding times of the walk are independent exponential variables of rate three. Almost
surely they are positive and their sum diverges, so that their partial sums form a
`JumpClock`. Consequently the alternative clock in the definition of `realizedJumpClock`
is used only on a null set.
-/

@[expose] public section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace OrientedLines

noncomputable section

local instance : IsProbabilityMeasure (expMeasure (3 : ℝ)) :=
  isProbabilityMeasure_expMeasure (by norm_num)

lemma expMeasure_three_Iic_zero : expMeasure (3 : ℝ) (Iic 0) = 0 := by
  rw [← ofReal_cdf, cdf_expMeasure_eq (by norm_num)]
  simp

lemma expMeasure_three_Ioi_one_ne_zero : expMeasure (3 : ℝ) (Ioi 1) ≠ 0 := by
  rw [← compl_Iic, measure_compl measurableSet_Iic (measure_ne_top _ _), measure_univ,
    ← ofReal_cdf, cdf_expMeasure_eq (by norm_num)]
  have h : ENNReal.ofReal (1 - Real.exp (-(3 * 1))) < 1 := by
    rw [← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by
      have := Real.exp_pos (-(3 * 1)); linarith)
  simpa using (tsub_pos_of_lt h).ne'

/-- Each holding time has the exponential law of rate three. -/
theorem map_eval_gapLaw (n : ℕ) : gapLaw.map (fun g : ClockSpace => g n) = expMeasure (3 : ℝ) :=
  (measurePreserving_eval_infinitePi (fun _ : ℕ => expMeasure (3 : ℝ)) n).map_eq

/-- Almost surely every holding time is positive. -/
theorem ae_gap_pos : ∀ᵐ g ∂gapLaw, ∀ n, 0 < g n := by
  rw [ae_all_iff]
  intro n
  have h : gapLaw ((fun g : ClockSpace => g n) ⁻¹' Iic 0) = 0 := by
    rw [← Measure.map_apply (measurable_pi_apply n) measurableSet_Iic, map_eval_gapLaw,
      expMeasure_three_Iic_zero]
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp h] with g hg
  simpa using hg

/-- Almost surely infinitely many holding times exceed one. -/
theorem ae_frequently_one_lt_gap : ∀ᵐ g ∂gapLaw, ∃ᶠ n in atTop, 1 < g n := by
  let A : ℕ → Set ClockSpace := fun n => (fun g => g n) ⁻¹' Ioi 1
  have hA : ∀ n, MeasurableSet (A n) :=
    fun n => measurableSet_Ioi.preimage (measurable_pi_apply n)
  have hind : iIndepSet A gapLaw := by
    rw [iIndepSet_iff_meas_biInter hA]
    intro S
    exact (iIndepFun_infinitePi (P := fun _ : ℕ => expMeasure (3 : ℝ))
      (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)).measure_inter_preimage_eq_mul S
        (sets := fun _ => Ioi (1 : ℝ)) (fun _ _ => measurableSet_Ioi)
  have hmeas : ∀ n, gapLaw (A n) = expMeasure (3 : ℝ) (Ioi 1) := fun n => by
    rw [← Measure.map_apply (measurable_pi_apply n) measurableSet_Ioi, map_eval_gapLaw]
  have hsum : ∑' n, gapLaw (A n) = ∞ := by
    simp_rw [hmeas]
    exact ENNReal.tsum_const_eq_top_of_ne_zero expMeasure_three_Ioi_one_ne_zero
  have h1 : gapLaw (limsup A atTop) = 1 := measure_limsup_eq_one hA hind hsum
  have hae : ∀ᵐ g ∂gapLaw, g ∈ limsup A atTop := by
    rw [ae_iff]
    have hm : MeasurableSet (limsup A atTop) := MeasurableSet.measurableSet_limsup hA
    have := prob_compl_eq_zero_iff hm |>.mpr h1
    simpa [compl_def] using this
  filter_upwards [hae] with g hg
  exact (mem_limsup_iff_frequently_mem).mp hg

lemma arrivalTime_add_le {g : ClockSpace} (hg : ∀ n, 0 < g n) {n m : ℕ} (hnm : n < m) :
    arrivalTime g n + g m ≤ arrivalTime g m := by
  induction m, hnm using Nat.le_induction with
  | base => rw [arrivalTime_succ]
  | succ m _ ih =>
      rw [arrivalTime_succ]
      have := hg m
      linarith

/-- Positive holding times infinitely many of which exceed one form a clock. -/
theorem goodGaps_of_pos_of_frequently {g : ClockSpace} (hpos : ∀ n, 0 < g n)
    (hfreq : ∃ᶠ n in atTop, 1 < g n) : GoodGaps g where
  positive := hpos
  unbounded := by
    have hnat : ∀ k : ℕ, ∃ n, (k : ℝ) < arrivalTime g n := by
      intro k
      induction k with
      | zero => exact ⟨0, by simpa using hpos 0⟩
      | succ k ih =>
          obtain ⟨n, hn⟩ := ih
          obtain ⟨m, hm, hgm⟩ := (frequently_atTop.mp hfreq) (n + 1)
          refine ⟨m, ?_⟩
          have := arrivalTime_add_le hpos (Nat.lt_of_succ_le hm)
          push_cast
          linarith
    intro t
    obtain ⟨k, hk⟩ := exists_nat_gt t
    obtain ⟨n, hn⟩ := hnat k
    exact ⟨n, hk.trans hn⟩

/-- **The holding times form a clock almost surely.** -/
theorem ae_goodGaps : ∀ᵐ g ∂gapLaw, GoodGaps g := by
  filter_upwards [ae_gap_pos, ae_frequently_one_lt_gap] with g hpos hfreq
  exact goodGaps_of_pos_of_frequently hpos hfreq

/-- Under the quenched law the holding times form a clock almost surely. -/
theorem ae_goodGaps_quenchedLaw {dfix : ℕ} (ω : Environment dfix) (start : Lattice) :
    ∀ᵐ z ∂quenchedLaw ω start, GoodGaps z.1 := by
  have h : ∀ᵐ g ∂(quenchedLaw ω start).map Prod.fst, GoodGaps g := by
    rw [quenchedLaw, Measure.map_fst_prod]
    simpa using ae_goodGaps
  exact ae_of_ae_map measurable_fst.aemeasurable h

end

end OrientedLines
