module

public import OrientedLines.Model.StationaryRewardCompensation
public import OrientedLines.Model.WalkRewardMartingale

/-! # Martingales for integrable stationary jump rewards -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal

namespace OrientedLines

variable {dfix : ℕ}

/-- Rate of a stationary reward at the origin. -/
noncomputable def stationaryRewardRate (r : Environment dfix → Choice → ℝ)
    (ω : Environment dfix) : ℝ := rewardRate ω (fun _ c => r ω c) 0

theorem rewardRate_translate (r : Environment dfix → Choice → ℝ)
    (ω : Environment dfix) (x : Lattice) :
    rewardRate ω (fun y c => r (translate y ω) c) x =
      stationaryRewardRate r (translate x ω) := by
  simp only [stationaryRewardRate,rewardRate,jumpRate_translate,add_zero]

theorem measurable_stationaryRewardRate (r : Environment dfix → Choice → ℝ)
    (hm : ∀ c, Measurable (fun ω => r ω c)) : Measurable (stationaryRewardRate r) := by
  unfold stationaryRewardRate rewardRate
  exact
  Finset.measurable_sum _ fun c _ => (measurable_jumpRate 0 c).mul (hm c)

/-- Integrability of the occupation integral for almost every environment,
simultaneously for all real nonnegative times. -/
theorem ae_integrable_stationary_nonneg_rate (r : Environment dfix → Choice → ℝ)
    (hr : ∀ ω c,0≤r ω c) (hm : ∀ c,Measurable (fun ω => r ω c))
    (hI : (∫⁻ ω, ENNReal.ofReal (stationaryRewardRate r ω) ∂environmentLaw dfix) ≠ ⊤) :
    ∀ᵐ ω ∂environmentLaw dfix, ∀ t : ℝ≥0,
      Integrable (walkOccupation (rewardRate ω (fun x c => r (translate x ω) c)) t)
        (quenchedLaw ω 0) := by
  let f : Environment dfix → ℝ≥0∞ := fun ω => ENNReal.ofReal (stationaryRewardRate r ω)
  have hf : Measurable f := ENNReal.measurable_ofReal.comp (measurable_stationaryRewardRate r hm)
  have hn (n : ℕ) : ∀ᵐ ω ∂environmentLaw dfix,
      (∫⁻ z, ENNReal.ofReal (walkOccupation
        (rewardRate ω (fun x c => r (translate x ω) c)) (n:ℝ≥0) z) ∂quenchedLaw ω 0) < ⊤ := by
    let H : Environment dfix × WalkSpace → ℝ≥0∞ := fun q => ∑' k,
      holdDuring 0 (n:ℝ) k q.2.1 * f (annealedEnvAtJump k q)
    have hH : Measurable H := Measurable.tsum fun k =>
      (((measurable_holdDuring 0 (n:ℝ) k).comp measurable_fst).comp measurable_snd).mul
        (hf.comp (measurable_annealedEnvAtJump k))
    have hfin : (∫⁻ q,H q ∂annealedLaw dfix 0) < ⊤ := by
      change (∫⁻ q, ∑' k, holdDuring 0 (n:ℝ) k q.2.1 *
        f (annealedEnvAtJump k q) ∂annealedLaw dfix 0) < ⊤
      rw [lintegral_stationary_holds f hf (by simp) (by positivity)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hI.lt_top
    rw [lintegral_annealedLaw 0 H hH] at hfin
    have hmeas : Measurable (fun ω => ∫⁻ z,H (ω,z) ∂quenchedLaw ω 0) := by
      simp_rw [← quenchedKernel_apply]
      exact hH.lintegral_kernel_prod_right
    filter_upwards [ae_lt_top hmeas hfin.ne] with ω hω
    have he : (∫⁻ z, ENNReal.ofReal (walkOccupation
        (rewardRate ω (fun x c => r (translate x ω) c)) (n:ℝ≥0) z) ∂quenchedLaw ω 0) =
        ∫⁻ z,H (ω,z) ∂quenchedLaw ω 0 := by
      apply lintegral_congr_ae
      filter_upwards [ae_goodGaps_quenchedLaw ω 0] with z hz
      have h := ofReal_walkOccupation_sub (rewardRate ω (fun x c => r (translate x ω) c))
        (rewardRate_nonneg ω _ (fun x c => hr _ _)) (s:=0) (t:=(n:ℝ≥0)) (by positivity) z hz
      rw [walkOccupation_zero,sub_zero] at h
      rw [h]
      apply tsum_congr
      intro k
      dsimp only [H,f,annealedEnvAtJump]
      rw [rewardRate_translate,mul_comm]
      simp
    exact he ▸ hω
  filter_upwards [ae_all_iff.2 hn] with ω hω
  intro t
  let R := rewardRate ω (fun x c => r (translate x ω) c)
  have hR := rewardRate_nonneg ω (fun x c => r (translate x ω) c) (fun x c => hr _ _)
  have hp : 0 ≤ᵐ[quenchedLaw ω 0] walkOccupation R t := Eventually.of_forall fun z => by
    change 0 ≤ walkOccupation R t z
    simpa only [walkOccupation_zero] using walkOccupation_mono R hR (show (0:ℝ≥0)≤t from bot_le) z
  obtain ⟨n,hn⟩ := exists_nat_gt (t:ℝ)
  have htn : t≤(n:ℝ≥0) := by exact_mod_cast hn.le
  have hfin : (∫⁻ z,ENNReal.ofReal (walkOccupation R t z) ∂quenchedLaw ω 0) ≠ ⊤ :=
    (lt_of_le_of_lt (lintegral_mono fun z => ENNReal.ofReal_le_ofReal
      (walkOccupation_mono R hR htn z)) (hω n)).ne
  exact (lintegral_ofReal_ne_top_iff_integrable
    ((measurable_history_occupation R t).mono (walkHistoryFiltration.le t) le_rfl).aestronglyMeasurable
    hp).1 hfin


theorem integrable_stationaryRewardRate_nonneg (r : Environment dfix → Choice → ℝ)
    (hr : ∀ ω c,0≤r ω c) (hm : ∀ c,Measurable (fun ω => r ω c))
    (hI : ∀ c,Integrable (fun ω => r ω c) (environmentLaw dfix)) :
    Integrable (stationaryRewardRate r) (environmentLaw dfix) := by
  have H : Integrable (fun ω => ∑ c : Choice, r ω c) (environmentLaw dfix) :=
    integrable_finsetSum _ fun c _ => hI c
  apply H.mono_nonneg (measurable_stationaryRewardRate r hm).aestronglyMeasurable
  · exact Eventually.of_forall fun ω => rewardRate_nonneg ω _ (fun _ c => hr ω c) 0
  · filter_upwards [] with ω
    unfold stationaryRewardRate rewardRate
    exact Finset.sum_le_sum fun c _ => mul_le_of_le_one_left (hr ω c) (jumpRate_le_one ω 0 c)

theorem ae_integrable_stationary_rate_of_integrable (r : Environment dfix → Choice → ℝ)
    (hr : ∀ ω c,0≤r ω c) (hm : ∀ c,Measurable (fun ω => r ω c))
    (hI : ∀ c,Integrable (fun ω => r ω c) (environmentLaw dfix)) :
    ∀ᵐ ω ∂environmentLaw dfix, ∀ t : ℝ≥0,
      Integrable (walkOccupation (rewardRate ω (fun x c => r (translate x ω) c)) t)
        (quenchedLaw ω 0) := by
  apply ae_integrable_stationary_nonneg_rate r hr hm
  exact (lintegral_ofReal_ne_top_iff_integrable
    (measurable_stationaryRewardRate r hm).aestronglyMeasurable
    (Eventually.of_forall fun ω => rewardRate_nonneg ω _ (fun _ c => hr ω c) 0)).2
      (integrable_stationaryRewardRate_nonneg r hr hm hI)

/-- Under the original quenched law, integrable stationary signed rewards,
compensated by their integrated jump rates, form a martingale for almost every
environment. No boundedness of the reward is required. -/
theorem ae_martingale_stationaryReward (r : Environment dfix → Choice → ℝ)
    (hm : ∀ c, Measurable (fun ω => r ω c))
    (hI : ∀ c, Integrable (fun ω => r ω c) (environmentLaw dfix)) :
    ∀ᵐ ω ∂environmentLaw dfix,
      Martingale (compensatedReward ω (fun x c => r (translate x ω) c))
        walkHistoryFiltration (quenchedLaw ω 0) := by
  have hp := ae_integrable_stationary_rate_of_integrable (fun ω c => max (r ω c) 0)
    (fun _ _ => le_max_right _ _) (fun c => (hm c).max measurable_const)
    (fun c => (hI c).pos_part)
  have hn := ae_integrable_stationary_rate_of_integrable (fun ω c => max (-r ω c) 0)
    (fun _ _ => le_max_right _ _) (fun c => (hm c).neg.max measurable_const)
    (fun c => (hI c).neg.pos_part)
  filter_upwards [hp,hn] with ω hpos hneg
  exact martingale_compensatedReward ω _ hpos hneg

theorem integrable_stationaryCurrentReward (V : Axis → Environment dfix → ℝ)
    (hV : ∀ i, Integrable (V i) (environmentLaw dfix)) (c : Choice) :
    Integrable (fun ω => stationaryCurrentReward V ω c) (environmentLaw dfix) := by
  unfold stationaryCurrentReward currentReward
  by_cases h : c.2
  · simp only [h,if_true]
    exact ((measurePreserving_translate _).integrable_comp (hV _).aestronglyMeasurable).2 (hV _)
  · simp only [h]
    exact (((measurePreserving_translate _).integrable_comp
      (hV _).aestronglyMeasurable).2 (hV _)).neg

/-- The current martingale for a square-integrable stationary vector field. -/
theorem ae_martingale_currentReward (V : Axis → Environment dfix → ℝ)
    (hV : ∀ i, Measurable (V i)) (hI : ∀ i, MemLp (V i) 2 (environmentLaw dfix)) :
    ∀ᵐ ω ∂environmentLaw dfix,
      Martingale (compensatedReward ω (currentReward (fun i x => V i (translate x ω))))
        walkHistoryFiltration (quenchedLaw ω 0) := by
  have h := ae_martingale_stationaryReward (stationaryCurrentReward V)
    (measurable_stationaryCurrentReward V hV)
    (integrable_stationaryCurrentReward V (fun i => (hI i).integrable (by norm_num)))
  simpa only [stationaryCurrentReward_translate] using h

end OrientedLines
