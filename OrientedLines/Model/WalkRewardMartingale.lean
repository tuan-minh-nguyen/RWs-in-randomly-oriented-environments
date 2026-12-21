module

public import OrientedLines.Model.WalkRewardHistory

/-! # Compensation of marked jumps as a martingale in the observed filtration -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal

namespace OrientedLines

variable {dfix : ℕ}

/-- The drift of an arbitrary spatial jump reward, using the continuous-time rates. -/
noncomputable def rewardRate (ω : Environment dfix) (r : Lattice → Choice → ℝ) (x : Lattice) : ℝ :=
  ∑ c : Choice, jumpRate ω x c * r x c

theorem rewardRate_nonneg (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    (hr : ∀ x c,0≤r x c) (x : Lattice) : 0≤rewardRate ω r x :=
  Finset.sum_nonneg fun c _ => mul_nonneg (jumpRate_nonneg ω x c) (hr x c)

theorem walkRewardSum_zero (r : Lattice → Choice → ℝ) (z : WalkSpace) :
    walkRewardSum r 0 z = 0 := by
  have h : (realizedJumpClock z.1).count 0 = 0 :=
    ((realizedJumpClock z.1).count_eq_zero_iff 0).2 (realizedJumpClock z.1).first_pos
  simp [walkRewardSum,h]

theorem walkRewardSum_sub_eq (r : Lattice → Choice → ℝ) {s t : ℝ≥0}
    (hst : s≤t) (z : WalkSpace) :
    walkRewardSum r t z - walkRewardSum r s z =
      ∑ n ∈ Finset.Ico ((realizedJumpClock z.1).count s) ((realizedJumpClock z.1).count t),
        r (walkState 0 z.2 n) (z.2 n) := by
  unfold walkRewardSum
  exact (Finset.sum_Ico_eq_sub _ ((realizedJumpClock z.1).monotone_count
    (show (s:ℝ)≤t from hst))).symm

theorem walkRewardSum_mono (r : Lattice → Choice → ℝ) (hr : ∀ x c,0≤r x c)
    {s t : ℝ≥0} (hst : s≤t) (z : WalkSpace) :
    walkRewardSum r s z ≤ walkRewardSum r t z := by
  apply sub_nonneg.mp
  rw [walkRewardSum_sub_eq r hst]
  exact Finset.sum_nonneg fun n _ => hr _ _

theorem walkOccupation_zero (f : Lattice → ℝ) (z : WalkSpace) :
    walkOccupation f 0 z=0 := by simp [walkOccupation]

theorem walkOccupation_sub_eq (f : Lattice → ℝ) (s t : ℝ≥0) (z : WalkSpace) :
    walkOccupation f t z - walkOccupation f s z =
      ∫ u in (s:ℝ)..t, f (continuousPath 0 z u) := by
  unfold walkOccupation
  let F : ℝ → ℝ := f ∘ continuousPath 0 z
  change (∫ u in (0:ℝ)..t,F u) - (∫ u in (0:ℝ)..s,F u) = ∫ u in (s:ℝ)..t,F u
  have hi (a b : ℝ) : IntervalIntegrable F volume a b :=
    (realizedJumpClock z.1).intervalIntegrable_subordinate (f ∘ walkState 0 z.2) a b
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (hi 0 s) (hi s t)]
  ring

theorem walkOccupation_mono (f : Lattice → ℝ) (hf : ∀ x,0≤f x)
    {s t : ℝ≥0} (hst : s≤t) (z : WalkSpace) :
    walkOccupation f s z ≤ walkOccupation f t z := by
  apply sub_nonneg.mp
  rw [walkOccupation_sub_eq]
  exact intervalIntegral.integral_nonneg (show (s:ℝ)≤t from hst) (fun _ _ => hf _)

theorem ofReal_walkRewardSum_sub (r : Lattice → Choice → ℝ)
    (hr : ∀ x c,0≤r x c) {s t : ℝ≥0} (hst : s≤t) (z : WalkSpace)
    (hg : GoodGaps z.1) :
    ENNReal.ofReal (walkRewardSum r t z - walkRewardSum r s z) =
      ∑' n, ENNReal.ofReal (r (walkState 0 z.2 n) (z.2 n)) * jumpDuring s t n z.1 := by
  rw [walkRewardSum_sub_eq r hst, ENNReal.ofReal_sum_of_nonneg (fun n _ => hr _ _)]
  let c := realizedJumpClock z.1
  let S := Finset.Ico (c.count s) (c.count t)
  have hJ (n : ℕ) : jumpDuring s t n z.1 = if n∈S then 1 else 0 := by
    unfold jumpDuring
    have h₁ : (s:ℝ)<arrivalTime z.1 n ↔ c.count s≤n := by
      rw [show c = goodJumpClock z.1 hg from realizedJumpClock_of_good _ hg]
      exact (count_le_iff (goodJumpClock z.1 hg) s n).symm
    have h₂ : arrivalTime z.1 n≤(t:ℝ) ↔ n<c.count t := by
      rw [show c = goodJumpClock z.1 hg from realizedJumpClock_of_good _ hg]
      exact ⟨(goodJumpClock z.1 hg).lt_count_of_jumpTime_le,
        (goodJumpClock z.1 hg).jumpTime_le_of_lt_count⟩
    simp [Set.indicator_apply,S,h₁,h₂]
  have hzero (n : ℕ) (hn : n∉S) :
      ENNReal.ofReal (r (walkState 0 z.2 n) (z.2 n)) * jumpDuring s t n z.1=0 := by
    rw [hJ,if_neg hn,mul_zero]
  rw [(hasSum_sum_of_ne_finset_zero hzero).tsum_eq]
  exact Finset.sum_congr rfl fun n hn => by rw [hJ,if_pos hn,mul_one]

theorem observedHolding_eq_gap (t : ℝ≥0) (z : WalkSpace) (hg : GoodGaps z.1) (n : ℕ) :
    observedHolding t n z = min (z.1 n) (max 0 ((t:ℝ)-gapStart z.1 n)) := by
  rw [min_gap_eq_min_sub _ _ _ (hg.positive n).le]
  rw [← gapStart_succ,gapStart_succ_eq_arrivalTime]
  cases n with
  | zero =>
    simp [observedHolding,observedArrival,realizedJumpClock_of_good _ hg]
  | succ k =>
    simp [observedHolding,observedArrival,realizedJumpClock_of_good _ hg,gapStart_succ_eq_arrivalTime]

theorem observedHolding_eq_zero_of_count_lt (t : ℝ≥0) (z : WalkSpace) {n : ℕ}
    (hn : (realizedJumpClock z.1).count t<n) :
    observedHolding t n z=0 := by
  rcases n with _|k
  · omega
  · let c := realizedJumpClock z.1
    change c.count t<k+1 at hn
    have hk : (t:ℝ)<c.jumpTime k :=
      (c.lt_jumpTime_count t).trans_le (c.strictMono.monotone (by omega))
    have hk' : (t:ℝ)<c.jumpTime (k+1) :=
      hk.trans (c.strictMono (Nat.lt_succ_self k))
    change min (t:ℝ) (c.jumpTime (k+1))-min (t:ℝ) (c.jumpTime k)=0
    rw [min_eq_left hk.le,min_eq_left hk'.le,sub_self]

theorem walkOccupation_eq_sum_of_count_le (f : Lattice → ℝ) (t : ℝ≥0)
    (z : WalkSpace) (N : ℕ) (hN : (realizedJumpClock z.1).count t≤N) :
    walkOccupation f t z =
      ∑ n ∈ Finset.range (N+1), observedHolding t n z * f (walkState 0 z.2 n) := by
  rw [walkOccupation_eq_sum]
  have he : (∑ n ∈ Finset.range ((realizedJumpClock z.1).count t+1),
      observedHolding t n z * f (observedVertex t n z)) =
      ∑ n ∈ Finset.range ((realizedJumpClock z.1).count t+1),
        observedHolding t n z * f (walkState 0 z.2 n) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    simp [observedVertex,min_eq_left (Nat.lt_succ_iff.mp (Finset.mem_range.mp hn))]
  rw [he]
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hN)) fun n _ hn => ?_
  rw [observedHolding_eq_zero_of_count_lt t z (by simpa [Finset.mem_range] using hn),zero_mul]

theorem ofReal_walkOccupation_sub (f : Lattice → ℝ) (hf : ∀ x,0≤f x)
    {s t : ℝ≥0} (hst : s≤t) (z : WalkSpace) (hg : GoodGaps z.1) :
    ENNReal.ofReal (walkOccupation f t z - walkOccupation f s z) =
      ∑' n, ENNReal.ofReal (f (walkState 0 z.2 n)) * holdDuring s t n z.1 := by
  let c := realizedJumpClock z.1
  let N := c.count t
  let S := Finset.range (N+1)
  have hs : c.count s≤N := c.monotone_count (show (s:ℝ)≤t from hst)
  rw [walkOccupation_eq_sum_of_count_le f t z N le_rfl,
    walkOccupation_eq_sum_of_count_le f s z N hs, ← Finset.sum_sub_distrib]
  have hlen (n : ℕ) : 0≤observedHolding t n z-observedHolding s n z := by
    rw [observedHolding_eq_gap t z hg,observedHolding_eq_gap s z hg]
    exact sub_nonneg.mpr (min_le_min le_rfl (max_le_max le_rfl (sub_le_sub_right (show (s:ℝ)≤t from hst) _)))
  simp_rw [← sub_mul]
  rw [ENNReal.ofReal_sum_of_nonneg (fun n _ => mul_nonneg (hlen n) (hf _))]
  have hH (n : ℕ) : holdDuring s t n z.1 =
      ENNReal.ofReal (observedHolding t n z-observedHolding s n z) := by
    rw [observedHolding_eq_gap t z hg,observedHolding_eq_gap s z hg]
    rfl
  have hzero (n : ℕ) (hn : n∉S) :
      ENNReal.ofReal (f (walkState 0 z.2 n)) * holdDuring s t n z.1=0 := by
    have hn' : N<n := by simp [S,Finset.mem_range] at hn; omega
    rw [hH,observedHolding_eq_zero_of_count_lt t z hn',
      observedHolding_eq_zero_of_count_lt s z (hs.trans_lt hn'),sub_self,ENNReal.ofReal_zero,mul_zero]
  rw [(hasSum_sum_of_ne_finset_zero hzero).tsum_eq]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [hH,ENNReal.ofReal_mul (hlen n),mul_comm]


/-- Conditional compensation identity for nonnegative marked rewards, written
in terms of their actual sums and Lebesgue time integrals. -/
theorem lintegral_reward_increment_eq (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    (hr : ∀ x c,0≤r x c) {s t : ℝ≥0} (hst : s≤t)
    {A : Set WalkSpace} (hA : MeasurableSet[walkHistoryFiltration s] A) :
    (∫⁻ z in A, ENNReal.ofReal (walkRewardSum r t z - walkRewardSum r s z)
      ∂quenchedLaw ω 0) =
    ∫⁻ z in A, ENNReal.ofReal (walkOccupation (rewardRate ω r) t z -
      walkOccupation (rewardRate ω r) s z) ∂quenchedLaw ω 0 := by
  have hg := ae_restrict_of_ae (s:=A) (ae_goodGaps_quenchedLaw ω 0)
  have hJ := hg.mono fun z hz => ofReal_walkRewardSum_sub r hr hst z hz
  have hH := hg.mono fun z hz => ofReal_walkOccupation_sub (rewardRate ω r)
    (rewardRate_nonneg ω r hr) hst z hz
  rw [lintegral_congr_ae hJ,lintegral_congr_ae hH]
  exact lintegral_jumpReward_eq_rateHolds_history ω r hr hst hA

/-- The compensated marked sum, with the compensator given by the original
continuous-time rates integrated along the path. -/
noncomputable def compensatedReward (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    (t : ℝ≥0) (z : WalkSpace) : ℝ :=
  walkRewardSum r t z-walkOccupation (rewardRate ω r) t z

theorem stronglyAdapted_compensatedReward (ω : Environment dfix) (r : Lattice → Choice → ℝ) :
    StronglyAdapted walkHistoryFiltration (compensatedReward ω r) :=
  fun t => ((measurable_history_rewardSum r t).sub
    (measurable_history_occupation (rewardRate ω r) t)).stronglyMeasurable

/-- Integrability of the marked sum follows from integrability of the nonnegative
rate integral. This does not require a bound on the individual jump rewards. -/
theorem integrable_walkRewardSum_nonneg (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    (hr : ∀ x c,0≤r x c) (t : ℝ≥0)
    (hI : Integrable (walkOccupation (rewardRate ω r) t) (quenchedLaw ω 0)) :
    Integrable (walkRewardSum r t) (quenchedLaw ω 0) := by
  have hJ : 0 ≤ᵐ[quenchedLaw ω 0] walkRewardSum r t := Eventually.of_forall fun z => by
    change 0≤walkRewardSum r t z
    simpa only [walkRewardSum_zero] using walkRewardSum_mono r hr (show (0:ℝ≥0)≤t from bot_le) z
  have hH : 0 ≤ᵐ[quenchedLaw ω 0] walkOccupation (rewardRate ω r) t :=
    Eventually.of_forall fun z => by
      change 0≤walkOccupation (rewardRate ω r) t z
      simpa only [walkOccupation_zero] using walkOccupation_mono _ (rewardRate_nonneg ω r hr) (show (0:ℝ≥0)≤t from bot_le) z
  have hh := lintegral_reward_increment_eq ω r hr (show (0:ℝ≥0)≤t from bot_le)
    (A:=Set.univ) (@MeasurableSet.univ WalkSpace (walkHistoryFiltration 0))
  simp only [Measure.restrict_univ,walkRewardSum_zero,walkOccupation_zero,sub_zero] at hh
  have hm : AEStronglyMeasurable (walkRewardSum r t) (quenchedLaw ω 0) := ((measurable_history_rewardSum r t).mono (walkHistoryFiltration.le t) le_rfl).aestronglyMeasurable
  apply (lintegral_ofReal_ne_top_iff_integrable hm hJ).mp
  rw [hh]
  exact (lintegral_ofReal_ne_top_iff_integrable hI.aestronglyMeasurable hH).mpr hI

/-- A compensated nonnegative marked sum is a martingale under the actual
quenched law when the occupied rate has finite expectation at every time. -/
theorem martingale_compensatedReward_nonneg (ω : Environment dfix)
    (r : Lattice → Choice → ℝ) (hr : ∀ x c,0≤r x c)
    (hI : ∀ t, Integrable (walkOccupation (rewardRate ω r) t) (quenchedLaw ω 0)) :
    Martingale (compensatedReward ω r) walkHistoryFiltration (quenchedLaw ω 0) := by
  let μ := quenchedLaw ω 0
  let J := walkRewardSum r
  let H := walkOccupation (rewardRate ω r)
  let M := compensatedReward ω r
  have hJ t : Integrable (J t) μ := integrable_walkRewardSum_nonneg ω r hr t (hI t)
  have hM t : Integrable (M t) μ := (hJ t).sub (hI t)
  refine ⟨stronglyAdapted_compensatedReward ω r,?_⟩
  intro s t hst
  refine (ae_eq_condExp_of_forall_setIntegral_eq (walkHistoryFiltration.le s)
    (hM t) (fun _ _ _ => (hM s).integrableOn) (fun A hA _ => ?_)
    ((stronglyAdapted_compensatedReward ω r s).aestronglyMeasurable)).symm
  have hnonJ : 0 ≤ᵐ[μ.restrict A] J t-J s :=
    Eventually.of_forall fun z => sub_nonneg.mpr (walkRewardSum_mono r hr hst z)
  have hnonH : 0 ≤ᵐ[μ.restrict A] H t-H s :=
    Eventually.of_forall fun z => sub_nonneg.mpr
      (walkOccupation_mono _ (rewardRate_nonneg ω r hr) hst z)
  have h := lintegral_reward_increment_eq ω r hr hst hA
  have heJ := integral_eq_lintegral_of_nonneg_ae hnonJ
    ((hJ t).sub (hJ s)).integrableOn.aestronglyMeasurable
  have heH := integral_eq_lintegral_of_nonneg_ae hnonH
    ((hI t).sub (hI s)).integrableOn.aestronglyMeasurable
  have he : (∫ z in A,(J t-J s) z ∂μ) = ∫ z in A,(H t-H s) z ∂μ := by
    rw [heJ,heH]
    exact congrArg ENNReal.toReal h
  change (∫ z in A,J t z-J s z ∂μ) = ∫ z in A,H t z-H s z ∂μ at he
  rw [integral_sub (hJ t).integrableOn (hJ s).integrableOn,
    integral_sub (hI t).integrableOn (hI s).integrableOn] at he
  change (∫ z in A,J s z-H s z ∂μ) = ∫ z in A,J t z-H t z ∂μ
  rw [integral_sub (hJ s).integrableOn (hI s).integrableOn,
    integral_sub (hJ t).integrableOn (hI t).integrableOn]
  linarith


theorem compensatedReward_sub (ω : Environment dfix) (r₁ r₂ : Lattice → Choice → ℝ) :
    compensatedReward ω (fun x c => r₁ x c-r₂ x c) =
      compensatedReward ω r₁-compensatedReward ω r₂ := by
  funext t z
  have hj : walkRewardSum (fun x c => r₁ x c-r₂ x c) t z =
      walkRewardSum r₁ t z-walkRewardSum r₂ t z := by
    unfold walkRewardSum
    rw [Finset.sum_sub_distrib]
  have hr (x : Lattice) : rewardRate ω (fun x c => r₁ x c-r₂ x c) x =
      rewardRate ω r₁ x-rewardRate ω r₂ x := by
    simp only [rewardRate,mul_sub,Finset.sum_sub_distrib]
  have hi (r : Lattice → Choice → ℝ) :
      IntervalIntegrable (fun u => rewardRate ω r (continuousPath 0 z u)) volume 0 t :=
    (realizedJumpClock z.1).intervalIntegrable_subordinate
      (rewardRate ω r ∘ walkState 0 z.2) 0 t
  have hH : walkOccupation (rewardRate ω (fun x c => r₁ x c-r₂ x c)) t z =
      walkOccupation (rewardRate ω r₁) t z-walkOccupation (rewardRate ω r₂) t z := by
    unfold walkOccupation
    simp_rw [hr]
    exact intervalIntegral.integral_sub (hi r₁) (hi r₂)
  simp only [compensatedReward,Pi.sub_apply,hj,hH]
  ring

/-- Signed compensation follows by applying nonnegative compensation to the
positive and negative parts of the reward. -/
theorem martingale_compensatedReward (ω : Environment dfix) (r : Lattice → Choice → ℝ)
    (hpos : ∀ t, Integrable (walkOccupation (rewardRate ω (fun x c => max (r x c) 0)) t)
      (quenchedLaw ω 0))
    (hneg : ∀ t, Integrable (walkOccupation (rewardRate ω (fun x c => max (-r x c) 0)) t)
      (quenchedLaw ω 0)) :
    Martingale (compensatedReward ω r) walkHistoryFiltration (quenchedLaw ω 0) := by
  have hp := martingale_compensatedReward_nonneg ω (fun x c => max (r x c) 0)
    (fun _ _ => le_max_right _ _) hpos
  have hn := martingale_compensatedReward_nonneg ω (fun x c => max (-r x c) 0)
    (fun _ _ => le_max_right _ _) hneg
  have he : (fun x c => max (r x c) 0-max (-r x c) 0) = r := by
    funext x c
    by_cases h : 0≤r x c
    · rw [max_eq_left h,max_eq_right (by linarith),sub_zero]
    · rw [max_eq_right (by linarith),max_eq_left (by linarith)]
      ring
  have hh := hp.sub hn
  rw [← compensatedReward_sub,he] at hh
  exact hh

end OrientedLines
