module

public import OrientedLines.Model.ClockCompensator

/-! # Compensation of jump rewards with the independent exponential clock -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set Filter Preorder
open scoped ENNReal NNReal

namespace OrientedLines

variable {dfix : ℕ}

/-- Compensation of a single weighted holding interval, jointly with any event in the
observed past. The weight can depend on the skeleton, which is independent of the clock. -/
theorem lintegral_weightedJump_eq_hold_history (ω : Environment dfix) (n : ℕ)
    {s t : ℝ≥0} (hst : s≤t) {A : Set WalkSpace}
    (hA : MeasurableSet[walkHistoryFiltration s] A)
    (a : Skeleton → ℝ≥0∞) (ha : Measurable a) :
    (∫⁻ z in A, a z.2 * jumpDuring s t n z.1 ∂quenchedLaw ω 0) =
      3 * ∫⁻ z in A, a z.2 * holdDuring s t n z.1 ∂quenchedLaw ω 0 := by
  have hA' : MeasurableSet A := walkHistoryFiltration.le s _ hA
  rw [← lintegral_indicator hA',← lintegral_indicator hA']
  let J : WalkSpace → ℝ≥0∞ := A.indicator fun z => a z.2 * jumpDuring s t n z.1
  let H : WalkSpace → ℝ≥0∞ := A.indicator fun z => a z.2 * holdDuring s t n z.1
  have hJ : Measurable J := ((ha.comp measurable_snd).mul
    ((measurable_jumpDuring s t n).comp measurable_fst)).indicator hA'
  have hH : Measurable H := ((ha.comp measurable_snd).mul
    ((measurable_holdDuring s t n).comp measurable_fst)).indicator hA'
  change (∫⁻ z,J z ∂gapLaw.prod (skeletonLaw ω 0)) =
    3*(∫⁻ z,H z ∂gapLaw.prod (skeletonLaw ω 0))
  rw [lintegral_prod_symm _ hJ.aemeasurable, lintegral_prod_symm _ hH.aemeasurable,
    ← lintegral_const_mul' 3 _ (by simp)]
  apply lintegral_congr
  intro C
  let B := (fun g : ClockSpace => (g,C)) ⁻¹' A
  have hB : MeasurableSet B := measurable_prodMk_right hA'
  have hj : (fun g => J (g,C)) = fun g => a C * B.indicator (jumpDuring s t n) g := by
    funext g
    by_cases hg : g∈B <;> simp [J,B] at hg ⊢ <;> simp [hg]
  have hh : (fun g => H (g,C)) = fun g => a C * B.indicator (holdDuring s t n) g := by
    funext g
    by_cases hg : g∈B <;> simp [H,B] at hg ⊢ <;> simp [hg]
  rw [hj, hh, lintegral_const_mul _ ((measurable_jumpDuring s t n).indicator hB),
    lintegral_const_mul _ ((measurable_holdDuring s t n).indicator hB),
    ← lintegral_jump_eq_hold_history_section C n hst hA]
  ring

/-- Compensation of the sum of nonnegative weights on all holding intervals. -/
theorem lintegral_weightedJumps_eq_holds_history (ω : Environment dfix)
    {s t : ℝ≥0} (hst : s≤t) {A : Set WalkSpace}
    (hA : MeasurableSet[walkHistoryFiltration s] A)
    (a : ℕ → Skeleton → ℝ≥0∞) (ha : ∀ n, Measurable (a n)) :
    (∫⁻ z in A, ∑' n, a n z.2 * jumpDuring s t n z.1 ∂quenchedLaw ω 0) =
      3 * ∫⁻ z in A, ∑' n, a n z.2 * holdDuring s t n z.1 ∂quenchedLaw ω 0 := by
  have hJ n : Measurable (fun z : WalkSpace => a n z.2 * jumpDuring s t n z.1) :=
    ((ha n).comp measurable_snd).mul ((measurable_jumpDuring s t n).comp measurable_fst)
  have hH n : Measurable (fun z : WalkSpace => a n z.2 * holdDuring s t n z.1) :=
    ((ha n).comp measurable_snd).mul ((measurable_holdDuring s t n).comp measurable_fst)
  rw [lintegral_tsum (fun n => (hJ n).aemeasurable),
    lintegral_tsum (fun n => (hH n).aemeasurable), ← ENNReal.tsum_mul_left]
  exact tsum_congr fun n => lintegral_weightedJump_eq_hold_history ω n hst hA (a n) (ha n)


/-- Replace the reward at a jump by its conditional mean before that jump. The
clock is independent of the choices and the observed history precedes the jump. -/
theorem lintegral_weightedJump_eq_mean_history (ω : Environment dfix) (n : ℕ)
    {s t : ℝ≥0} {A : Set WalkSpace} (hA : MeasurableSet[walkHistoryFiltration s] A)
    (a b : Skeleton → ℝ≥0∞) (ha : Measurable a) (hb : Measurable b)
    (hme : ∀ B : Set Skeleton, MeasurableSet[skeletonFiltration n] B →
      (∫⁻ C in B,a C ∂skeletonLaw ω 0) = ∫⁻ C in B,b C ∂skeletonLaw ω 0) :
    (∫⁻ z in A, a z.2 * jumpDuring s t n z.1 ∂quenchedLaw ω 0) =
      ∫⁻ z in A, b z.2 * jumpDuring s t n z.1 ∂quenchedLaw ω 0 := by
  have hA' : MeasurableSet A := walkHistoryFiltration.le s _ hA
  rw [← lintegral_indicator hA',← lintegral_indicator hA']
  let J (f : Skeleton → ℝ≥0∞) : WalkSpace → ℝ≥0∞ :=
    A.indicator fun z => f z.2 * jumpDuring s t n z.1
  have hJ (f : Skeleton → ℝ≥0∞) (hf : Measurable f) : Measurable (J f) :=
    ((hf.comp measurable_snd).mul ((measurable_jumpDuring s t n).comp measurable_fst)).indicator hA'
  change (∫⁻ z,J a z ∂gapLaw.prod (skeletonLaw ω 0)) =
    ∫⁻ z,J b z ∂gapLaw.prod (skeletonLaw ω 0)
  rw [lintegral_prod _ (hJ a ha).aemeasurable,lintegral_prod _ (hJ b hb).aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [ae_goodGaps] with g hg
  let B := (fun C : Skeleton => (g,C)) ⁻¹' A
  have hB : MeasurableSet B := measurable_prodMk_left hA'
  have he (f : Skeleton → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ C,J f (g,C) ∂skeletonLaw ω 0) =
        jumpDuring s t n g * ∫⁻ C in B,f C ∂skeletonLaw ω 0 := by
    have heq : (fun C => J f (g,C)) = fun C => jumpDuring s t n g * B.indicator f C := by
      funext C
      by_cases h : C∈B <;> simp [J,B] at h ⊢ <;> simp [h,mul_comm]
    rw [heq,lintegral_const_mul _ (hf.indicator hB),lintegral_indicator hB]
  rw [he a ha,he b hb]
  by_cases hj : arrivalTime g n ∈ Ioc (s:ℝ) (t:ℝ)
  · have hs : (realizedJumpClock g).count s≤n := by
      rw [realizedJumpClock_of_good _ hg, count_le_iff]
      exact hj.1
    have hB' : MeasurableSet[skeletonFiltration n] B :=
      skeletonFiltration.mono hs _ ((walkHistoryFiltration_le_clockSkeleton s _ hA).2 g)
    rw [hme B hB']
  · rw [jumpDuring,Set.indicator_of_notMem hj,zero_mul,zero_mul]

/-- Compensation of nonnegative marked jump rewards by their predictable means.
The condition on the means involves only the discrete jump chain. -/
theorem lintegral_markedJumps_eq_meanHolds_history (ω : Environment dfix)
    {s t : ℝ≥0} (hst : s≤t) {A : Set WalkSpace}
    (hA : MeasurableSet[walkHistoryFiltration s] A)
    (a b : ℕ → Skeleton → ℝ≥0∞) (ha : ∀ n, Measurable (a n))
    (hb : ∀ n, Measurable (b n))
    (hme : ∀ n (B : Set Skeleton), MeasurableSet[skeletonFiltration n] B →
      (∫⁻ C in B,a n C ∂skeletonLaw ω 0) = ∫⁻ C in B,b n C ∂skeletonLaw ω 0) :
    (∫⁻ z in A, ∑' n, a n z.2 * jumpDuring s t n z.1 ∂quenchedLaw ω 0) =
      3 * ∫⁻ z in A, ∑' n, b n z.2 * holdDuring s t n z.1 ∂quenchedLaw ω 0 := by
  rw [← lintegral_weightedJumps_eq_holds_history ω hst hA b hb]
  have hJ (f : ℕ → Skeleton → ℝ≥0∞) (hf : ∀ n, Measurable (f n)) n :
      Measurable (fun z : WalkSpace => f n z.2 * jumpDuring s t n z.1) :=
    ((hf n).comp measurable_snd).mul ((measurable_jumpDuring s t n).comp measurable_fst)
  rw [lintegral_tsum (fun n => (hJ a ha n).aemeasurable),
    lintegral_tsum (fun n => (hJ b hb n).aemeasurable)]
  exact tsum_congr fun n => lintegral_weightedJump_eq_mean_history ω n hA (a n) (b n)
    (ha n) (hb n) (hme n)


theorem measurable_skeletonReward_real (r : Lattice → Choice → ℝ) (n : ℕ) :
    Measurable (skeletonReward r n) :=
  (measurable_of_countable (fun q : Lattice × Choice => r q.1 q.2)).comp
    ((measurable_walkState 0 n).prodMk (measurable_pi_apply n))

theorem measurable_skeletonRewardMean_real (ω : Environment dfix)
    (r : Lattice → Choice → ℝ) (n : ℕ) : Measurable (skeletonRewardMean ω r n) :=
  (measurable_of_countable (fun x : Lattice => ∫ c,r x c ∂(choicePMF ω x).toMeasure)).comp
    (measurable_walkState 0 n)

/-- The predictable rate of a nonnegative reward on the quenched jump chain. -/
theorem lintegral_skeletonReward_eq_mean (ω : Environment dfix)
    (r : Lattice → Choice → ℝ) (hr : ∀ x c,0≤r x c)
    (n : ℕ) (B : Set Skeleton)
    (hB : MeasurableSet[skeletonFiltration n] B) :
    (∫⁻ C in B, ENNReal.ofReal (skeletonReward r n C) ∂skeletonLaw ω 0) =
      ∫⁻ C in B, ENNReal.ofReal (skeletonRewardMean ω r n C) ∂skeletonLaw ω 0 := by
  let μ := skeletonLaw ω 0
  have hchoice : Measurable[skeletonFiltration (n+1)] (fun C : Skeleton => C n) := by
    have hpre : Measurable[skeletonFiltration (n+1)] (frestrictLe n : Skeleton → _) :=
      fun _ h => ⟨_,h,rfl⟩
    exact (measurable_pi_apply (⟨n,Finset.mem_Iic.mpr le_rfl⟩ : Finset.Iic n)).comp hpre
  have hm : Measurable[skeletonFiltration (n+1)] (skeletonReward r n) :=
    (measurable_of_countable (fun q : Lattice × Choice => r q.1 q.2)).comp
      (((measurable_walkState_skeletonFiltration n).mono (skeletonFiltration.mono (Nat.le_succ n))
        le_rfl).prodMk hchoice)
  have hI : Integrable (skeletonReward r n) μ := integrable_of_measurable_prefix (n+1) hm
  have hc := ae_condExp_skeletonReward ω r n
  have hM : Integrable (skeletonRewardMean ω r n) μ := integrable_condExp.congr hc
  have h1 : 0 ≤ᵐ[μ.restrict B] skeletonReward r n :=
    Filter.Eventually.of_forall fun C => hr _ _
  have h2 : 0 ≤ᵐ[μ.restrict B] skeletonRewardMean ω r n :=
    Filter.Eventually.of_forall fun C => integral_nonneg fun c => hr _ _
  rw [← ofReal_integral_eq_lintegral_ofReal hI.integrableOn h1,
    ← ofReal_integral_eq_lintegral_ofReal hM.integrableOn h2]
  congr 1
  exact (setIntegral_condExp (skeletonFiltration.le n) hI hB).symm.trans
    (setIntegral_congr_ae (skeletonFiltration.le n _ hB) (hc.mono fun C h _ => h))

theorem skeletonRewardMean_eq_rate (ω : Environment dfix)
    (r : Lattice → Choice → ℝ) (n : ℕ) (C : Skeleton) :
    3 * skeletonRewardMean ω r n C =
      ∑ c : Choice, jumpRate ω (walkState 0 C n) c * r (walkState 0 C n) c := by
  unfold skeletonRewardMean
  rw [PMF.integral_eq_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [choicePMF_apply, ENNReal.toReal_ofReal (div_nonneg (jumpRate_nonneg _ _ _) (by norm_num))]
  simp [smul_eq_mul]
  ring

/-- Compensation for the actual marked walk with an arbitrary nonnegative
spatial jump reward: the compensator uses the original jump rates, not the
probabilities of the embedded jump chain. -/
theorem lintegral_jumpReward_eq_rateHolds_history (ω : Environment dfix)
    (r : Lattice → Choice → ℝ) (hr : ∀ x c,0≤r x c)
    {s t : ℝ≥0} (hst : s≤t) {A : Set WalkSpace}
    (hA : MeasurableSet[walkHistoryFiltration s] A) :
    (∫⁻ z in A, ∑' n, ENNReal.ofReal (skeletonReward r n z.2) *
        jumpDuring s t n z.1 ∂quenchedLaw ω 0) =
      ∫⁻ z in A, ∑' n, ENNReal.ofReal
        (∑ c : Choice, jumpRate ω (walkState 0 z.2 n) c * r (walkState 0 z.2 n) c) *
        holdDuring s t n z.1 ∂quenchedLaw ω 0 := by
  rw [lintegral_markedJumps_eq_meanHolds_history ω hst hA
    (fun n C => ENNReal.ofReal (skeletonReward r n C))
    (fun n C => ENNReal.ofReal (skeletonRewardMean ω r n C))
    (fun n => ENNReal.measurable_ofReal.comp (measurable_skeletonReward_real r n))
    (fun n => ENNReal.measurable_ofReal.comp (measurable_skeletonRewardMean_real ω r n))
    (lintegral_skeletonReward_eq_mean ω r hr)]
  rw [← lintegral_const_mul' 3 _ (by simp)]
  apply lintegral_congr
  intro z
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun n => ?_
  rw [← skeletonRewardMean_eq_rate, ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3)]
  norm_num
  rw [mul_assoc]

end OrientedLines
