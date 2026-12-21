module

public import OrientedLines.Model.CorrectedWalkReward
public import OrientedLines.Model.PathMoments

/-! # Square integrability of compensated stationary rewards -/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal

namespace OrientedLines

variable {dfix : ℕ}

/-- A nonnegative envelope for the squared sum of rewards up to time t. -/
noncomputable def stationaryPathEnvelope (f : Environment dfix → ℝ) (t : ℝ)
    (q : Environment dfix × WalkSpace) : ℝ :=
  (((realizedJumpClock q.2.1).count t + 1 : ℕ) : ℝ) *
    ∑ k ∈ range ((realizedJumpClock q.2.1).count t + 1), f (annealedEnvAtJump k q)

theorem stationaryPathEnvelope_nonneg (f : Environment dfix → ℝ)
    (hf : ∀ ω,0≤f ω) (t : ℝ) (q : Environment dfix × WalkSpace) :
    0≤stationaryPathEnvelope f t q :=
  mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => hf _)

theorem stationaryPathEnvelope_mono (f : Environment dfix → ℝ)
    (hf : ∀ ω,0≤f ω) {s t : ℝ} (hst : s≤t) (q : Environment dfix × WalkSpace) :
    stationaryPathEnvelope f s q ≤ stationaryPathEnvelope f t q := by
  have h := (realizedJumpClock q.2.1).monotone_count hst
  unfold stationaryPathEnvelope
  apply mul_le_mul
  · exact_mod_cast Nat.succ_le_succ h
  · exact Finset.sum_le_sum_of_subset_of_nonneg (range_mono (Nat.succ_le_succ h)) (fun _ _ _ => hf _)
  · exact Finset.sum_nonneg fun _ _ => hf _
  · positivity

private noncomputable def envelopeWeight (t : ℝ) (k : ℕ) (g : ClockSpace) : ℝ≥0∞ :=
  if k < (realizedJumpClock g).count t + 1 then ((realizedJumpClock g).count t + 1 : ℕ) else 0

private theorem measurable_envelopeWeight (t : ℝ) (k : ℕ) : Measurable (envelopeWeight t k) :=
  (measurable_of_countable (fun n : ℕ => if k<n+1 then ((n+1:ℕ):ℝ≥0∞) else 0)).comp (measurable_count t)

private theorem ofReal_stationaryPathEnvelope (f : Environment dfix → ℝ)
    (hf : ∀ ω,0≤f ω) (t : ℝ) (q : Environment dfix × WalkSpace) :
    ENNReal.ofReal (stationaryPathEnvelope f t q) =
      ∑' k, envelopeWeight t k q.2.1 * ENNReal.ofReal (f (annealedEnvAtJump k q)) := by
  let N := (realizedJumpClock q.2.1).count t + 1
  have hzero (k : ℕ) (hk : k∉range N) :
      envelopeWeight t k q.2.1 * ENNReal.ofReal (f (annealedEnvAtJump k q))=0 := by
    simp only [mem_range] at hk
    change ¬ k < (realizedJumpClock q.2.1).count t + 1 at hk
    simp only [envelopeWeight,if_neg hk,zero_mul]
  rw [(hasSum_sum_of_ne_finset_zero hzero).tsum_eq]
  unfold stationaryPathEnvelope
  rw [ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun k _ => hf _),Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' : k < (realizedJumpClock q.2.1).count t+1 := mem_range.mp hk
  simp [envelopeWeight,hk']

private theorem tsum_envelopeWeight (t : ℝ) (g : ClockSpace) :
    (∑' k,envelopeWeight t k g) = (((realizedJumpClock g).count t + 1 : ℕ):ℝ≥0∞)^2 := by
  let N := (realizedJumpClock g).count t + 1
  have hzero (k : ℕ) (hk : k∉range N) : envelopeWeight t k g=0 := by
    simp only [mem_range] at hk
    change ¬ k < (realizedJumpClock g).count t + 1 at hk
    simp only [envelopeWeight,if_neg hk]
  rw [(hasSum_sum_of_ne_finset_zero hzero).tsum_eq]
  have he (k : ℕ) (hk : k∈range N) : envelopeWeight t k g = (N:ℝ≥0∞) := by
    have hk' : k < (realizedJumpClock g).count t + 1 := mem_range.mp hk
    simp only [envelopeWeight,if_pos hk',N]
  rw [Finset.sum_congr rfl he,Finset.sum_const,card_range,nsmul_eq_mul,pow_two]

/-- The envelope has finite annealed expectation for every nonnegative
integrable stationary observable. -/
theorem ae_integrable_stationaryPathEnvelope (f : Environment dfix → ℝ)
    (hf : ∀ ω,0≤f ω) (hm : Measurable f) (hI : Integrable f (environmentLaw dfix)) :
    ∀ᵐ ω ∂environmentLaw dfix, ∀ n : ℕ,
      Integrable (fun z => stationaryPathEnvelope f n (ω,z)) (quenchedLaw ω 0) := by
  apply ae_all_iff.2
  intro n
  let F := ENNReal.ofReal ∘ f
  have hF : Measurable F := ENNReal.measurable_ofReal.comp hm
  let H : Environment dfix × WalkSpace → ℝ≥0∞ := fun q => ENNReal.ofReal (stationaryPathEnvelope f n q)
  have hM k : Measurable (fun q : Environment dfix × WalkSpace =>
      envelopeWeight n k q.2.1 * F (annealedEnvAtJump k q)) :=
    (((measurable_envelopeWeight n k).comp measurable_fst).comp measurable_snd).mul
      (hF.comp (measurable_annealedEnvAtJump k))
  have hH : Measurable H := by
    change Measurable (fun q => ENNReal.ofReal (stationaryPathEnvelope f n q))
    simp_rw [ofReal_stationaryPathEnvelope f hf]
    exact Measurable.tsum hM
  have hfinite : (∫⁻ q,H q ∂annealedLaw dfix 0) < ⊤ := by
    change (∫⁻ q,ENNReal.ofReal (stationaryPathEnvelope f n q) ∂annealedLaw dfix 0) < ⊤
    simp_rw [ofReal_stationaryPathEnvelope f hf]
    change (∫⁻ q, ∑' k, envelopeWeight n k q.2.1 * F (annealedEnvAtJump k q) ∂annealedLaw dfix 0) < ⊤
    rw [lintegral_tsum (fun k => (hM k).aemeasurable)]
    simp_rw [lintegral_clock_mul_envAtJump _ _ (measurable_envelopeWeight n _) F hF]
    rw [ENNReal.tsum_mul_right,← lintegral_tsum (fun k => (measurable_envelopeWeight n k).aemeasurable)]
    simp_rw [tsum_envelopeWeight]
    apply ENNReal.mul_lt_top
    · have hN : MemLp (fun g : ClockSpace => ((realizedJumpClock g).count (n:ℝ):ℝ)) 2 gapLaw :=
        memLp_two_of_lintegral_sq _ (measurable_count n) (lintegral_count_sq_lt_top (by positivity))
      have hN' := (hN.add (memLp_const (1:ℝ))).integrable_sq
      have he (g : ClockSpace) :
          (((realizedJumpClock g).count (n:ℝ)+1:ℕ):ℝ≥0∞)^2 =
            ENNReal.ofReal ((((realizedJumpClock g).count (n:ℝ):ℝ)+1)^2) := by
        rw [ENNReal.ofReal_pow (by positivity),← ENNReal.ofReal_natCast]
        push_cast
        rfl
      simp_rw [he]
      exact ((lintegral_ofReal_ne_top_iff_integrable hN'.aestronglyMeasurable
        (Eventually.of_forall fun g => sq_nonneg (((realizedJumpClock g).count (n:ℝ):ℝ)+1))).2 hN').lt_top
    · exact ((lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
        (Eventually.of_forall hf)).2 hI).lt_top
  rw [lintegral_annealedLaw 0 H hH] at hfinite
  have hmeas : Measurable (fun ω => ∫⁻ z,H (ω,z) ∂quenchedLaw ω 0) := by
    simp_rw [← quenchedKernel_apply]
    exact hH.lintegral_kernel_prod_right
  filter_upwards [ae_lt_top hmeas hfinite.ne] with ω hω
  have hmeas' : Measurable (fun z => stationaryPathEnvelope f n (ω,z)) := by
    have h := (ENNReal.measurable_toReal.comp hH).comp ((measurable_const (a:=ω)).prodMk measurable_id)
    convert h using 1
    funext z
    exact (ENNReal.toReal_ofReal (stationaryPathEnvelope_nonneg f hf n (ω,z))).symm
  exact (lintegral_ofReal_ne_top_iff_integrable hmeas'.aestronglyMeasurable
    (Eventually.of_forall fun z => stationaryPathEnvelope_nonneg f hf n (ω,z))).1 hω.ne


/-- A bound on the square of the predictable reward rate, using the sum
of the squares of the possible jump rewards. -/
theorem stationaryRewardRate_sq_le (r : Environment dfix → Choice → ℝ)
    (ω : Environment dfix) :
    (stationaryRewardRate r ω)^2 ≤ 3 * ∑ c : Choice,(r ω c)^2 := by
  unfold stationaryRewardRate rewardRate
  calc
    _ ≤ (∑ c : Choice,jumpRate ω 0 c) *
        ∑ c : Choice,jumpRate ω 0 c * (r ω c)^2 := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      · exact fun c _ => jumpRate_nonneg ω 0 c
      · exact fun c _ => mul_nonneg (jumpRate_nonneg ω 0 c) (sq_nonneg _)
      · intro c _
        ring_nf
        rfl
    _ ≤ _ := by
      rw [jumpRate_sum]
      gcongr
      exact mul_le_of_le_one_left (sq_nonneg _) (jumpRate_le_one _ _ _)

/-- Pathwise bound on the square of the marked sum. -/
theorem walkRewardSum_sq_le_envelope (r : Environment dfix → Choice → ℝ)
    (ω : Environment dfix) (t : ℝ≥0) (z : WalkSpace) :
    (walkRewardSum (fun x c => r (translate x ω) c) t z)^2 ≤
      stationaryPathEnvelope (fun η => ∑ c : Choice,(r η c)^2) t (ω,z) := by
  let N := (realizedJumpClock z.1).count t
  let a (n : ℕ) := r (translate (walkState 0 z.2 n) ω) (z.2 n)
  let F (n : ℕ) := ∑ c : Choice,(r (translate (walkState 0 z.2 n) ω) c)^2
  have h : ∀ n, a n ^ 2 ≤ F n := fun n =>
    Finset.single_le_sum (fun c _ => sq_nonneg (r _ c)) (Finset.mem_univ (z.2 n))
  have hF : ∀ n,0≤F n := fun n => Finset.sum_nonneg fun _ _ => sq_nonneg _
  change (∑ n ∈ range N,a n)^2 ≤ ((N+1:ℕ):ℝ) * ∑ n ∈ range (N+1), F n
  calc
    _ ≤ (∑ _n ∈ range N, (1:ℝ)) * ∑ n ∈ range N, F n := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      · simp
      · exact fun n _ => hF n
      · simpa only [one_mul] using fun n (_ : n∈range N) => h n
    _ ≤ _ := by
      simp only [Finset.sum_const,card_range,nsmul_eq_mul,mul_one]
      apply mul_le_mul
      · exact_mod_cast Nat.le_succ N
      · exact Finset.sum_le_sum_of_subset_of_nonneg (range_mono (Nat.le_succ N)) (fun n _ _ => hF n)
      · exact Finset.sum_nonneg fun n _ => hF n
      · positivity

/-- Pathwise bound on the square of the compensating time integral. -/
theorem walkOccupation_rewardRate_sq_le_envelope (r : Environment dfix → Choice → ℝ)
    (ω : Environment dfix) (t : ℝ≥0) (z : WalkSpace) (hg : GoodGaps z.1) :
    (walkOccupation (rewardRate ω (fun x c => r (translate x ω) c)) t z)^2 ≤
      3*(t:ℝ)^2*stationaryPathEnvelope (fun η => ∑ c : Choice,(r η c)^2) t (ω,z) := by
  let N := (realizedJumpClock z.1).count t
  let R := rewardRate ω (fun x c => r (translate x ω) c)
  let F (n : ℕ) := ∑ c : Choice,(r (translate (walkState 0 z.2 n) ω) c)^2
  have hF : ∀ n,0≤F n := fun n => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hR (n : ℕ) : (R (walkState 0 z.2 n))^2 ≤ 3*F n := by
    dsimp only [R,F]
    rw [rewardRate_translate]
    exact stationaryRewardRate_sq_le r _
  have hhold (n : ℕ) : 0≤observedHolding t n z ∧ observedHolding t n z ≤ t := by
    rw [observedHolding_eq_gap t z hg]
    have hs : 0≤gapStart z.1 n := Finset.sum_nonneg fun k _ => (hg.positive k).le
    exact ⟨le_min (hg.positive n).le (le_max_left _ _),
      (min_le_right _ _).trans (max_le t.coe_nonneg (sub_le_self _ hs))⟩
  have hsq (n : ℕ) :
      (observedHolding t n z * R (walkState 0 z.2 n))^2 ≤ 3*(t:ℝ)^2*F n := by
    rw [mul_pow]
    calc
      _ ≤ (t:ℝ)^2*(3*F n) :=
        mul_le_mul (pow_le_pow_left₀ (hhold n).1 (hhold n).2 2) (hR n) (sq_nonneg _) (sq_nonneg _)
      _ = _ := by ring
  change (walkOccupation R t z)^2 ≤ 3*(t:ℝ)^2*
    (((N+1:ℕ):ℝ) * ∑ n ∈ range (N+1), F n)
  rw [walkOccupation_eq_sum_of_count_le R t z N le_rfl]
  calc
    _ ≤ (∑ _n ∈ range (N+1), (1:ℝ)) *
        ∑ n ∈ range (N+1), 3*(t:ℝ)^2*F n := by
      apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      · simp
      · exact fun n _ => mul_nonneg (by positivity) (hF n)
      · simpa only [one_mul] using fun n (_ : n∈range (N+1)) => hsq n
    _ = _ := by simp only [Finset.sum_const,card_range,nsmul_eq_mul,mul_one,← Finset.mul_sum]; ring

/-- Both the marked sum and its compensating integral are square-integrable
for almost every environment, simultaneously at every time. -/
theorem ae_memLp_rewardSum_occupation (r : Environment dfix → Choice → ℝ)
    (hm : ∀ c,Measurable (fun ω => r ω c))
    (hI : ∀ c,MemLp (fun ω => r ω c) 2 (environmentLaw dfix)) :
    ∀ᵐ ω ∂environmentLaw dfix, ∀ t : ℝ≥0,
      MemLp (walkRewardSum (fun x c => r (translate x ω) c) t) 2 (quenchedLaw ω 0) ∧
      MemLp (walkOccupation (rewardRate ω (fun x c => r (translate x ω) c)) t) 2 (quenchedLaw ω 0) := by
  let F : Environment dfix → ℝ := fun η => ∑ c : Choice,(r η c)^2
  have hF : ∀ η,0≤F η := fun η => Finset.sum_nonneg fun c _ => sq_nonneg _
  have hFm : Measurable F := Finset.measurable_sum _ fun c _ => (hm c).pow_const 2
  have hFI : Integrable F (environmentLaw dfix) := integrable_finsetSum _ fun c _ => (hI c).integrable_sq
  filter_upwards [ae_integrable_stationaryPathEnvelope F hF hFm hFI] with ω hω
  intro t
  obtain ⟨n,hn⟩ := exists_nat_gt (t:ℝ)
  have hmono (z : WalkSpace) := stationaryPathEnvelope_mono F hF hn.le (ω,z)
  let R := fun x c => r (translate x ω) c
  let J := walkRewardSum R t
  let H := walkOccupation (rewardRate ω R) t
  have hJm : Measurable J := (measurable_history_rewardSum R t).mono (walkHistoryFiltration.le t) le_rfl
  have hHm : Measurable H := (measurable_history_occupation (rewardRate ω R) t).mono
    (walkHistoryFiltration.le t) le_rfl
  have hJ : MemLp J 2 (quenchedLaw ω 0) := by
    apply (memLp_two_iff_integrable_sq hJm.aestronglyMeasurable).2
    apply (hω n).mono_nonneg (hJm.pow_const 2).aestronglyMeasurable
    · exact Eventually.of_forall fun _ => sq_nonneg _
    · exact Eventually.of_forall fun z => (walkRewardSum_sq_le_envelope r ω t z).trans (hmono z)
  have hH : MemLp H 2 (quenchedLaw ω 0) := by
    apply (memLp_two_iff_integrable_sq hHm.aestronglyMeasurable).2
    apply ((hω n).const_mul (3*(t:ℝ)^2)).mono_nonneg (hHm.pow_const 2).aestronglyMeasurable
    · exact Eventually.of_forall fun _ => sq_nonneg _
    · filter_upwards [ae_goodGaps_quenchedLaw ω 0] with z hz
      exact (walkOccupation_rewardRate_sq_le_envelope r ω t z hz).trans
        (mul_le_mul_of_nonneg_left (hmono z) (by positivity))
  exact ⟨hJ,hH⟩

/-- Square integrability of the compensated stationary rewards. -/
theorem ae_memLp_compensatedReward (r : Environment dfix → Choice → ℝ)
    (hm : ∀ c,Measurable (fun ω => r ω c))
    (hI : ∀ c,MemLp (fun ω => r ω c) 2 (environmentLaw dfix)) :
    ∀ᵐ ω ∂environmentLaw dfix, ∀ t : ℝ≥0,
      MemLp (compensatedReward ω (fun x c => r (translate x ω) c) t) 2 (quenchedLaw ω 0) := by
  filter_upwards [ae_memLp_rewardSum_occupation r hm hI] with ω hω
  intro t
  exact (hω t).1.sub (hω t).2


/-- Simultaneously, the compensated reward is a square-integrable martingale,
and the squared marked sum minus its exact quadratic-rate integral is a martingale. -/
theorem ae_martingale_stationaryReward_square (r : Environment dfix → Choice → ℝ)
    (hm : ∀ c,Measurable (fun ω => r ω c))
    (hI : ∀ c,MemLp (fun ω => r ω c) 2 (environmentLaw dfix)) :
    ∀ᵐ ω ∂environmentLaw dfix,
      Martingale (compensatedReward ω (fun x c => r (translate x ω) c))
        walkHistoryFiltration (quenchedLaw ω 0) ∧
      (∀ t,MemLp (compensatedReward ω (fun x c => r (translate x ω) c) t) 2 (quenchedLaw ω 0)) ∧
      Martingale (compensatedReward ω (fun x c => (r (translate x ω) c)^2))
        walkHistoryFiltration (quenchedLaw ω 0) := by
  have h := ae_martingale_stationaryReward r hm (fun c => (hI c).integrable (by norm_num))
  have h2 := ae_memLp_compensatedReward r hm hI
  have h3 := ae_martingale_stationaryReward (fun ω c => (r ω c)^2)
    (fun c => (hm c).pow_const 2) (fun c => (hI c).integrable_sq)
  filter_upwards [h,h2,h3] with ω hm' hI' hsq
  exact ⟨hm',hI',hsq⟩

theorem memLp_stationaryCurrentReward (V : Axis → Environment dfix → ℝ)
    (hV : ∀ i,MemLp (V i) 2 (environmentLaw dfix)) (c : Choice) :
    MemLp (fun ω => stationaryCurrentReward V ω c) 2 (environmentLaw dfix) := by
  unfold stationaryCurrentReward currentReward
  by_cases h : c.2
  · simp only [h,if_true]
    exact (hV _).comp_measurePreserving (measurePreserving_translate _)
  · simp only [h]
    exact ((hV _).comp_measurePreserving (measurePreserving_translate _)).neg

/-- The current martingale and the compensator of its squared marked jumps,
under the quenched law for almost every environment. -/
theorem ae_martingale_currentReward_square (V : Axis → Environment dfix → ℝ)
    (hV : ∀ i,Measurable (V i)) (hI : ∀ i,MemLp (V i) 2 (environmentLaw dfix)) :
    ∀ᵐ ω ∂environmentLaw dfix,
      Martingale (compensatedReward ω (currentReward (fun i x => V i (translate x ω))))
        walkHistoryFiltration (quenchedLaw ω 0) ∧
      (∀ t,MemLp (compensatedReward ω (currentReward (fun i x => V i (translate x ω))) t)
        2 (quenchedLaw ω 0)) ∧
      Martingale (compensatedReward ω (fun x c => (currentReward (fun i y => V i (translate y ω)) x c)^2))
        walkHistoryFiltration (quenchedLaw ω 0) := by
  have h := ae_martingale_stationaryReward_square (stationaryCurrentReward V)
    (measurable_stationaryCurrentReward V hV) (memLp_stationaryCurrentReward V hI)
  simpa only [stationaryCurrentReward_translate] using h

theorem memLp_projectedCorrectedReward (p : Axis → ℝ) (u : Environment dfix → ℝ)
    (hu : MemLp u 2 (environmentLaw dfix)) (c : Choice) :
    MemLp (fun ω => projectedCorrectedReward p u ω c) 2 (environmentLaw dfix) := by
  unfold projectedCorrectedReward
  have hc : MemLp (fun _ : Environment dfix => projectedDisplacement p (spatialJump c)) 2 (environmentLaw dfix) := memLp_const _
  have ht : MemLp (fun ω => u (translate (spatialJump c) ω)) 2 (environmentLaw dfix) :=
    hu.comp_measurePreserving (measurePreserving_translate (spatialJump c))
  exact (hc.add ht).sub hu

/-- Square integrability of the corrected martingale and compensation of the
squared corrected jumps by the density of (martbr) in each projection. -/
theorem ae_martingale_projectedCorrected_square (p : Axis → ℝ) (u : Environment dfix → ℝ)
    (hu : Measurable u) (hI : MemLp u 2 (environmentLaw dfix)) :
    ∀ᵐ ω ∂environmentLaw dfix,
      Martingale (compensatedReward ω (fun x c => projectedCorrectedReward p u (translate x ω) c))
        walkHistoryFiltration (quenchedLaw ω 0) ∧
      (∀ t,MemLp (compensatedReward ω (fun x c => projectedCorrectedReward p u (translate x ω) c) t)
        2 (quenchedLaw ω 0)) ∧
      Martingale (compensatedReward ω (fun x c => (projectedCorrectedReward p u (translate x ω) c)^2))
        walkHistoryFiltration (quenchedLaw ω 0) :=
  ae_martingale_stationaryReward_square (projectedCorrectedReward p u)
    (measurable_projectedCorrectedReward p u hu) (memLp_projectedCorrectedReward p u hI)

end OrientedLines
