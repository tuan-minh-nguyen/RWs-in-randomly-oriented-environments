module
public import OrientedLines.Model.MixedDyadicMartingale
public import OrientedLines.Model.CorrectorStopping
public import OrientedLines.Path.HalfLineLaws
public import OrientedLines.Model.RewardJumps

/-! # Continuous interpolation of compensated rewards -/
@[expose] public section
open MeasureTheory Filter Set Finset ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace OrientedLines
open Discrete Analysis

/-- Interpolate a completed jump during the subsequent holding interval.
The error from the jump sum is bounded by the size of the last jump. -/
noncomputable def rewardRamp (c : JumpClock) (k : ℕ) (t : ℝ≥0) : ℝ :=
  max 0 (min 1 (((t:ℝ)-c.jumpTime k)/(c.jumpTime (k+1)-c.jumpTime k)))

theorem continuous_rewardRamp (c : JumpClock) (k : ℕ) : Continuous (rewardRamp c k) := by
  unfold rewardRamp
  fun_prop

theorem rewardRamp_eq_zero (c : JumpClock) (k : ℕ) {t : ℝ≥0} (ht : (t:ℝ)≤c.jumpTime k) :
    rewardRamp c k t=0 := by
  unfold rewardRamp
  apply max_eq_left
  exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 ht) (sub_pos.2 (c.strictMono (Nat.lt_succ_self _))).le)

theorem rewardRamp_eq_one (c : JumpClock) (k : ℕ) {t : ℝ≥0} (ht : c.jumpTime (k+1)≤(t:ℝ)) :
    rewardRamp c k t=1 := by
  unfold rewardRamp
  rw [min_eq_left ((le_div_iff₀ (sub_pos.2 (c.strictMono (Nat.lt_succ_self _)))).2 (by linarith)),
    max_eq_right zero_le_one]

theorem rewardRamp_nonneg (c : JumpClock) (k : ℕ) (t : ℝ≥0) : 0≤rewardRamp c k t :=
  le_max_left _ _

theorem rewardRamp_le_one (c : JumpClock) (k : ℕ) (t : ℝ≥0) : rewardRamp c k t≤1 :=
  max_le zero_le_one (min_le_left _ _)

noncomputable def smoothRewardSum (r : Lattice→Choice→ℝ) (t : ℝ≥0) (z : WalkSpace) : ℝ :=
  ∑ k∈Finset.range ((realizedJumpClock z.1).count t),
    rewardRamp (realizedJumpClock z.1) k t*r (walkState 0 z.2 k) (z.2 k)

theorem smoothRewardSum_eq_of_count_le (r : Lattice→Choice→ℝ) (t : ℝ≥0) (z : WalkSpace)
    (N : ℕ) (hN : (realizedJumpClock z.1).count t≤N) :
    smoothRewardSum r t z=∑ k∈Finset.range N,
      rewardRamp (realizedJumpClock z.1) k t*r (walkState 0 z.2 k) (z.2 k) := by
  unfold smoothRewardSum
  apply Finset.sum_subset (Finset.range_mono hN)
  intro k hk hn
  have ht : (t:ℝ)<(realizedJumpClock z.1).jumpTime k :=
    ((realizedJumpClock z.1).lt_jumpTime_count t).trans_le
      ((realizedJumpClock z.1).strictMono.monotone (by simpa only [Finset.mem_range,not_lt] using hn))
  rw [rewardRamp_eq_zero _ _ ht.le,zero_mul]

theorem continuous_smoothRewardSum (r : Lattice→Choice→ℝ) (z : WalkSpace) :
    Continuous (fun t=>smoothRewardSum r t z) := by
  apply continuous_iff_continuousAt.2
  intro t
  let c := realizedJumpClock z.1
  let N := c.count t
  have h : ∀ᶠ u : ℝ≥0 in 𝓝 t, c.count u≤N := by
    have hnear : ∀ᶠ u : ℝ≥0 in 𝓝 t,(u:ℝ)<c.jumpTime N :=
      NNReal.continuous_coe.continuousAt (Iio_mem_nhds (c.lt_jumpTime_count t))
    filter_upwards [hnear] with u hu
    by_contra! hn
    exact (not_le_of_gt hu) (c.jumpTime_le_of_lt_count hn)
  have hc : Continuous (fun u : ℝ≥0=>∑ k∈Finset.range N,
      rewardRamp c k u*r (walkState 0 z.2 k) (z.2 k)) :=
    continuous_finset_sum _ fun k _=>(continuous_rewardRamp c k).mul continuous_const
  exact hc.continuousAt.congr (h.mono fun u hu=>(smoothRewardSum_eq_of_count_le r u z N hu).symm)

theorem measurable_rewardRamp (k : ℕ) (t : ℝ≥0) :
    Measurable (fun z : WalkSpace=>rewardRamp (realizedJumpClock z.1) k t) := by
  unfold rewardRamp
  exact measurable_const.max (measurable_const.min
    ((measurable_const.sub ((measurable_jumpTime k).comp measurable_fst)).div
      (((measurable_jumpTime (k+1)).comp measurable_fst).sub ((measurable_jumpTime k).comp measurable_fst))))

theorem measurable_smoothRewardSum (r : Lattice→Choice→ℝ) (t : ℝ≥0) :
    Measurable (smoothRewardSum r t) := by
  unfold smoothRewardSum
  apply measurable_variable_sum
  · intro k
    exact (measurable_rewardRamp k t).mul ((measurable_of_countable (fun p : Lattice×Choice=>r p.1 p.2)).comp
      (((measurable_walkState 0 k).comp measurable_snd).prodMk ((measurable_pi_apply k).comp measurable_snd)))
  · exact (measurable_count t).comp measurable_fst

theorem smoothRewardSum_difference (r : Lattice→Choice→ℝ) (t : ℝ≥0) (z : WalkSpace) :
    let c := realizedJumpClock z.1
    let N := c.count t
    walkRewardSum r t z-smoothRewardSum r t z =
      if N=0 then 0 else (1-rewardRamp c (N-1) t)*r (walkState 0 z.2 (N-1)) (z.2 (N-1)) := by
  dsimp only
  let c := realizedJumpClock z.1
  let N := c.count t
  change (∑ k∈Finset.range N,r (walkState 0 z.2 k) (z.2 k))-
    (∑ k∈Finset.range N,rewardRamp c k t*r (walkState 0 z.2 k) (z.2 k))=
    if N=0 then 0 else (1-rewardRamp c (N-1) t)*r (walkState 0 z.2 (N-1)) (z.2 (N-1))
  cases hN : N with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ]
    have h : (∑ k∈Finset.range n,rewardRamp c k t*r (walkState 0 z.2 k) (z.2 k)) =
        ∑ k∈Finset.range n,r (walkState 0 z.2 k) (z.2 k) := by
      apply Finset.sum_congr rfl
      intro k hk
      have ht := c.jumpTime_le_of_lt_count (t:=t) (n:=k+1) (by have hh := Finset.mem_range.mp hk; omega)
      rw [rewardRamp_eq_one c k ht,one_mul]
    rw [h]
    simp only [Nat.succ_ne_zero,if_false,Nat.succ_sub_one]
    ring

variable {dfix R : ℕ} [NeZero R]
noncomputable def smoothMixedMartingale (κ : Environment dfix→Site 3→Axis→Axis→ℝ)
    (s a T : ℝ) (w : ShiftedEnvironment dfix R) (i : Axis) (t : ℝ≥0) (z : WalkSpace) : ℝ :=
  let r := fun x c=>mixedNormalizedReward κ s a T (shiftedTranslate x w) c i
  smoothRewardSum r t z-walkOccupation (rewardRate w.1 r) t z

theorem continuous_smoothMixedMartingale (κ : Environment dfix→Site 3→Axis→Axis→ℝ)
    (s a T : ℝ) (w : ShiftedEnvironment dfix R) (i : Axis) (z : WalkSpace) :
    Continuous (fun t=>smoothMixedMartingale κ s a T w i t z) :=
  (continuous_smoothRewardSum _ z).sub (continuous_walkOccupation _ z)

theorem measurable_smoothMixedMartingale (κ : Environment dfix→Site 3→Axis→Axis→ℝ)
    (s a T : ℝ) (w : ShiftedEnvironment dfix R) (i : Axis) (t : ℝ≥0) :
    Measurable (smoothMixedMartingale κ s a T w i t) :=
  (measurable_smoothRewardSum _ t).sub ((measurable_history_occupation _ t).mono (walkHistoryFiltration.le t) le_rfl)

theorem mixedMartingale_smooth_error_four_le (κ : Environment dfix→Site 3→Axis→Axis→ℝ)
    (s a T : ℝ) (S : ℝ≥0) (q : ShiftedWalkSpace dfix R) (hgood : GoodGaps q.1.2.1)
    (t : ℝ≥0) (ht : t≤S) :
    ENNReal.ofReal ((∑ i : Axis, (mixedMartingale κ s a T (q.1.1,q.2) i t q.1.2-
        smoothMixedMartingale κ s a T (q.1.1,q.2) i t q.1.2)^2)^2)≤
      mixedVectorJumpFourth κ s a T S q := by
  let c := realizedJumpClock q.1.2.1
  let N := c.count t
  have h (i : Axis) : mixedMartingale κ s a T (q.1.1,q.2) i t q.1.2-
      smoothMixedMartingale κ s a T (q.1.1,q.2) i t q.1.2 =
      if N=0 then 0 else (1-rewardRamp c (N-1) t)*mixedNormalizedReward κ s a T
        (shiftedEnvAtJump (N-1) q) (q.1.2.2 (N-1)) i := by
    unfold mixedMartingale smoothMixedMartingale compensatedReward
    rw [sub_sub_sub_cancel_right]
    exact smoothRewardSum_difference _ _ _
  simp_rw [h]
  by_cases hN : N=0
  · simp [hN]
  · simp only [hN,if_false]
    have hjump : jumpDuring 0 S (N-1) q.1.2.1=1 := by
      have hpos : 0<c.jumpTime (N-1) := c.first_pos.trans_le (c.strictMono.monotone (Nat.zero_le _))
      have hle : c.jumpTime (N-1)≤(S:ℝ) := (c.jumpTime_le_of_lt_count (show N-1<c.count t by omega)).trans (by exact_mod_cast ht)
      have he : c.jumpTime (N-1)=arrivalTime q.1.2.1 (N-1) := by
        dsimp [c]
        rw [realizedJumpClock_of_good _ hgood,goodJumpClock_jumpTime]
      simp [jumpDuring,Set.indicator,←he,hpos,hle]
    refine le_trans ?_ (ENNReal.le_tsum (f:=fun n=>ENNReal.ofReal ((∑ i : Axis,
      (mixedNormalizedReward κ s a T (shiftedEnvAtJump n q) (q.1.2.2 n) i)^2)^2)*
      jumpDuring 0 S n q.1.2.1) (N-1))
    rw [hjump,mul_one]
    apply ENNReal.ofReal_le_ofReal
    apply pow_le_pow_left₀ (Finset.sum_nonneg fun _ _=>sq_nonneg _) ?_ 2
    apply Finset.sum_le_sum
    intro i _
    rw [mul_pow]
    have hfactor : (1-rewardRamp c (N-1) t)^2≤1 := by
      have h₀ := rewardRamp_nonneg c (N-1) t
      have h₁ := rewardRamp_le_one c (N-1) t
      nlinarith
    exact mul_le_of_le_one_left (sq_nonneg _) hfactor

end OrientedLines
