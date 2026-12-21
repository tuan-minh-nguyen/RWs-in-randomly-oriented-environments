module
public import OrientedLines.Model.ShiftedRewardCompensation
public import OrientedLines.Path.ClockTimeChange
public import Mathlib.Topology.Order.LeftRightLim

/-! # Jumps of the compensated reward process -/
@[expose] public section
open Filter Set MeasureTheory
open scoped Topology NNReal ENNReal
namespace OrientedLines

/-- At an actual jump time, the left limit of the compensated reward
differs from its value by precisely the mark of that jump. -/
theorem tendsto_compensatedReward_before_jump {dfix : ℕ}
    (ω : Environment dfix) (r : Lattice→Choice→ℝ) (z : WalkSpace) (n : ℕ) :
    let c := realizedJumpClock z.1
    let t := (c.jumpTime n).toNNReal
    Tendsto (fun u : ℝ≥0=>compensatedReward ω r u z) (𝓝[<]t)
      (𝓝 (compensatedReward ω r t z-r (walkState 0 z.2 n) (z.2 n))) := by
  dsimp only
  let c := realizedJumpClock z.1
  let t := (c.jumpTime n).toNNReal
  change Tendsto (fun u : ℝ≥0=>compensatedReward ω r u z) (𝓝[<]t) (𝓝 (compensatedReward ω r t z-r (walkState 0 z.2 n) (z.2 n)))
  have htpos : 0<c.jumpTime n := c.first_pos.trans_le (c.strictMono.monotone (Nat.zero_le n))
  have ht : (t:ℝ)=c.jumpTime n := Real.coe_toNNReal _ htpos.le
  have hs : c.holdingStart n<c.jumpTime n := c.holdingStart_lt_jumpTime n
  have hnear : ∀ᶠ u : ℝ≥0 in 𝓝[<]t,c.count u=n := by
    have hO : {u : ℝ≥0 | c.holdingStart n<(u:ℝ)} ∈ 𝓝 t :=
      (NNReal.continuous_coe.continuousAt) (Ioi_mem_nhds (ht ▸ hs))
    filter_upwards [mem_nhdsWithin_of_mem_nhds hO,self_mem_nhdsWithin] with u hu hlt
    exact c.count_eq_of_holdingStart hu.le (by rw [←ht]; exact_mod_cast (show u<t from hlt))
  have hsum : ∀ᶠ u : ℝ≥0 in 𝓝[<]t,walkRewardSum r u z=∑ k∈Finset.range n,r (walkState 0 z.2 k) (z.2 k) := by
    filter_upwards [hnear] with u hu
    unfold walkRewardSum
    rw [hu]
  have hT := (tendsto_const_nhds (x:=∑ k∈Finset.range n,r (walkState 0 z.2 k) (z.2 k))).sub ((continuous_walkOccupation (rewardRate ω r) z).continuousAt.continuousWithinAt :
    Tendsto (fun u=>walkOccupation (rewardRate ω r) u z) (𝓝[<]t) (𝓝 (walkOccupation (rewardRate ω r) t z)))
  have hM : Tendsto (fun u : ℝ≥0=>compensatedReward ω r u z) (𝓝[<]t)
      (𝓝 ((∑ k∈Finset.range n,r (walkState 0 z.2 k) (z.2 k))-walkOccupation (rewardRate ω r) t z)) := by
    apply hT.congr'
    filter_upwards [hsum] with u hu
    simp only [compensatedReward,hu]
  have hcount : c.count t=n+1 := by rw [ht,c.count_jumpTime]
  have he : compensatedReward ω r t z-r (walkState 0 z.2 n) (z.2 n)=
      (∑ k∈Finset.range n,r (walkState 0 z.2 k) (z.2 k))-walkOccupation (rewardRate ω r) t z := by
    unfold compensatedReward walkRewardSum
    rw [hcount,Finset.sum_range_succ]
    ring
  rwa [he]

/-- Away from the jump times the compensated reward is continuous. -/
theorem continuousAt_compensatedReward_of_not_jump {dfix : ℕ}
    (ω : Environment dfix) (r : Lattice→Choice→ℝ) (z : WalkSpace) (t : ℝ≥0)
    (ht : 0<t) (hn : ∀ n : ℕ,(t:ℝ)≠(realizedJumpClock z.1).jumpTime n) :
    ContinuousAt (fun u=>compensatedReward ω r u z) t := by
  let c := realizedJumpClock z.1
  let N := c.count t
  have hstart : c.holdingStart N<(t:ℝ) := by
    have h := c.holdingStart_count_le (NNReal.coe_nonneg t)
    change c.holdingStart N≤(t:ℝ) at h
    apply lt_of_le_of_ne h
    cases hN : N with
    | zero =>
      exact ne_of_lt (by exact_mod_cast ht)
    | succ k =>
      exact (hn k).symm
  have hend : (t:ℝ)<c.jumpTime N := c.lt_jumpTime_count _
  have hnear : ∀ᶠ u : ℝ≥0 in 𝓝 t,c.count u=N := by
    have h₀ := NNReal.continuous_coe.continuousAt (Ioi_mem_nhds hstart)
    have h₁ := NNReal.continuous_coe.continuousAt (Iio_mem_nhds hend)
    filter_upwards [h₀,h₁] with u hu hv
    exact c.count_eq_of_holdingStart hu.le hv
  have he : ∀ᶠ u : ℝ≥0 in 𝓝 t,walkRewardSum r u z=walkRewardSum r t z := by
    filter_upwards [hnear] with u hu
    unfold walkRewardSum
    change (∑ k∈Finset.range (c.count u),r (walkState 0 z.2 k) (z.2 k))=_
    rw [hu]
  have h := (continuousAt_const (x:=t) (y:=walkRewardSum r t z)).sub
    (continuous_walkOccupation (rewardRate ω r) z).continuousAt
  apply h.congr
  filter_upwards [he] with u hu
  simp only [compensatedReward,hu]
  rfl

/-- Exact difference from the left limit at a jump time. -/
theorem compensatedReward_sub_leftLim_at_jump {dfix : ℕ}
    (ω : Environment dfix) (r : Lattice→Choice→ℝ) (z : WalkSpace) (n : ℕ) :
    let t := ((realizedJumpClock z.1).jumpTime n).toNNReal
    compensatedReward ω r t z-(fun u=>compensatedReward ω r u z).leftLim t =
      r (walkState 0 z.2 n) (z.2 n) := by
  dsimp only
  let c := realizedJumpClock z.1
  let t := (c.jumpTime n).toNNReal
  have ht : 0<t := Real.toNNReal_pos.2 (c.first_pos.trans_le (c.strictMono.monotone (Nat.zero_le n)))
  letI : (𝓝[<]t).NeBot := nhdsLT_neBot_of_exists_lt ⟨0,ht⟩
  change compensatedReward ω r t z-(fun u=>compensatedReward ω r u z).leftLim t = _
  rw [leftLim_eq_of_tendsto (tendsto_compensatedReward_before_jump ω r z n)]
  ring

/-- The marks in the stationary compensation formula are precisely
the jumps of the corrected martingale at the arrival times. -/
theorem shiftedProjectedCorrected_sub_leftLim_at_arrival {dfix R : ℕ} [NeZero R]
    (p : Axis→ℝ) (u : ShiftedEnvironment dfix R→ℝ)
    (q : ShiftedWalkSpace dfix R) (h : GoodGaps q.1.2.1) (n : ℕ) :
    let t := (arrivalTime q.1.2.1 n).toNNReal
    let M := fun v : ℝ≥0=>compensatedReward q.1.1
      (fun x c=>shiftedProjectedCorrectedReward p u (shiftedTranslate x (q.1.1,q.2)) c) v q.1.2
    M t-M.leftLim t=shiftedProjectedCorrectedReward p u (shiftedEnvAtJump n q) (q.1.2.2 n) := by
  have hM := compensatedReward_sub_leftLim_at_jump q.1.1
    (fun x c=>shiftedProjectedCorrectedReward p u (shiftedTranslate x (q.1.1,q.2)) c) q.1.2 n
  dsimp only at hM ⊢
  rw [realizedJumpClock_of_good _ h,goodJumpClock_jumpTime] at hM
  exact hM

end OrientedLines
