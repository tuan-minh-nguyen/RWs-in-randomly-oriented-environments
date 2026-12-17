module

public import OrientedLines.Model.ScaledPath

/-!
# Measurability of the walk at a fixed time

The number of jumps by a fixed time, and hence the position of the walk at that time,
are measurable functions of the sample point. We also record that the walk moves by one
unit per jump, so that each coordinate at time `t` is bounded by the number of jumps by
time `t`.
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace OrientedLines

open Classical in
noncomputable section

theorem measurable_arrivalTime (n : ℕ) : Measurable (fun g : ClockSpace => arrivalTime g n) := by
  unfold arrivalTime
  exact Finset.measurable_sum _ fun i _ => measurable_pi_apply i

theorem measurableSet_goodGaps : MeasurableSet {g : ClockSpace | GoodGaps g} := by
  have hpos : MeasurableSet {g : ClockSpace | ∀ n, 0 < g n} := by
    have h : {g : ClockSpace | ∀ n, 0 < g n} = ⋂ n, (fun g : ClockSpace => g n) ⁻¹' Set.Ioi 0 := by
      ext g; simp
    rw [h]
    exact MeasurableSet.iInter fun n => measurableSet_Ioi.preimage (measurable_pi_apply n)
  have hunb : MeasurableSet {g : ClockSpace | ∀ k : ℕ, ∃ n, (k : ℝ) < arrivalTime g n} := by
    have h : {g : ClockSpace | ∀ k : ℕ, ∃ n, (k : ℝ) < arrivalTime g n} =
        ⋂ k : ℕ, ⋃ n : ℕ, (fun g : ClockSpace => arrivalTime g n) ⁻¹' Set.Ioi (k : ℝ) := by
      ext g; simp
    rw [h]
    exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n =>
      measurableSet_Ioi.preimage (measurable_arrivalTime n)
  have hset : {g : ClockSpace | GoodGaps g} =
      {g : ClockSpace | ∀ n, 0 < g n} ∩ {g | ∀ k : ℕ, ∃ n, (k : ℝ) < arrivalTime g n} := by
    ext g
    constructor
    · intro h; exact ⟨h.positive, fun k => h.unbounded k⟩
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun t => ?_⟩
      obtain ⟨k, hk⟩ := exists_nat_gt t
      obtain ⟨n, hn⟩ := h2 k
      exact ⟨n, hk.trans hn⟩
  rw [hset]
  exact hpos.inter hunb

/-- the jump times of the clock of the walk depend measurably on the holding times -/
theorem measurable_jumpTime (n : ℕ) :
    Measurable (fun g : ClockSpace => (realizedJumpClock g).jumpTime n) := by
  classical
  have h : (fun g : ClockSpace => (realizedJumpClock g).jumpTime n) =
      fun g => if GoodGaps g then arrivalTime g n else ((n : ℝ) + 1) := by
    funext g
    by_cases hg : GoodGaps g
    · rw [if_pos hg, realizedJumpClock_of_good g hg]; rfl
    · rw [if_neg hg]
      unfold realizedJumpClock
      rw [dif_neg hg]
      rfl
  rw [h]
  exact Measurable.ite measurableSet_goodGaps (measurable_arrivalTime n) measurable_const

/-- `count t ≤ n` exactly when the jump number `n` has not yet occurred -/
theorem count_le_iff (c : JumpClock) (t : ℝ) (n : ℕ) : c.count t ≤ n ↔ t < c.jumpTime n := by
  constructor
  · intro h
    exact lt_of_lt_of_le (c.lt_jumpTime_count t) (c.strictMono.monotone h)
  · exact c.count_le_of_lt

/-- the number of jumps by a fixed time depends measurably on the holding times -/
theorem measurable_count (t : ℝ) :
    Measurable (fun g : ClockSpace => (realizedJumpClock g).count t) := by
  apply measurable_to_countable'
  intro n
  have h : (fun g : ClockSpace => (realizedJumpClock g).count t) ⁻¹' {n} =
      ((fun g : ClockSpace => (realizedJumpClock g).jumpTime n) ⁻¹' Set.Ioi t) \
        (⋃ m < n, (fun g : ClockSpace => (realizedJumpClock g).jumpTime m) ⁻¹' Set.Ioi t) := by
    ext g
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_Ioi,
      Set.mem_iUnion, not_exists]
    constructor
    · rintro rfl
      refine ⟨(realizedJumpClock g).lt_jumpTime_count t, ?_⟩
      intro m hm hlt
      exact absurd ((count_le_iff _ t m).2 hlt) (by omega)
    · rintro ⟨h1, h2⟩
      have hle : (realizedJumpClock g).count t ≤ n := (count_le_iff _ t n).2 h1
      rcases lt_or_eq_of_le hle with hlt | heq
      · exact absurd ((realizedJumpClock g).lt_jumpTime_count t)
          (h2 _ hlt)
      · exact heq
  rw [h]
  exact ((measurableSet_Ioi.preimage (measurable_jumpTime n)).diff
    (MeasurableSet.biUnion (Set.to_countable _)
      fun m _ => measurableSet_Ioi.preimage (measurable_jumpTime m)))

/-- The position of the walk at a fixed time is a measurable function of the sample point. -/
theorem measurable_continuousPath (start : Lattice) (t : ℝ) :
    Measurable (fun z : WalkSpace => continuousPath start z t) := by
  have hfun : Measurable (fun p : (ℕ → Choice) × ℕ => walkState start p.1 p.2) :=
    measurable_from_prod_countable_left (fun n => measurable_walkState start n)
  have hpair : Measurable (fun z : WalkSpace => (z.2, (realizedJumpClock z.1).count t)) :=
    measurable_snd.prodMk ((measurable_count t).comp measurable_fst)
  have heq : (fun z : WalkSpace => continuousPath start z t)
      = (fun p : (ℕ → Choice) × ℕ => walkState start p.1 p.2) ∘
        (fun z : WalkSpace => (z.2, (realizedJumpClock z.1).count t)) := rfl
  rw [heq]
  exact hfun.comp hpair

/-- The rescaled path evaluated at a fixed time is measurable. -/
theorem measurable_scaledPath_eval (a : Axis → ℝ) (T t : ℝ≥0) :
    Measurable (fun z : WalkSpace => scaledPath a T z t) := by
  have heq : (fun z : WalkSpace => scaledPath a T z t)
      = (rescale a) ∘ (fun z : WalkSpace => continuousPath 0 z ((T : ℝ) * (t : ℝ))) := rfl
  rw [heq]
  exact (measurable_of_countable _).comp (measurable_continuousPath 0 _)

/-! ## A pathwise bound: the walk moves at most one step per jump -/

/-- Every coordinate of the jump chain is bounded by the number of moves. -/
theorem abs_walkState_le (C : ℕ → Choice) (k : ℕ) (i : Axis) :
    |walkState 0 C k i| ≤ (k : ℤ) := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [walkState_succ]
      have hstep : |spatialJump (C k) i| ≤ 1 := by
        rcases hc : C k with ⟨j, b⟩
        by_cases hij : i = j
        · subst hij
          rcases sgn_eq_one_or b with h | h <;> simp [spatialJump, h, unitVec]
        · simp [spatialJump, unitVec, hij]
      calc |walkState 0 C k i + spatialJump (C k) i|
          ≤ |walkState 0 C k i| + |spatialJump (C k) i| := abs_add_le _ _
        _ ≤ (k : ℤ) + 1 := add_le_add ih hstep
        _ = ((k + 1 : ℕ) : ℤ) := by push_cast; ring

/-- Every coordinate of the walk at time `t` is bounded by the number of jumps by time `t`. -/
theorem abs_continuousPath_le (z : WalkSpace) (t : ℝ) (i : Axis) :
    |continuousPath 0 z t i| ≤ ((realizedJumpClock z.1).count t : ℤ) :=
  abs_walkState_le z.2 _ i

end

end OrientedLines
