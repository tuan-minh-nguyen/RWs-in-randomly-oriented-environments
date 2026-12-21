module

public import OrientedLines.Model.ClockRewardCompensator

/-! # Recovering the finite observed path from the walk filtration -/

@[expose] public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal

namespace OrientedLines

/-- The last available vertex after at most n jumps. -/
noncomputable def observedVertex (t : ℝ≥0) (n : ℕ) (z : WalkSpace) : Lattice :=
  walkState 0 z.2 (min n ((realizedJumpClock z.1).count t))

theorem measurable_history_observation_le {s t : ℝ≥0} (hst : s≤t) :
    Measurable[walkHistoryFiltration t] (walkObservation s) :=
  (measurable_walkObservation_history s).mono (walkHistoryFiltration.mono hst) le_rfl

theorem measurable_history_count (t : ℝ≥0) :
    Measurable[walkHistoryFiltration t] (fun z : WalkSpace => (realizedJumpClock z.1).count t) :=
  measurable_fst.comp (measurable_walkObservation_history t)

theorem measurable_history_vertex (t : ℝ≥0) (n : ℕ) :
    Measurable[walkHistoryFiltration t] (observedVertex t n) := by
  apply @measurable_to_countable' Lattice WalkSpace _ _ (walkHistoryFiltration t)
  intro x
  let Q := {q : ℚ // 0 ≤ (q : ℝ) ∧ (q : ℝ) ≤ (t : ℝ)}
  let A : Set WalkSpace := {z | (realizedJumpClock z.1).count t ≤ n ∧
    continuousPath 0 z t = x}
  let B (q : Q) : Set WalkSpace := {z | (realizedJumpClock z.1).count (q.1:ℝ) = n ∧
    continuousPath 0 z (q.1:ℝ) = x}
  have ha : MeasurableSet[walkHistoryFiltration t] A :=
    ((measurable_history_count t) measurableSet_Iic).inter
      (measurable_snd.comp (measurable_walkObservation_history t) (measurableSet_singleton x))
  have hb (q : Q) : MeasurableSet[walkHistoryFiltration t] (B q) := by
    let s : ℝ≥0 := ⟨q.1,q.2.1⟩
    have hs : s≤t := q.2.2
    let h := measurable_history_observation_le hs
    exact (measurable_fst.comp h (measurableSet_singleton n)).inter
      (measurable_snd.comp h (measurableSet_singleton x))
  have he : observedVertex t n ⁻¹' {x} = A ∪ ⋃ q : Q, B q := by
    ext z
    let c := realizedJumpClock z.1
    change walkState 0 z.2 (min n (c.count t)) = x ↔ z∈A ∪ ⋃ q : Q,B q
    constructor
    · intro hx
      by_cases h : c.count t≤n
      · left
        exact ⟨h,by simpa only [continuousPath,min_eq_right h] using hx⟩
      · right
        have hn : n<c.count t := Nat.lt_of_not_ge h
        rw [min_eq_left hn.le] at hx
        have ht : (c.holdingStart n) < (t:ℝ) := by
          cases n with
          | zero =>
            change 0 < (t:ℝ)
            exact c.first_pos.trans_le (c.jumpTime_le_of_lt_count hn)
          | succ k =>
            change c.jumpTime k < (t:ℝ)
            exact (c.strictMono (Nat.lt_succ_self k)).trans_le
              (c.jumpTime_le_of_lt_count hn)
        have hstart : 0≤c.holdingStart n := by
          cases n with
          | zero => exact le_rfl
          | succ k => exact c.first_pos.le.trans (c.strictMono.monotone (Nat.zero_le _))
        have hnext : c.holdingStart n < c.jumpTime n := by
          cases n with
          | zero => exact c.first_pos
          | succ k => exact c.strictMono (Nat.lt_succ_self k)
        obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn (lt_min ht hnext)
        have hq₀ : 0≤(q:ℝ) := hstart.trans hq₁.le
        have hqt : (q:ℝ)≤t := (lt_min_iff.mp hq₂).1.le
        have hqc : c.count (q:ℝ) = n := by
          cases n with
          | zero => exact (c.count_eq_zero_iff _).2 (lt_min_iff.mp hq₂).2
          | succ k =>
            exact (c.count_eq_succ_iff _ k).2 ⟨hq₁.le,(lt_min_iff.mp hq₂).2⟩
        refine mem_iUnion.2 ⟨⟨q,hq₀,hqt⟩,hqc,?_⟩
        change walkState 0 z.2 (c.count (q:ℝ)) = x
        rwa [hqc]
    · rintro (h|h)
      · rw [min_eq_right h.1]
        exact h.2
      · obtain ⟨q,hq⟩ := mem_iUnion.1 h
        have hq₁ : c.count (q.1:ℝ)=n := hq.1
        have hq₂ : n≤c.count t := hq₁ ▸ c.monotone_count q.2.2
        rw [min_eq_left hq₂]
        have hqx : walkState 0 z.2 (c.count (q.1:ℝ)) = x := hq.2
        simpa only [hq₁] using hqx
  rw [he]
  exact ha.union (MeasurableSet.iUnion hb)

/-- The n-th arrival time truncated at the observation time. -/
noncomputable def observedArrival (t : ℝ≥0) (n : ℕ) (z : WalkSpace) : ℝ :=
  min (t:ℝ) ((realizedJumpClock z.1).jumpTime n)

theorem measurable_history_arrival (t : ℝ≥0) (n : ℕ) :
    Measurable[walkHistoryFiltration t] (observedArrival t n) := by
  apply measurable_of_Iic
  intro a
  by_cases hat : (t:ℝ)≤a
  · have he : observedArrival t n ⁻¹' Iic a = univ := by
      ext z
      simp [observedArrival,hat]
    rw [he]
    exact MeasurableSet.univ
  · by_cases ha : 0≤a
    · let s : ℝ≥0 := ⟨a,ha⟩
      have hs : s≤t := (not_le.mp hat).le
      have he : observedArrival t n ⁻¹' Iic a =
          {z | n < (realizedJumpClock z.1).count s} := by
        ext z
        simp only [mem_preimage,mem_Iic,observedArrival,min_le_iff,hat,false_or,Set.mem_ofPred_eq]
        exact ⟨fun h => (realizedJumpClock z.1).lt_count_of_jumpTime_le h,
          fun h => (realizedJumpClock z.1).jumpTime_le_of_lt_count h⟩
      rw [he]
      exact (measurable_fst.comp (measurable_history_observation_le hs)) measurableSet_Ioi
    · have he : observedArrival t n ⁻¹' Iic a = ∅ := by
        ext z
        simp only [mem_preimage,mem_Iic,observedArrival,min_le_iff,hat,false_or,mem_empty_iff_false]
        exact iff_false_intro (not_le.mpr ((not_le.mp ha).trans_le
          ((realizedJumpClock z.1).first_pos.le.trans
            ((realizedJumpClock z.1).strictMono.monotone (Nat.zero_le n)))))
      rw [he]
      exact @MeasurableSet.empty WalkSpace (walkHistoryFiltration t)


theorem spatialJump_injective : Function.Injective spatialJump := by
  decide

/-- Sum of the rewards of the jumps up to and including t. -/
noncomputable def walkRewardSum (r : Lattice → Choice → ℝ) (t : ℝ≥0)
    (z : WalkSpace) : ℝ :=
  ∑ n ∈ Finset.range ((realizedJumpClock z.1).count t), r (walkState 0 z.2 n) (z.2 n)

private theorem measurable_variable_sum {E : Type*} [MeasurableSpace E]
    (F : ℕ → E → ℝ) (N : E → ℕ) (hF : ∀ n,Measurable (F n)) (hN : Measurable N) :
    Measurable (fun z => ∑ n ∈ Finset.range (N z), F n z) := by
  have hG : Measurable (fun p : E × ℕ => ∑ n ∈ Finset.range p.2,F n p.1) :=
    measurable_from_prod_countable_left fun k => Finset.measurable_sum (Finset.range k) fun i _ => hF i
  exact hG.comp (measurable_id.prodMk hN)

theorem measurable_history_rewardSum (r : Lattice → Choice → ℝ) (t : ℝ≥0) :
    Measurable[walkHistoryFiltration t] (walkRewardSum r t) := by
  let F (n : ℕ) (z : WalkSpace) := r (observedVertex t n z)
    (Function.invFun spatialJump (observedVertex t (n+1) z - observedVertex t n z))
  have hF n : Measurable[walkHistoryFiltration t] (F n) := by
    exact (measurable_of_countable (fun p : Lattice × Lattice =>
      r p.1 (Function.invFun spatialJump (p.2-p.1)))).comp
      ((measurable_history_vertex t n).prodMk (measurable_history_vertex t (n+1)))
  have hmeas := @measurable_variable_sum WalkSpace (walkHistoryFiltration t)
    F (fun z => (realizedJumpClock z.1).count t) hF (measurable_history_count t)
  convert hmeas using 1
  funext z
  unfold walkRewardSum
  refine Finset.sum_congr rfl fun n hn => ?_
  have h : n < (realizedJumpClock z.1).count t := Finset.mem_range.mp hn
  simp only [F,observedVertex,min_eq_left h.le,min_eq_left (Nat.succ_le_of_lt h),walkState_succ,
    add_sub_cancel_left]
  exact congrArg (r (walkState 0 z.2 n)) ((Function.leftInverse_invFun spatialJump_injective (z.2 n)).symm)

/-- The elapsed part of holding interval n by time t, using the realized clock
(including its harmless convention on exceptional clock samples). -/
noncomputable def observedHolding (t : ℝ≥0) (n : ℕ) (z : WalkSpace) : ℝ :=
  observedArrival t n z - match n with
    | 0 => 0
    | k+1 => observedArrival t k z

theorem measurable_history_holding (t : ℝ≥0) (n : ℕ) :
    Measurable[walkHistoryFiltration t] (observedHolding t n) := by
  cases n with
  | zero =>
    unfold observedHolding
    exact (measurable_history_arrival t 0).sub measurable_const
  | succ k =>
    exact (measurable_history_arrival t (k+1)).sub (measurable_history_arrival t k)

/-- The ordinary time integral of an observable of the position. -/
noncomputable def walkOccupation (f : Lattice → ℝ) (t : ℝ≥0) (z : WalkSpace) : ℝ :=
  ∫ s in (0:ℝ)..t, f (continuousPath 0 z s)

theorem walkOccupation_eq_sum (f : Lattice → ℝ) (t : ℝ≥0) (z : WalkSpace) :
    walkOccupation f t z =
      ∑ n ∈ Finset.range ((realizedJumpClock z.1).count t+1),
        observedHolding t n z * f (observedVertex t n z) := by
  let c := realizedJumpClock z.1
  let N := c.count t
  change (∫ s in (0:ℝ)..t, (f ∘ walkState 0 z.2) (c.count s)) = _
  rw [c.integral_subordinate (f ∘ walkState 0 z.2) t]
  rw [Finset.sum_range_succ]
  have hbefore (n : ℕ) (hn : n<N) :
      observedHolding t n z = c.holdingTime n := by
    have hn' : c.jumpTime n≤t := c.jumpTime_le_of_lt_count hn
    cases n with
    | zero =>
      simp [observedHolding,observedArrival,c,JumpClock.holdingTime,JumpClock.holdingStart, min_eq_right hn']
    | succ k =>
      have hk : c.jumpTime k≤t := c.jumpTime_le_of_lt_count (by omega)
      change min (t:ℝ) (c.jumpTime (k+1)) - min (t:ℝ) (c.jumpTime k) =
        c.jumpTime (k+1) - c.jumpTime k
      rw [min_eq_right hn',min_eq_right hk]
  have hend : observedHolding t N z = (t:ℝ)-c.holdingStart N := by
    have hn : (t:ℝ)<c.jumpTime N := c.lt_jumpTime_count t
    cases hN : N with
    | zero =>
      rw [hN] at hn
      change min (t:ℝ) (c.jumpTime 0)-0 = t-0
      rw [min_eq_left hn.le]
    | succ k =>
      rw [hN] at hn
      have hk : k<c.count t := by change k<N; omega
      change min (t:ℝ) (c.jumpTime (k+1)) - min (t:ℝ) (c.jumpTime k) =
        t-c.jumpTime k
      rw [min_eq_left hn.le,min_eq_right (c.jumpTime_le_of_lt_count hk)]
  have hs : ∑ n ∈ Finset.range N, c.holdingTime n • (f ∘ walkState 0 z.2) n =
      ∑ n ∈ Finset.range N, observedHolding t n z * f (observedVertex t n z) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    have hh := Finset.mem_range.mp hn
    rw [hbefore n hh]
    simp [observedVertex,c,N,min_eq_left hh.le,smul_eq_mul]
  change (∑ n ∈ Finset.range N,c.holdingTime n • (f ∘ walkState 0 z.2) n) +
    ((t:ℝ)-c.holdingStart N) • (f ∘ walkState 0 z.2) N =
    (∑ n ∈ Finset.range N,observedHolding t n z * f (observedVertex t n z)) +
      observedHolding t N z * f (observedVertex t N z)
  rw [hs,hend]
  simp [observedVertex,N,c,smul_eq_mul]

theorem measurable_history_occupation (f : Lattice → ℝ) (t : ℝ≥0) :
    Measurable[walkHistoryFiltration t] (walkOccupation f t) := by
  let F (n : ℕ) (z : WalkSpace) := observedHolding t n z * f (observedVertex t n z)
  have hF n : Measurable[walkHistoryFiltration t] (F n) :=
    (measurable_history_holding t n).mul
      ((measurable_of_countable f).comp (measurable_history_vertex t n))
  have hN : Measurable[walkHistoryFiltration t]
      (fun z : WalkSpace => (realizedJumpClock z.1).count t+1) :=
    (measurable_history_count t).add measurable_const
  have h := @measurable_variable_sum WalkSpace (walkHistoryFiltration t)
    F (fun z => (realizedJumpClock z.1).count t+1) hF hN
  convert h using 1
  funext z
  exact walkOccupation_eq_sum f t z

end OrientedLines
