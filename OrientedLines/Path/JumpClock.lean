module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Nonexplosive jump clocks and occupied-state integrals

A `JumpClock` is a strictly increasing sequence of positive jump times which is
unbounded on every finite horizon. Its count at `t` is the least index whose
jump time is strictly larger than `t`; consequently jumps at `T n` are already
included at time `T n`.

We prove three pathwise facts, without introducing a probability measure:

* the count is monotone and measurable;
* every sequence subordinated by the count is cadlag (right-continuous with a
  left limit at every real time);
* the Lebesgue interval integral of an occupied-state sequence is the exact
  sum of its holding-time contributions, including the unfinished last holding
  interval.

No exponential law or independence is assumed here.
-/

@[expose] public section

open Filter Finset Function MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal Interval Topology

namespace OrientedLines

/-- A strictly increasing, nonexploding family of positive jump times. -/
structure JumpClock where
  jumpTime : ℕ → ℝ
  first_pos : 0 < jumpTime 0
  strictMono : StrictMono jumpTime
  unbounded (t : ℝ) : ∃ n, t < jumpTime n

namespace JumpClock

variable (c : JumpClock)

/-- Number of jumps which have occurred by `t`, with the jump at `t` included. -/
noncomputable def count (t : ℝ) : ℕ := Nat.find (c.unbounded t)

lemma lt_jumpTime_count (t : ℝ) : t < c.jumpTime (c.count t) :=
  Nat.find_spec (c.unbounded t)

lemma count_le_of_lt {t : ℝ} {n : ℕ} (h : t < c.jumpTime n) : c.count t ≤ n :=
  Nat.find_min' (c.unbounded t) h

lemma jumpTime_le_of_lt_count {t : ℝ} {n : ℕ} (h : n < c.count t) :
    c.jumpTime n ≤ t :=
  le_of_not_gt (Nat.find_min (c.unbounded t) h)

lemma lt_count_of_jumpTime_le {t : ℝ} {n : ℕ} (h : c.jumpTime n ≤ t) :
    n < c.count t := by
  by_contra hn
  have hcn : c.count t ≤ n := Nat.le_of_not_gt hn
  exact (not_le_of_gt (c.lt_jumpTime_count t))
    ((c.strictMono.monotone hcn).trans h)

lemma monotone_count : Monotone c.count := by
  intro s t hst
  by_contra h
  have hts : c.count t < c.count s := Nat.lt_of_not_ge h
  exact (not_le_of_gt (c.lt_jumpTime_count t))
    ((c.jumpTime_le_of_lt_count (t := s) hts).trans hst)

@[simp] lemma count_eq_zero_iff (t : ℝ) : c.count t = 0 ↔ t < c.jumpTime 0 := by
  exact Nat.find_eq_zero (c.unbounded t)

lemma count_eq_succ_iff (t : ℝ) (n : ℕ) :
    c.count t = n + 1 ↔ c.jumpTime n ≤ t ∧ t < c.jumpTime (n + 1) := by
  constructor
  · intro h
    rw [← h]
    exact ⟨c.jumpTime_le_of_lt_count (by omega), c.lt_jumpTime_count t⟩
  · rintro ⟨hlower, hupper⟩
    apply (Nat.find_eq_iff (c.unbounded t)).2
    refine ⟨hupper, fun m hm => not_lt_of_ge ?_⟩
    exact (c.strictMono.monotone (Nat.le_of_lt_succ hm)).trans hlower

@[simp] lemma count_jumpTime (n : ℕ) : c.count (c.jumpTime n) = n + 1 := by
  rw [count_eq_succ_iff]
  exact ⟨le_rfl, c.strictMono (Nat.lt_succ_self n)⟩

lemma count_eq_zero_on_Ioo {a : ℝ} :
    Set.EqOn c.count (fun _ => 0) (Set.Ioo a (c.jumpTime 0)) := by
  intro t ht
  exact (c.count_eq_zero_iff t).2 ht.2

lemma count_eq_succ_on_Ioo (n : ℕ) :
    Set.EqOn c.count (fun _ => n + 1) (Set.Ioo (c.jumpTime n) (c.jumpTime (n + 1))) := by
  intro t ht
  exact (c.count_eq_succ_iff t n).2 ⟨ht.1.le, ht.2⟩

lemma measurable_count : Measurable c.count := by
  apply measurable_to_countable'
  intro n
  cases n with
  | zero =>
      have hset : c.count ⁻¹' {0} = Set.Iio (c.jumpTime 0) := by
        ext t
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Iio]
        exact c.count_eq_zero_iff t
      rw [hset]
      exact measurableSet_Iio
  | succ n =>
      have hset : c.count ⁻¹' {n + 1} = Set.Ico (c.jumpTime n) (c.jumpTime (n + 1)) := by
        ext t
        simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_Ico]
        exact c.count_eq_succ_iff t n
      rw [hset]
      exact measurableSet_Ico

/-- Cadlag on the whole real time line: right-continuous, with a left limit at
every point. This makes both properties explicit rather than relying on a
project-specific abbreviation. -/
def IsCadlagPath {E : Type*} [TopologicalSpace E] (X : ℝ → E) : Prop :=
  (∀ t, ContinuousWithinAt X (Set.Ioi t) t) ∧
    (∀ t, ∃ l, Tendsto X (𝓝[<] t) (𝓝 l))

lemma isCadlagPath_subordinate {E : Type*} [TopologicalSpace E] (A : ℕ → E) :
    IsCadlagPath (fun t => A (c.count t)) := by
  constructor
  · intro t
    apply (tendsto_congr' ?_).2 tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (c.lt_jumpTime_count t))] with s hts hs
    congr 1
    apply le_antisymm
    · exact c.count_le_of_lt hs
    · exact c.monotone_count hts.le
  · intro t
    let n := sSup (c.count '' Set.Iio t)
    refine ⟨A n, ?_⟩
    exact continuous_of_discreteTopology.continuousAt.tendsto.comp
      (c.monotone_count.tendsto_nhdsLT t)

lemma IsCadlagPath.const {E : Type*} [TopologicalSpace E] (x : E) :
    IsCadlagPath (fun _ : ℝ => x) := by
  exact ⟨fun _ => continuousWithinAt_const,
    fun _ => ⟨x, tendsto_const_nhds⟩⟩

lemma IsCadlagPath.add {E : Type*} [TopologicalSpace E] [Add E]
    [ContinuousAdd E] {X Y : ℝ → E} (hX : IsCadlagPath X) (hY : IsCadlagPath Y) :
    IsCadlagPath (fun t => X t + Y t) := by
  constructor
  · intro t
    exact (hX.1 t).add (hY.1 t)
  · intro t
    obtain ⟨x, hx⟩ := hX.2 t
    obtain ⟨y, hy⟩ := hY.2 t
    exact ⟨x + y, hx.add hy⟩

lemma IsCadlagPath.neg {E : Type*} [TopologicalSpace E] [AddGroup E]
    [ContinuousNeg E] {X : ℝ → E} (hX : IsCadlagPath X) :
    IsCadlagPath (fun t => -X t) := by
  constructor
  · intro t
    exact (hX.1 t).neg
  · intro t
    obtain ⟨x, hx⟩ := hX.2 t
    exact ⟨-x, hx.neg⟩

lemma IsCadlagPath.sub {E : Type*} [TopologicalSpace E] [AddGroup E]
    [ContinuousAdd E] [ContinuousNeg E] {X Y : ℝ → E}
    (hX : IsCadlagPath X) (hY : IsCadlagPath Y) :
    IsCadlagPath (fun t => X t - Y t) := by
  simpa only [sub_eq_add_neg] using hX.add hY.neg

lemma isCadlagPath_of_continuous {E : Type*} [TopologicalSpace E]
    {X : ℝ → E} (hX : Continuous X) : IsCadlagPath X := by
  exact ⟨fun t => hX.continuousAt.continuousWithinAt,
    fun t => ⟨X t, hX.continuousAt.tendsto.mono_left nhdsWithin_le_nhds⟩⟩

lemma integrableOn_Ioc_subordinate {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    (A : ℕ → E) {a b : ℝ} :
    IntegrableOn (fun t => A (c.count t)) (Set.Ioc a b) := by
  let B : ℝ := ∑ k ∈ Finset.Icc (c.count a) (c.count b), ‖A k‖
  apply Integrable.of_bound
    ((measurable_of_countable A).comp c.measurable_count).aestronglyMeasurable B
  filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with t ht
  change ‖A (c.count t)‖ ≤ ∑ k ∈ Finset.Icc (c.count a) (c.count b), ‖A k‖
  apply Finset.single_le_sum (fun _ _ => norm_nonneg _)
  rw [Finset.mem_Icc]
  exact ⟨c.monotone_count ht.1.le, c.monotone_count ht.2⟩

lemma intervalIntegrable_subordinate {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    (A : ℕ → E) (a b : ℝ) :
    IntervalIntegrable (fun t => A (c.count t)) volume a b := by
  exact ⟨c.integrableOn_Ioc_subordinate A, c.integrableOn_Ioc_subordinate A⟩

/-- Start of the holding interval in state `n`; before the first jump it is
zero, afterwards it is the preceding jump time. -/
def holdingStart (n : ℕ) : ℝ :=
  match n with
  | 0 => 0
  | n + 1 => c.jumpTime n

/-- Length of the completed holding interval in state `n`. -/
def holdingTime (n : ℕ) : ℝ := c.jumpTime n - c.holdingStart n

lemma integral_subordinate_zero {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    [NormedSpace ℝ E] [CompleteSpace E] (A : ℕ → E) :
    (∫ t in (0 : ℝ)..c.jumpTime 0, A (c.count t)) = c.jumpTime 0 • A 0 := by
  have hfirst : 0 < c.jumpTime 0 := c.first_pos
  calc
    _ = ∫ _t in (0 : ℝ)..c.jumpTime 0, A 0 := by
      apply intervalIntegral.integral_congr_Ioo_of_le hfirst.le
      intro t ht
      exact congrArg A ((c.count_eq_zero_iff t).2 ht.2)
    _ = _ := by rw [intervalIntegral.integral_const, sub_zero]

/-- Exact occupied-state integral at the `n`-th jump. -/
theorem integral_subordinate_jumpTime {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E] [NormedSpace ℝ E] [CompleteSpace E] (A : ℕ → E) (n : ℕ) :
    (∫ t in (0 : ℝ)..c.jumpTime n, A (c.count t)) =
      ∑ k ∈ Finset.range (n + 1), c.holdingTime k • A k := by
  induction n with
  | zero => simpa [holdingTime, holdingStart] using c.integral_subordinate_zero A
  | succ n ih =>
      have hstep : c.jumpTime n ≤ c.jumpTime (n + 1) :=
        (c.strictMono (Nat.lt_succ_self n)).le
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (c.intervalIntegrable_subordinate A 0 (c.jumpTime n))
        (c.intervalIntegrable_subordinate A (c.jumpTime n) (c.jumpTime (n + 1))), ih]
      have hsegment :
          (∫ t in c.jumpTime n..c.jumpTime (n + 1), A (c.count t)) =
            c.holdingTime (n + 1) • A (n + 1) := by
        calc
          _ = ∫ _t in c.jumpTime n..c.jumpTime (n + 1), A (n + 1) := by
            apply intervalIntegral.integral_congr_Ioo_of_le hstep
            intro t ht
            exact congrArg A ((c.count_eq_succ_iff t n).2 ⟨ht.1.le, ht.2⟩)
          _ = _ := by rw [intervalIntegral.integral_const]; rfl
      rw [hsegment, ← Finset.sum_range_succ]

/-- Exact Lebesgue occupation formula at any real time. The last summand is
the unfinished holding interval in the current state. -/
theorem integral_subordinate {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E] [NormedSpace ℝ E] [CompleteSpace E] (A : ℕ → E) (t : ℝ) :
    (∫ s in (0 : ℝ)..t, A (c.count s)) =
      (∑ k ∈ Finset.range (c.count t), c.holdingTime k • A k) +
        (t - c.holdingStart (c.count t)) • A (c.count t) := by
  cases hcount : c.count t with
  | zero =>
      have ht : t < c.jumpTime 0 := (c.count_eq_zero_iff t).1 hcount
      have hzero : c.holdingStart 0 = 0 := rfl
      rw [hzero]
      simp only [Finset.range_zero, Finset.sum_empty, zero_add, sub_zero]
      calc
        _ = ∫ _s in (0 : ℝ)..t, A 0 := by
          apply intervalIntegral.integral_congr
          intro s hs
          have hs0 : s < c.jumpTime 0 := by
            rcases le_total 0 t with h | h
            · simp only [Set.uIcc_of_le h, Set.mem_Icc] at hs
              exact hs.2.trans_lt ht
            · simp only [Set.uIcc_of_ge h, Set.mem_Icc] at hs
              exact hs.2.trans_lt c.first_pos
          exact congrArg A ((c.count_eq_zero_iff s).2 hs0)
        _ = _ := by rw [intervalIntegral.integral_const, sub_zero]
  | succ n =>
      have hbounds := (c.count_eq_succ_iff t n).1 hcount
      have hstart : c.holdingStart (n + 1) = c.jumpTime n := rfl
      rw [← intervalIntegral.integral_add_adjacent_intervals
        (c.intervalIntegrable_subordinate A 0 (c.jumpTime n))
        (c.intervalIntegrable_subordinate A (c.jumpTime n) t),
        c.integral_subordinate_jumpTime A n, hstart]
      have hsegment :
          (∫ s in c.jumpTime n..t, A (c.count s)) = (t - c.jumpTime n) • A (n + 1) := by
        calc
          _ = ∫ _s in c.jumpTime n..t, A (n + 1) := by
            apply intervalIntegral.integral_congr_Ioo_of_le hbounds.1
            intro s hs
            change A (c.count s) = A (n + 1)
            congr 1
            apply (c.count_eq_succ_iff s n).2
            exact ⟨hs.1.le, hs.2.trans_le hbounds.2.le⟩
          _ = _ := by rw [intervalIntegral.integral_const]
      rw [hsegment, Finset.sum_range_succ]

/-- The explicit nonexplosive clock with jumps at `1, 2, 3, ...`.  This is a
nonvacuity example, not an assertion that physical holding times are one. -/
def regularClock : JumpClock where
  jumpTime n := (n : ℝ) + 1
  first_pos := by norm_num
  strictMono := by
    intro a b hab
    norm_num
    exact_mod_cast hab
  unbounded t := by
    obtain ⟨n, hn⟩ := exists_nat_gt t
    exact ⟨n, lt_trans hn (by norm_num)⟩

@[simp] lemma regularClock_holdingTime (n : ℕ) : regularClock.holdingTime n = 1 := by
  cases n <;> simp [holdingTime, holdingStart, regularClock]

lemma regularClock_count_three_halves : regularClock.count (3 / 2) = 1 := by
  rw [regularClock.count_eq_succ_iff (3 / 2) 0]
  norm_num [regularClock]

/-- A concrete two-state occupation calculation: by time `3/2`, the regular
clock has occupied state zero for one time unit and state one for half a unit. -/
lemma regularClock_integral_three_halves {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    [NormedSpace ℝ E] [CompleteSpace E] (A : ℕ → E) :
    (∫ s in (0 : ℝ)..(3 / 2), A (regularClock.count s)) = A 0 + (1 / 2 : ℝ) • A 1 := by
  rw [regularClock.integral_subordinate A, regularClock_count_three_halves]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
    regularClock_holdingTime, one_smul]
  norm_num [holdingStart, regularClock]

end JumpClock

end OrientedLines
