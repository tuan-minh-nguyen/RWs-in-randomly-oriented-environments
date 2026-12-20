module

public import OrientedLines.Path.ClockTimeChange
import Mathlib.Data.Finset.Max

/-! # Continuity of clock-subordinated discrete paths in the J₁ topology -/

@[expose] public section
open MeasureTheory Filter Set Finset
open scoped Topology NNReal ENNReal
namespace OrientedLines.JumpClock

/-- Replace the first (K) times by those of a second clock, using a
constant shift of the remaining times to retain strict increase. -/
noncomputable def replaceClockTimes (c d : JumpClock) (K k : ℕ) : ℝ :=
  if K = 0 then c.jumpTime k else
    if k < K then d.jumpTime k else d.jumpTime (K-1)+(c.jumpTime k-c.jumpTime (K-1))

noncomputable def replaceClockPrefix (c d : JumpClock) (K : ℕ) : JumpClock where
  jumpTime := replaceClockTimes c d K
  first_pos := by
    unfold replaceClockTimes
    split_ifs with hz hk
    · exact c.first_pos
    · exact d.first_pos
    · omega
  strictMono := by
    intro a b hab
    unfold replaceClockTimes
    by_cases hz : K = 0
    · simp only [hz,if_true]
      exact c.strictMono hab
    · simp only [hz,if_false]
      split_ifs with ha hb hb
      · exact d.strictMono hab
      · have hd := d.strictMono.monotone (show a ≤ K-1 by omega)
        have hc := c.strictMono (show K-1 < b by omega)
        linarith only [hd,hc]
      · omega
      · linarith only [c.strictMono hab]
  unbounded t := by
    by_cases h : K = 0
    · simpa only [replaceClockTimes,h,if_true] using c.unbounded t
    · obtain ⟨k,hk⟩ := c.unbounded (t - d.jumpTime (K-1) + c.jumpTime (K-1))
      refine ⟨max K k,?_⟩
      rw [replaceClockTimes,if_neg h,if_neg (not_lt_of_ge (le_max_left _ _))]
      linarith only [hk,c.strictMono.monotone (le_max_right K k)]

theorem replaceClockPrefix_jumpTime_lt (c d : JumpClock) {K k : ℕ} (hk : k < K) :
    (c.replaceClockPrefix d K).jumpTime k = d.jumpTime k := by
  simp only [replaceClockPrefix,replaceClockTimes,show K ≠ 0 by omega,if_false,hk,if_true]

theorem replaceClockPrefix_holdingStart_lt (c d : JumpClock) {K k : ℕ} (hk : k < K) :
    (c.replaceClockPrefix d K).holdingStart k = d.holdingStart k := by
  cases k with
  | zero => rfl
  | succ k => exact replaceClockPrefix_jumpTime_lt c d (by omega)

theorem replaceClockPrefix_bound (c d : JumpClock) (K : ℕ) {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ k < K, |d.jumpTime k - c.jumpTime k| ≤ δ) :
    ∀ k, |(c.replaceClockPrefix d K).jumpTime k - c.jumpTime k| ≤ δ := by
  intro k
  simp only [replaceClockPrefix,replaceClockTimes]
  split_ifs with hK hk
  · simpa only [sub_self,abs_zero] using hδ
  · exact h k hk
  · rw [show d.jumpTime (K-1)+(c.jumpTime k-c.jumpTime (K-1))-c.jumpTime k =
      d.jumpTime (K-1)-c.jumpTime (K-1) by ring]
    exact h _ (by omega)

/-- Bundle a path whose value at time (t) is the value of a discrete
sequence after the jumps up to (t). -/
noncomputable def subordinatePath {E : Type*} [TopologicalSpace E] (c : JumpClock) (A : ℕ → E) :
    SkorokhodSpace E :=
  SkorokhodSpace.ofCadlag (fun t => A (c.count t)) (c.isCadlagPath_subordinate A) 1

@[simp]
theorem subordinatePath_apply {E : Type*} [TopologicalSpace E] (c : JumpClock)
    (A : ℕ → E) (t : ℝ≥0) : c.subordinatePath A t = A (c.count t) := by
  simp only [subordinatePath,SkorokhodSpace.ofCadlag_apply,NNReal.coe_one,one_mul]

theorem isJ1Limit_subordinatePath {E : Type*} [PseudoEMetricSpace E] (c : JumpClock)
    (d : ℕ → JumpClock) (A : ℕ → E) (B : ℕ → ℕ → E)
    (hd : ∀ k, Tendsto (fun n => (d n).jumpTime k) atTop (𝓝 (c.jumpTime k)))
    (hB : ∀ k, ∀ᶠ n in atTop, B n k = A k) :
    (c.subordinatePath A).IsJ1Limit (fun n => (d n).subordinatePath (B n)) := by
  classical
  let tol (K : ℕ) : ℝ := 1/((K:ℝ)+1)
  have ht (K : ℕ) : 0 < tol K := by dsimp [tol]; positivity
  let Good (n K : ℕ) := ∀ k < K, |(d n).jumpTime k - c.jumpTime k| ≤ tol K ∧ B n k = A k
  have hGood (K : ℕ) : ∀ᶠ n in atTop, Good n K := by
    have hOne (k : ℕ) : ∀ᶠ n in atTop, |(d n).jumpTime k-c.jumpTime k| ≤ tol K ∧ B n k = A k := by
      filter_upwards [Metric.tendsto_nhds.1 (hd k) (tol K) (ht K),hB k] with n hn hbn
      exact ⟨by simpa only [Real.dist_eq] using hn.le, hbn⟩
    have hfin := (eventually_all_finset (I := Finset.range K)).2 (fun k _ => hOne k)
    simpa only [Finset.mem_range] using hfin
  let F n := (Finset.range (n+1)).filter (Good n)
  have hF (n : ℕ) : (F n).Nonempty :=
    ⟨0, Finset.mem_filter.2 ⟨Finset.mem_range.2 (Nat.succ_pos _), fun k hk => (Nat.not_lt_zero k hk).elim⟩⟩
  let N n := (F n).max' (hF n)
  have hN (n : ℕ) : Good n (N n) := (Finset.mem_filter.1 (Finset.max'_mem _ _)).2
  have hNt : Tendsto N atTop atTop := by
    apply tendsto_atTop.2
    intro K
    filter_upwards [hGood K, eventually_ge_atTop K] with n hKn hk
    exact (F n).le_max' K (Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega),hKn⟩)
  let e n := c.clockOrderIso (c.replaceClockPrefix (d n) (N n))
  refine ⟨e,fun H ε hε => ?_⟩
  have hδ : ∃ δ > (0:ℝ), ENNReal.ofReal δ ≤ ε := by
    by_cases htop : ε = ∞
    · exact ⟨1,zero_lt_one,by rw [htop]; exact le_top⟩
    · exact ⟨ε.toReal,ENNReal.toReal_pos hε.ne' htop,(ENNReal.ofReal_toReal htop).le⟩
  obtain ⟨δ,hδ,hδ'⟩ := hδ
  have htend : Tendsto tol atTop (𝓝 0) := by
    have h₁ : Tendsto (fun n : ℕ => (n:ℝ)+1) atTop atTop :=
      tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop
    simpa only [tol,one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp h₁
  filter_upwards [((htend.comp hNt).eventually_lt_const hδ), hNt.eventually_ge_atTop (c.count H+1)]
    with n hn hnh
  constructor
  · intro t
    rw [edist_dist]
    refine ((ENNReal.ofReal_lt_ofReal_iff hδ).2 ?_).trans_le hδ'
    apply (clockOrderIso_dist_le c _ (ht _).le ?_ t).trans_lt hn
    exact replaceClockPrefix_bound c (d n) _ (ht _).le fun k hk => (hN n k hk).1
  · intro t ht
    let k := c.count t
    have hk : k < N n := (c.monotone_count (by exact_mod_cast ht)).trans_lt (Nat.lt_of_succ_le hnh)
    let D := c.replaceClockPrefix (d n) (N n)
    have he : D.count (e n t) = k := clockOrderIso_count c D t
    have hc₀ := D.holdingStart_count_le (t := (e n t:ℝ)) (NNReal.coe_nonneg _)
    have hc₁ := D.lt_jumpTime_count (e n t)
    rw [he,replaceClockPrefix_holdingStart_lt c (d n) hk] at hc₀
    rw [he,replaceClockPrefix_jumpTime_lt c (d n) hk] at hc₁
    have he' := (d n).count_eq_of_holdingStart hc₀ hc₁
    simp only [subordinatePath_apply,he',(hN n k hk).2]
    change edist (A k) (A k) < ε
    rw [edist_self]
    exact hε

end OrientedLines.JumpClock
