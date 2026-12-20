module

public import OrientedLines.Model.PathMeasurability
import Mathlib.MeasureTheory.Measure.MeasureSpace
import OrientedLines.Model.SkeletonRewards

/-! # Measurability of uniform tests on a compact interval of a jump clock -/

@[expose] public section
open MeasureTheory Filter Set
open scoped Topology ENNReal
namespace OrientedLines

/-- A strict exceedance anywhere on a compact time interval is detected
at a rational time or at the right endpoint. The test is continuous in
time between jumps. -/
theorem measurableSet_clock_uniform_test (w : ℝ) (hw : 0 < w) (M ε : ℝ)
    (f : WalkSpace → ℕ → ℝ → ℝ) (hm : ∀ k t, Measurable (fun p => f p k t))
    (hc : ∀ p k, Continuous (f p k)) :
    MeasurableSet {p : WalkSpace | ∃ t ∈ Icc 0 M,
      ε < f p ((realizedJumpClock p.1).count (w*t)) t} := by
  let E (t : ℝ) := {p : WalkSpace | t ∈ Icc 0 M ∧ ε < f p ((realizedJumpClock p.1).count (w*t)) t}
  have hE (t : ℝ) : MeasurableSet (E t) := by
    have hcount : Measurable (fun p : WalkSpace => (realizedJumpClock p.1).count (w*t)) :=
      (measurable_count (w*t)).comp measurable_fst
    have hF : Measurable (fun p : WalkSpace => f p ((realizedJumpClock p.1).count (w*t)) t) :=
      (measurable_from_prod_countable_left (f := fun pk : WalkSpace × ℕ => f pk.1 pk.2 t) (fun k : ℕ => hm k t)).comp (measurable_id.prodMk hcount)
    by_cases ht : t ∈ Icc 0 M
    · simpa only [E, ht, true_and] using measurableSet_lt measurable_const hF
    · simp only [E, ht, false_and, Set.ofPred_false, MeasurableSet.empty]
  have heq : {p : WalkSpace | ∃ t ∈ Icc 0 M,
      ε < f p ((realizedJumpClock p.1).count (w*t)) t} = E M ∪ ⋃ q : ℚ, E q := by
    ext p
    constructor
    · rintro ⟨t,ht,hf⟩
      by_cases htM : t = M
      · subst t
        exact Or.inl ⟨ht,hf⟩
      · let j := realizedJumpClock p.1
        let k := j.count (w*t)
        have hlt : t < M := ht.2.lt_of_ne htM
        have hJ : t < j.jumpTime k / w := (lt_div_iff₀ hw).2 (by
          rw [mul_comm]; exact j.lt_jumpTime_count (w*t))
        have hO : {s | ε < f p k s} ∈ 𝓝 t :=
          (hc p k).continuousAt (Ioi_mem_nhds hf)
        obtain ⟨r,hr,hrmem⟩ := Metric.mem_nhds_iff.1 hO
        obtain ⟨q,hq₁,hq₂⟩ := exists_rat_btwn (lt_min hlt (lt_min hJ (show t < t+r by linarith)))
        have htime : w*(q:ℝ) < j.jumpTime k :=
          (mul_comm (w:ℝ) (q:ℝ)) ▸ (lt_div_iff₀ hw).1 ((lt_min_iff.1 (hq₂.trans_le (min_le_right _ _))).1)
        have hk : j.count (w*(q:ℝ)) = k :=
          le_antisymm (j.count_le_of_lt htime) (j.monotone_count (mul_le_mul_of_nonneg_left hq₁.le hw.le))
        refine Or.inr (Set.mem_iUnion.2 ⟨q, ⟨ht.1.trans hq₁.le, (hq₂.trans_le (min_le_left _ _)).le⟩, ?_⟩)
        change ε < f p (j.count (w*(q:ℝ))) q
        rw [hk]
        apply hrmem
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        have hq₃ := hq₂.trans_le ((min_le_right _ _).trans (min_le_right _ _))
        constructor <;> linarith only [hq₁,hq₃,hr]
    · rintro (h|h)
      · exact ⟨M,h.1,h.2⟩
      · obtain ⟨q,hq⟩ := Set.mem_iUnion.1 h
        exact ⟨q,hq.1,hq.2⟩
  rw [heq]
  exact (hE M).union (MeasurableSet.iUnion fun q : ℚ => hE q)

/-- Measurable events that eventually fail almost surely have probabilities
tending to zero. -/
theorem tendsto_measure_of_ae_eventually_notMem {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsFiniteMeasure μ] (E : ℕ → Set Ω) (hE : ∀ n, MeasurableSet (E n))
    (h : ∀ᵐ p ∂μ, ∀ᶠ n : ℕ in atTop, p ∉ E n) :
    Tendsto (fun n => μ (E n)) atTop (𝓝 0) := by
  let U N := ⋃ n ≥ N, E n
  have hU (N : ℕ) : MeasurableSet (U N) :=
    MeasurableSet.iUnion fun n => MeasurableSet.iUnion fun _ => hE n
  have hanti : Antitone U := by
    intro a b hab p hp
    obtain ⟨n,hn⟩ := Set.mem_iUnion.1 hp
    obtain ⟨hn',hp'⟩ := Set.mem_iUnion.1 hn
    exact Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨hab.trans hn',hp'⟩⟩
  have hnull : μ (⋂ N, U N) = 0 := by
    have hnull' : ∀ᵐ p ∂μ, p ∉ ⋂ N, U N := by
      filter_upwards [h] with p hp
      obtain ⟨N,hN⟩ := eventually_atTop.1 hp
      intro hmem
      obtain ⟨n,hn⟩ := Set.mem_iUnion.1 (Set.mem_iInter.1 hmem N)
      obtain ⟨hn',hp'⟩ := Set.mem_iUnion.1 hn
      exact hN n hn' hp'
    simpa only [not_not, Set.ofPred_mem_eq] using ae_iff.1 hnull'
  have hl := tendsto_measure_iInter_atTop (μ := μ) (fun n => (hU n).nullMeasurableSet) hanti
    ⟨0,measure_ne_top _ _⟩
  rw [hnull] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ => zero_le) (fun n => measure_mono (fun _ hp =>
      Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨le_rfl,hp⟩⟩))

end OrientedLines
