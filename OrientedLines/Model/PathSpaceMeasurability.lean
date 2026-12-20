module

public import OrientedLines.Model.PathMeasurability
public import OrientedLines.Path.ClockPathContinuity

/-!
# Measurability into the actual Skorokhod Borel space

On strictly increasing, nonexploding jump-time sequences, the map
from jump times and discrete states to a path is continuous. This
gives path-valued measurability, rather than only measurability of
the evaluations.
-/

@[expose] public section
open Filter Set MeasureTheory Topology
open scoped Topology NNReal
namespace OrientedLines

/-- Jump times recalibrated to a new positive unit of time. -/
noncomputable def JumpClock.divideTime (c : JumpClock) (r : ℝ) (hr : 0 < r) : JumpClock where
  jumpTime k := c.jumpTime k / r
  first_pos := div_pos c.first_pos hr
  strictMono a b hab := div_lt_div_of_pos_right (c.strictMono hab) hr
  unbounded t := by
    obtain ⟨k,hk⟩ := c.unbounded (r*t)
    exact ⟨k,(lt_div_iff₀ hr).2 (mul_comm r t ▸ hk)⟩

theorem JumpClock.divideTime_count (c : JumpClock) (r : ℝ) (hr : 0 < r) {t : ℝ} (ht : 0 ≤ t) :
    (c.divideTime r hr).count t = c.count (r*t) := by
  let k := c.count (r*t)
  have h₁ := c.lt_jumpTime_count (r*t)
  have h₂ := c.holdingStart_count_le (show 0 ≤ r*t from mul_nonneg hr.le ht)
  apply (c.divideTime r hr).count_eq_of_holdingStart
  · have he : (c.divideTime r hr).holdingStart k = c.holdingStart k / r := by
      cases k <;> simp [JumpClock.holdingStart, JumpClock.divideTime]
    rw [he,div_le_iff₀ hr,mul_comm t r]
    exact h₂
  · exact (lt_div_iff₀ hr).2 (mul_comm r t ▸ h₁)

/-- The space of sequences that are jump clocks, given its subspace topology. -/
abbrev ClockTimeSequences := Set.range JumpClock.jumpTime

noncomputable def clockOfTimeSequence (a : ClockTimeSequences) : JumpClock := a.2.choose

theorem jumpTime_clockOfTimeSequence (a : ClockTimeSequences) (k : ℕ) :
    (clockOfTimeSequence a).jumpTime k = a.1 k :=
  congrFun a.2.choose_spec k

/-- Subordination by strictly increasing, nonexploding times is continuous
when both the jump times and the discrete state sequence converge
pointwise. -/
theorem continuous_pathOfTimeSequence {D E : Type*} [TopologicalSpace D] [DiscreteTopology D]
    [PseudoEMetricSpace E] (f : D → E) :
    Continuous (fun p : ClockTimeSequences × (ℕ → D) =>
      (clockOfTimeSequence p.1).subordinatePath (f ∘ p.2)) := by
  apply SeqContinuous.continuous
  intro s u h
  apply SkorokhodSpace.IsJ1Limit.tendsto
  apply JumpClock.isJ1Limit_subordinatePath
  · intro k
    have hc : Continuous (fun p : ClockTimeSequences × (ℕ → D) => p.1.1 k) :=
      (continuous_apply k).comp (continuous_subtype_val.comp continuous_fst)
    simpa only [jumpTime_clockOfTimeSequence, Function.comp_def] using (hc.tendsto u).comp h
  · intro k
    have hc : Continuous (fun p : ClockTimeSequences × (ℕ → D) => p.2 k) :=
      (continuous_apply k).comp continuous_snd
    have hs : ∀ᶠ n in atTop, (s n).2 k = u.2 k :=
      ((hc.tendsto u).comp h).eventually ((isOpen_discrete _).mem_nhds (Set.mem_singleton _))
    filter_upwards [hs] with n hn
    exact congrArg f hn

private noncomputable def pathClockInput (r : ℝ) (hr : 0 < r) (p : WalkSpace) :
    ClockTimeSequences × (ℕ → Lattice) :=
  (⟨((realizedJumpClock p.1).divideTime r hr).jumpTime,
    Set.mem_range_self ((realizedJumpClock p.1).divideTime r hr)⟩, fun n => walkState 0 p.2 n)

private theorem measurable_pathClockInput (r : ℝ) (hr : 0 < r) :
    Measurable (pathClockInput r hr) := by
  apply Measurable.prodMk
  · apply Measurable.subtype_mk
    apply measurable_pi_lambda
    intro k
    exact ((measurable_jumpTime k).comp measurable_fst).div_const r
  · apply measurable_pi_lambda
    intro k
    exact (measurable_walkState 0 k).comp measurable_snd

/-- Path-valued measurability at every positive physical time scale, for
any function of the discrete position. -/
theorem measurable_skorokhod_walk {E : Type*} [PseudoEMetricSpace E] (f : Lattice → E)
    (r : ℝ≥0) :
    Measurable (fun p : WalkSpace => SkorokhodSpace.ofCadlag
      (fun t => f (continuousPath 0 p t))
      ((isCadlagPath_continuousPath 0 p).map_of_discrete f) r) := by
  by_cases hr : r = 0
  · subst r
    have h : (fun p : WalkSpace => SkorokhodSpace.ofCadlag (fun t => f (continuousPath 0 p t))
        ((isCadlagPath_continuousPath 0 p).map_of_discrete f) 0) =
        fun _ => SkorokhodSpace.ofContinuous (fun _ => f 0) continuous_const := by
      funext p
      apply SkorokhodSpace.ext
      intro t
      simp only [SkorokhodSpace.ofCadlag_apply,NNReal.coe_zero,zero_mul,continuousPath_zero,
        SkorokhodSpace.ofContinuous_apply]
    rw [h]
    exact measurable_const
  · have hr' : 0 < (r:ℝ) := NNReal.coe_pos.2 (pos_iff_ne_zero.2 hr)
    have hh := (continuous_pathOfTimeSequence f).measurable.comp (measurable_pathClockInput r hr')
    convert hh using 1
    funext p
    apply SkorokhodSpace.ext
    intro t
    let u := pathClockInput (r:ℝ) hr' p
    change f (continuousPath 0 p ((r:ℝ)*(t:ℝ))) =
      (clockOfTimeSequence u.1).subordinatePath (f ∘ u.2) t
    rw [JumpClock.subordinatePath_apply]
    have he : (clockOfTimeSequence u.1).count (t:ℝ) =
        ((realizedJumpClock p.1).divideTime r hr').count (t:ℝ) := by
      have he' : clockOfTimeSequence u.1 = (realizedJumpClock p.1).divideTime r hr' := by
        cases hc : clockOfTimeSequence u.1 with
        | mk f hf hs hu =>
          have hh := (clockOfTimeSequence u.1).jumpTime
          cases hd : (realizedJumpClock p.1).divideTime r hr' with
          | mk g hg hgs hgu =>
            have heq : f = g := by
              funext k
              rw [← show (clockOfTimeSequence u.1).jumpTime k = f k by rw [hc],
                jumpTime_clockOfTimeSequence]
              change ((realizedJumpClock p.1).divideTime r hr').jumpTime k = g k
              rw [hd]
            subst g
            rfl
      rw [he']
    rw [he, JumpClock.divideTime_count _ _ _ (NNReal.coe_nonneg t)]
    rfl

theorem measurable_scaledPath (a : Axis → ℝ) (r : ℝ≥0) :
    Measurable (scaledPath a r) := measurable_skorokhod_walk (rescale a) r

end OrientedLines
