module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Independence.Basic
public import OrientedLines.Model.ClockGood

/-!
# The clock of the walk under the quenched and annealed laws

The holding times are independent with distribution function `1 - exp(-3x)` and are
independent of the jump chain. Between consecutive jumps the path is constant, with the
jump included at its time. The alternative clock is used on a null set also under the
annealed law. These lemmas were written and checked by the independent audit of the
statement of Theorem 1.1 (17 December 2026).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory OrientedLines
open scoped ENNReal NNReal

namespace OrientedLines

/-- the holding times are independent -/
theorem iIndep_gaps : iIndepFun (fun (n : ℕ) (g : ClockSpace) => g n) gapLaw := by
  have : IsProbabilityMeasure (expMeasure (3 : ℝ)) := isProbabilityMeasure_expMeasure (by norm_num)
  unfold gapLaw
  exact iIndepFun_infinitePi (P := fun _ : ℕ => expMeasure (3 : ℝ))
    (X := fun _ (x : ℝ) => x) (fun _ => measurable_id)

/-- each holding time has distribution function `1 - exp(-3x)`: RATE three, mean `1/3` -/
theorem gap_cdf (n : ℕ) (x : ℝ) (hx : 0 ≤ x) :
    gapLaw {g | g n ≤ x} = ENNReal.ofReal (1 - Real.exp (-(3 * x))) := by
  have : IsProbabilityMeasure (expMeasure (3 : ℝ)) := isProbabilityMeasure_expMeasure (by norm_num)
  have h := map_eval_gapLaw n
  have h2 : gapLaw {g | g n ≤ x} = (gapLaw.map (fun g : ClockSpace => g n)) (Set.Iic x) := by
    rw [Measure.map_apply (measurable_pi_apply n) measurableSet_Iic]; rfl
  rw [h2, h, ← ofReal_cdf, cdf_expMeasure_eq (by norm_num)]
  simp [hx]

/-- marginals of the quenched law: the clock and the jump chain -/
theorem quenched_fst {dfix : ℕ} (ω : Environment dfix) (start : Lattice) :
    (quenchedLaw ω start).map Prod.fst = gapLaw := by
  unfold quenchedLaw; exact Measure.map_fst_prod.trans (by simp)
theorem quenched_snd {dfix : ℕ} (ω : Environment dfix) (start : Lattice) :
    (quenchedLaw ω start).map Prod.snd = skeletonLaw ω start := by
  unfold quenchedLaw; exact Measure.map_snd_prod.trans (by simp)

/-- the clock is independent of the jump chain under the quenched law -/
theorem quenched_indep {dfix : ℕ} (ω : Environment dfix) (start : Lattice) :
    IndepFun (Prod.fst : WalkSpace → ClockSpace) (Prod.snd : WalkSpace → (ℕ → Choice))
      (quenchedLaw ω start) := by
  rw [indepFun_iff_map_prod_eq_prod_map_map measurable_fst.aemeasurable
    measurable_snd.aemeasurable, quenched_fst, quenched_snd]
  simp [quenchedLaw]

/-- before the first jump the walk sits at its starting point; the first holding time is `g 0` -/
theorem path_before_first (start : Lattice) (g : ClockSpace) (hg : GoodGaps g)
    (C : ℕ → Choice) (t : ℝ) (ht : t < g 0) : continuousPath start (g, C) t = start := by
  rw [continuousPath, realizedJumpClock_of_good g hg,
    ((goodJumpClock g hg).count_eq_zero_iff t).2 (by simpa using ht)]
  exact walkState_zero start C

/-- between the jump number `n` (included) and the jump number `n+1` (excluded) the walk has
made exactly `n+1` moves: right-continuous paths -/
theorem path_between (start : Lattice) (g : ClockSpace) (hg : GoodGaps g)
    (C : ℕ → Choice) (n : ℕ) (t : ℝ) (h1 : arrivalTime g n ≤ t) (h2 : t < arrivalTime g (n + 1)) :
    continuousPath start (g, C) t = walkState start C (n + 1) := by
  rw [continuousPath, realizedJumpClock_of_good g hg,
    ((goodJumpClock g hg).count_eq_succ_iff t n).2 ⟨h1, h2⟩]

/-- the event on which the alternative clock is used is null under the annealed law too -/
theorem ae_good_annealed (dfix : ℕ) (start : Lattice) :
    ∀ᵐ q ∂annealedLaw dfix start, GoodGaps q.2.1 := by
  unfold annealedLaw
  rw [Measure.ae_compProd_iff]
  · filter_upwards with ω
    rw [quenchedKernel_apply]
    exact ae_goodGaps_quenchedLaw ω start
  · -- measurability of the event
    have hpos : MeasurableSet {g : ClockSpace | ∀ n, 0 < g n} := by
      have : {g : ClockSpace | ∀ n, 0 < g n} = ⋂ n, (fun g : ClockSpace => g n) ⁻¹' Set.Ioi 0 := by
        ext g; simp
      rw [this]
      exact MeasurableSet.iInter fun n => measurableSet_Ioi.preimage (measurable_pi_apply n)
    have harr : ∀ n, Measurable (fun g : ClockSpace => arrivalTime g n) := by
      intro n
      unfold arrivalTime
      exact Finset.measurable_sum _ fun i _ => measurable_pi_apply i
    have hunb : MeasurableSet {g : ClockSpace | ∀ k : ℕ, ∃ n, (k : ℝ) < arrivalTime g n} := by
      have : {g : ClockSpace | ∀ k : ℕ, ∃ n, (k : ℝ) < arrivalTime g n} =
          ⋂ k : ℕ, ⋃ n : ℕ, (fun g : ClockSpace => arrivalTime g n) ⁻¹' Set.Ioi (k : ℝ) := by
        ext g; simp
      rw [this]
      exact MeasurableSet.iInter fun k => MeasurableSet.iUnion fun n =>
        measurableSet_Ioi.preimage (harr n)
    have hgood : MeasurableSet {g : ClockSpace | GoodGaps g} := by
      have : {g : ClockSpace | GoodGaps g} =
          {g : ClockSpace | ∀ n, 0 < g n} ∩ {g | ∀ k : ℕ, ∃ n, (k : ℝ) < arrivalTime g n} := by
        ext g
        constructor
        · intro h; exact ⟨h.positive, fun k => h.unbounded k⟩
        · rintro ⟨h1, h2⟩
          refine ⟨h1, fun t => ?_⟩
          obtain ⟨k, hk⟩ := exists_nat_gt t
          obtain ⟨n, hn⟩ := h2 k
          exact ⟨n, hk.trans hn⟩
      rw [this]; exact hpos.inter hunb
    exact hgood.preimage (measurable_fst.comp measurable_snd)

end OrientedLines
