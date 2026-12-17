module

public import OrientedLines.Model.PathMoments
public import OrientedLines.Model.WalkMean

/-!
# The walk has mean zero at every time

`OrientedLines.integral_annealed_walkState` gives the centring of the walk at its jump times.
This file carries it to the continuous time scale:

`𝐄[X_i(t)] = 0` for every axis `i` and every time `t ≥ 0` (`OrientedLines.integral_annealed_continuousPath`).

Write `m(ω, n)` for the quenched mean of the position after `n` jumps
(`OrientedLines.quenchedMean`). Under the quenched law the holding times are independent of
the sequence of moves, so Fubini turns the quenched mean of the position at time `t` into the
average of `m(ω, N(t))` over the clock (`OrientedLines.quenched_continuousPath_mean`). The
number of jumps by time `t` has a finite first moment
(`OrientedLines.integrable_count_gapLaw`, from the geometric tail of
`OrientedLines.lintegral_count_sq_lt_top`) and `|m(ω, n)| ≤ n`, so Fubini applies once more on
`ℙ ⊗ gapLaw` and exchanges the environment with the clock. For every fixed number of jumps the
environment average of `m(ω, n)` vanishes (`OrientedLines.integral_quenchedMean`), which gives
the result.

This completes the centring recorded as an obligation by the audit of Theorem 1.1: the fourth
conclusion of the statement is written with the centred covariance, while Section 5 of the
manuscript computes second moments.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Preorder
open scoped ENNReal NNReal

namespace OrientedLines

noncomputable section

variable {dfix : ℕ}

theorem memLp_two_count_gapLaw {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun g : ClockSpace => ((realizedJumpClock g).count t : ℝ)) 2 gapLaw :=
  memLp_two_of_lintegral_sq (fun g => (realizedJumpClock g).count t) (measurable_count t)
    (lintegral_count_sq_lt_top ht)

theorem integrable_count_gapLaw {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun g : ClockSpace => ((realizedJumpClock g).count t : ℝ)) gapLaw := by
  have h2 := memLp_two_count_gapLaw ht
  exact memLp_one_iff_integrable.1 (h2.mono_exponent (by norm_num))

/-- the quenched mean of the position after `n` jumps -/
noncomputable def quenchedMean (ω : Environment dfix) (n : ℕ) (i : Axis) : ℝ :=
  ∫ C, ((walkState 0 C n i : ℤ) : ℝ) ∂(skeletonLaw ω 0)

theorem abs_quenchedMean_le (ω : Environment dfix) (n : ℕ) (i : Axis) :
    |quenchedMean ω n i| ≤ (n : ℝ) := by
  unfold quenchedMean
  have := norm_integral_le_of_norm_le_const (μ := skeletonLaw ω 0)
    (f := fun C => ((walkState 0 C n i : ℤ) : ℝ)) (C := (n : ℝ))
    (Filter.Eventually.of_forall fun C => by
      rw [Real.norm_eq_abs, ← Int.cast_abs]
      exact_mod_cast abs_walkState_le C n i)
  simpa [Real.norm_eq_abs] using this

theorem stronglyMeasurable_quenchedMean (n : ℕ) (i : Axis) :
    StronglyMeasurable (fun ω : Environment dfix => quenchedMean ω n i) := by
  have hf : StronglyMeasurable (fun C : ℕ → Choice => ((walkState 0 C n i : ℤ) : ℝ)) :=
    ((Measurable.of_discrete (f := fun x : Lattice => ((x i : ℤ) : ℝ))).comp
      (measurable_walkState 0 n)).stronglyMeasurable
  exact hf.integral_kernel (κ := skeletonKernel dfix 0)

theorem integral_quenchedMean (i : Axis) (n : ℕ) :
    ∫ ω, quenchedMean ω n i ∂(environmentLaw dfix) = 0 := by
  have hint := integrable_walkState (dfix := dfix) n i
  unfold annealedSkeletonLaw at hint
  have h := integral_annealed_walkState (dfix := dfix) i n
  unfold annealedSkeletonLaw at h
  rw [Measure.integral_compProd hint] at h
  simpa [quenchedMean] using h

theorem integrable_count_quenched (ω : Environment dfix) {t : ℝ} (ht : 0 ≤ t) :
    Integrable (fun z : WalkSpace => ((realizedJumpClock z.1).count t : ℝ))
      (quenchedLaw ω 0) := by
  have hmeas : AEStronglyMeasurable
      (fun g : ClockSpace => ((realizedJumpClock g).count t : ℝ))
      ((quenchedLaw ω 0).map Prod.fst) :=
    ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
      (measurable_count t)).aestronglyMeasurable
  refine (integrable_map_measure hmeas measurable_fst.aemeasurable).1 ?_
  rw [map_fst_quenchedLaw]
  exact integrable_count_gapLaw ht

theorem integrable_continuousPath_quenched (ω : Environment dfix) {t : ℝ} (ht : 0 ≤ t)
    (i : Axis) :
    Integrable (fun z : WalkSpace => ((continuousPath 0 z t i : ℤ) : ℝ)) (quenchedLaw ω 0) := by
  refine Integrable.mono' (integrable_count_quenched ω ht)
    (((Measurable.of_discrete (f := fun x : Lattice => ((x i : ℤ) : ℝ))).comp
      (measurable_continuousPath 0 t)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun z => ?_)
  rw [Real.norm_eq_abs, ← Int.cast_abs]
  exact_mod_cast abs_walkState_le z.2 _ i

/-- the quenched mean of the position at time `t`, as an average over the clock -/
theorem quenched_continuousPath_mean (ω : Environment dfix) {t : ℝ} (ht : 0 ≤ t) (i : Axis) :
    ∫ z, ((continuousPath 0 z t i : ℤ) : ℝ) ∂(quenchedLaw ω 0)
      = ∫ g, quenchedMean ω ((realizedJumpClock g).count t) i ∂gapLaw := by
  have hint : Integrable (fun z : WalkSpace => ((continuousPath 0 z t i : ℤ) : ℝ))
      (gapLaw.prod (skeletonLaw ω 0)) := integrable_continuousPath_quenched ω ht i
  show ∫ z, ((continuousPath 0 z t i : ℤ) : ℝ) ∂(gapLaw.prod (skeletonLaw ω 0)) = _
  rw [integral_prod _ hint]
  rfl

theorem measurable_quenchedMean_count (t : ℝ) (i : Axis) :
    Measurable (fun p : Environment dfix × ClockSpace =>
      quenchedMean p.1 ((realizedJumpClock p.2).count t) i) := by
  have hH : Measurable (fun p : Environment dfix × ℕ => quenchedMean p.1 p.2 i) :=
    measurable_from_prod_countable_left
      (fun n : ℕ => (stronglyMeasurable_quenchedMean (dfix := dfix) n i).measurable)
  have hpair : Measurable (fun p : Environment dfix × ClockSpace =>
      (p.1, (realizedJumpClock p.2).count t)) :=
    measurable_fst.prodMk ((measurable_count t).comp measurable_snd)
  have heq : (fun p : Environment dfix × ClockSpace =>
      quenchedMean p.1 ((realizedJumpClock p.2).count t) i)
      = (fun p : Environment dfix × ℕ => quenchedMean p.1 p.2 i) ∘
        (fun p : Environment dfix × ClockSpace =>
          (p.1, (realizedJumpClock p.2).count t)) := rfl
  rw [heq]
  exact hH.comp hpair

theorem integrable_quenchedMean_count {t : ℝ} (ht : 0 ≤ t) (i : Axis) :
    Integrable (fun p : Environment dfix × ClockSpace =>
      quenchedMean p.1 ((realizedJumpClock p.2).count t) i)
      ((environmentLaw dfix).prod gapLaw) := by
  have hdom : Integrable (fun p : Environment dfix × ClockSpace =>
      ((realizedJumpClock p.2).count t : ℝ)) ((environmentLaw dfix).prod gapLaw) := by
    have hmeas : AEStronglyMeasurable
        (fun g : ClockSpace => ((realizedJumpClock g).count t : ℝ))
        (((environmentLaw dfix).prod gapLaw).map Prod.snd) :=
      ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp
        (measurable_count t)).aestronglyMeasurable
    refine (integrable_map_measure hmeas measurable_snd.aemeasurable).1 ?_
    rw [Measure.map_snd_prod]
    simpa using integrable_count_gapLaw ht
  refine Integrable.mono' hdom (measurable_quenchedMean_count t i).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p => ?_)
  rw [Real.norm_eq_abs]
  exact abs_quenchedMean_le p.1 _ i

/-- **The walk has mean zero at every time under the annealed law.** -/
theorem integral_annealed_continuousPath {t : ℝ} (ht : 0 ≤ t) (i : Axis) :
    ∫ q, ((continuousPath 0 q.2 t i : ℤ) : ℝ) ∂(annealedLaw dfix 0) = 0 := by
  have hint : Integrable (fun q : Environment dfix × WalkSpace =>
      ((continuousPath 0 q.2 t i : ℤ) : ℝ)) (annealedLaw dfix 0) :=
    (memLp_two_continuousPath 0 ht i).integrable (by norm_num)
  unfold annealedLaw at hint ⊢
  rw [Measure.integral_compProd hint]
  have hq : ∀ ω : Environment dfix,
      ∫ z, ((continuousPath 0 z t i : ℤ) : ℝ) ∂(quenchedKernel dfix 0 ω)
        = ∫ g, quenchedMean ω ((realizedJumpClock g).count t) i ∂gapLaw := by
    intro ω
    rw [quenchedKernel_apply]
    exact quenched_continuousPath_mean ω ht i
  rw [integral_congr_ae (Filter.Eventually.of_forall hq),
    integral_integral_swap (integrable_quenchedMean_count (dfix := dfix) ht i)]
  simp [integral_quenchedMean i]

end

end OrientedLines
