module

public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.Kernel.Composition.Prod
public import OrientedLines.Model.JumpChainKernel
public import OrientedLines.Path.JumpClock

/-!
# The continuous-time walk in a line environment

The total jump rate of the generator `(rates)` is three at every vertex. The walk is
therefore its jump chain run along independent exponential holding times of rate three.
The sample space of the walk is the product of the sequence of holding times and the
sequence of moves. For a fixed environment `ω`, the quenched law `P_ω` is the product of
the law of the holding times and the law of the jump chain in `ω`. The annealed law is
`ℙ(dω) P_ω`.

The partial sums of the holding times form a `JumpClock` when the holding times are
positive and their sum diverges. This holds almost surely. On the complementary null set
the path is defined with the clock which rings at the times `1, 2, 3, …`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace OrientedLines

noncomputable section

/-- The sample space of the holding times between successive jumps. -/
abbrev ClockSpace := ℕ → ℝ

/-- The sample space of the walk: the holding times and the sequence of moves. -/
abbrev WalkSpace := ClockSpace × (ℕ → Choice)

local instance : IsProbabilityMeasure (expMeasure (3 : ℝ)) :=
  isProbabilityMeasure_expMeasure (by norm_num)

/-- The law of the holding times: independent exponential variables of rate three. -/
def gapLaw : Measure ClockSpace :=
  Measure.infinitePi (fun _ : ℕ => expMeasure (3 : ℝ))

instance : IsProbabilityMeasure gapLaw := by
  unfold gapLaw
  infer_instance

/-- The time of the jump number `n`, where `n = 0` is the first jump. -/
def arrivalTime (g : ClockSpace) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n + 1), g i

@[simp] theorem arrivalTime_zero (g : ClockSpace) : arrivalTime g 0 = g 0 := by
  simp [arrivalTime]

@[simp] theorem arrivalTime_succ (g : ClockSpace) (n : ℕ) :
    arrivalTime g (n + 1) = arrivalTime g n + g (n + 1) := by
  simp [arrivalTime, Finset.sum_range_succ]

/-- The holding times are positive and the jump times are unbounded. -/
structure GoodGaps (g : ClockSpace) : Prop where
  positive : ∀ n, 0 < g n
  unbounded : ∀ t : ℝ, ∃ n, t < arrivalTime g n

/-- The clock whose jump times are the partial sums of the holding times. -/
def goodJumpClock (g : ClockSpace) (hg : GoodGaps g) : JumpClock where
  jumpTime n := arrivalTime g n
  first_pos := by simpa using hg.positive 0
  strictMono := by
    apply strictMono_nat_of_lt_succ
    intro n
    rw [arrivalTime_succ]
    exact lt_add_of_pos_right _ (hg.positive (n + 1))
  unbounded := hg.unbounded

@[simp] theorem goodJumpClock_jumpTime (g : ClockSpace) (hg : GoodGaps g) (n : ℕ) :
    (goodJumpClock g hg).jumpTime n = arrivalTime g n := rfl

open Classical in
/-- The clock of the walk. Outside the almost sure event `GoodGaps` it is the clock which
rings at the times `1, 2, 3, …`. -/
def realizedJumpClock (g : ClockSpace) : JumpClock :=
  if hg : GoodGaps g then goodJumpClock g hg else JumpClock.regularClock

@[simp] theorem realizedJumpClock_of_good (g : ClockSpace) (hg : GoodGaps g) :
    realizedJumpClock g = goodJumpClock g hg := by
  simp [realizedJumpClock, hg]

/-- The position `X(t)` of the walk at time `t`: the position of the jump chain after the
number of jumps which have occurred by time `t`. -/
def continuousPath (start : Lattice) (z : WalkSpace) (t : ℝ) : Lattice :=
  walkState start z.2 ((realizedJumpClock z.1).count t)

/-- Every point of the sample space has a càdlàg path. -/
theorem isCadlagPath_continuousPath (start : Lattice) (z : WalkSpace) :
    JumpClock.IsCadlagPath (continuousPath start z) :=
  (realizedJumpClock z.1).isCadlagPath_subordinate (walkState start z.2)

/-- At time zero the walk is at its starting point. -/
theorem continuousPath_zero (start : Lattice) (z : WalkSpace) :
    continuousPath start z 0 = start := by
  rw [continuousPath,
    ((realizedJumpClock z.1).count_eq_zero_iff 0).2 (realizedJumpClock z.1).first_pos]
  exact walkState_zero start z.2

/-- At the jump number `n` the path has made `n + 1` moves. -/
theorem continuousPath_at_arrival (start : Lattice) (g : ClockSpace) (hg : GoodGaps g)
    (C : ℕ → Choice) (n : ℕ) :
    continuousPath start (g, C) (arrivalTime g n) = walkState start C (n + 1) := by
  rw [continuousPath, realizedJumpClock_of_good g hg]
  exact congrArg (walkState start C) (JumpClock.count_jumpTime (goodJumpClock g hg) n)

variable {dfix : ℕ}

/-- The quenched law `P_ω` of the walk started at `start` in the environment `ω`. -/
def quenchedLaw (ω : Environment dfix) (start : Lattice) : Measure WalkSpace :=
  gapLaw.prod (skeletonLaw ω start)

instance (ω : Environment dfix) (start : Lattice) :
    IsProbabilityMeasure (quenchedLaw ω start) := by
  unfold quenchedLaw
  infer_instance

/-- The quenched law as a Markov kernel from the environment. -/
def quenchedKernel (dfix : ℕ) (start : Lattice) : Kernel (Environment dfix) WalkSpace :=
  (Kernel.const (Environment dfix) gapLaw) ×ₖ (skeletonKernel dfix start)

instance (start : Lattice) : IsMarkovKernel (quenchedKernel dfix start) := by
  unfold quenchedKernel
  infer_instance

@[simp] theorem quenchedKernel_apply (ω : Environment dfix) (start : Lattice) :
    quenchedKernel dfix start ω = quenchedLaw ω start := by
  rw [quenchedKernel, Kernel.prod_apply, Kernel.const_apply, skeletonKernel_apply, quenchedLaw]

/-- The annealed law `𝐏(dω, dX) = ℙ(dω) P_ω(dX)` of the environment and the walk. -/
def annealedLaw (dfix : ℕ) (start : Lattice) : Measure (Environment dfix × WalkSpace) :=
  environmentLaw dfix ⊗ₘ quenchedKernel dfix start

instance (start : Lattice) : IsProbabilityMeasure (annealedLaw dfix start) := by
  unfold annealedLaw
  infer_instance

/-- The environment has law `ℙ` under the annealed law. -/
@[simp] theorem fst_annealedLaw (start : Lattice) :
    (annealedLaw dfix start).fst = environmentLaw dfix :=
  Measure.fst_compProd (environmentLaw dfix) (quenchedKernel dfix start)

/-- Integration against the annealed law: first the walk under `P_ω`, then the
environment under `ℙ`. -/
theorem lintegral_annealedLaw (start : Lattice) (F : Environment dfix × WalkSpace → ℝ≥0∞)
    (hF : Measurable F) :
    ∫⁻ q, F q ∂annealedLaw dfix start =
      ∫⁻ ω, ∫⁻ z, F (ω, z) ∂quenchedLaw ω start ∂environmentLaw dfix := by
  rw [annealedLaw, Measure.lintegral_compProd hF]
  simp only [quenchedKernel_apply]

end

end OrientedLines
