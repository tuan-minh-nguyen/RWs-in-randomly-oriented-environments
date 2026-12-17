module

public import Mathlib.Probability.Kernel.IonescuTulcea.Traj
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import OrientedLines.Model.Environment

/-!
# The jump chain of the walk in a fixed line environment

The generator `(rates)` of the manuscript moves the walker from `x` to `x + e_i` at rate
`(1 + ω(x,i))/2` and to `x - e_i` at rate `(1 - ω(x,i))/2`. The total jump rate is three at
every vertex. The jump chain therefore selects the move `(i, ±)` with probability
`(1 ± ω(x,i))/6`. We construct the law of the whole sequence of moves by the
Ionescu-Tulcea theorem.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace OrientedLines

noncomputable section

/-- A directed nearest-neighbour move: an axis `i` and a direction, `true` for `+e_i` and
`false` for `-e_i`. -/
abbrev Choice := Axis × Bool

/-- The displacement `±e_i` of a move. -/
def spatialJump (c : Choice) : Lattice := sgn c.2 • unitVec c.1

/-- The rate `(1 ± ω(x,i))/2` at which the walker at `x` makes the move `(i, ±)`. -/
def jumpRate {dfix : ℕ} (ω : Environment dfix) (x : Lattice) (c : Choice) : ℝ :=
  (1 + (sgn c.2 : ℝ) * (drift ω x c.1 : ℝ)) / 2

lemma sgn_eq_one_or (b : Bool) : sgn b = 1 ∨ sgn b = -1 := by
  cases b <;> simp [sgn]

lemma drift_eq {dfix : ℕ} (ω : Environment dfix) (x : Lattice) (i : Axis) :
    drift ω x i = 1 ∨ drift ω x i = -1 ∨ drift ω x i = 0 := by
  unfold drift
  split_ifs with h
  · rcases sgn_eq_one_or (ω ⟨i, h⟩ (transverse i x)) with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr rfl)

lemma jumpRate_nonneg {dfix : ℕ} (ω : Environment dfix) (x : Lattice) (c : Choice) :
    0 ≤ jumpRate ω x c := by
  unfold jumpRate
  rcases sgn_eq_one_or c.2 with hs | hs <;>
    rcases drift_eq ω x c.1 with hd | hd | hd <;> simp [hs, hd]

lemma jumpRate_le_one {dfix : ℕ} (ω : Environment dfix) (x : Lattice) (c : Choice) :
    jumpRate ω x c ≤ 1 := by
  unfold jumpRate
  rcases sgn_eq_one_or c.2 with hs | hs <;>
    rcases drift_eq ω x c.1 with hd | hd | hd <;> simp [hs, hd] <;> norm_num

/-- The total jump rate is three at every vertex. -/
theorem jumpRate_sum {dfix : ℕ} (ω : Environment dfix) (x : Lattice) :
    ∑ c : Choice, jumpRate ω x c = 3 := by
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, jumpRate, sgn, Fin.sum_univ_three]
  simp
  ring

lemma jumpRate_third_sum {dfix : ℕ} (ω : Environment dfix) (x : Lattice) :
    ∑ c : Choice, jumpRate ω x c / 3 = 1 := by
  rw [← Finset.sum_div, jumpRate_sum]
  norm_num

/-- The probability `(1 ± ω(x,i))/6` that the next move from `x` is `(i, ±)`. -/
def choiceWeight {dfix : ℕ} (ω : Environment dfix) (x : Lattice) (c : Choice) : ℝ≥0∞ :=
  ENNReal.ofReal (jumpRate ω x c / 3)

lemma choiceWeight_sum {dfix : ℕ} (ω : Environment dfix) (x : Lattice) :
    ∑ c : Choice, choiceWeight ω x c = 1 := by
  change ∑ c : Choice, ENNReal.ofReal (jumpRate ω x c / 3) = 1
  rw [← ENNReal.ofReal_sum_of_nonneg
    (fun c _ => div_nonneg (jumpRate_nonneg ω x c) (by norm_num)),
    jumpRate_third_sum]
  exact ENNReal.ofReal_one

/-- The law of the next move of the jump chain at the vertex `x`. -/
def choicePMF {dfix : ℕ} (ω : Environment dfix) (x : Lattice) : PMF Choice :=
  PMF.ofFintype (choiceWeight ω x) (choiceWeight_sum ω x)

@[simp] lemma choicePMF_apply {dfix : ℕ} (ω : Environment dfix) (x : Lattice) (c : Choice) :
    choicePMF ω x c = ENNReal.ofReal (jumpRate ω x c / 3) := rfl

/-- The position after the first `k` moves of the sequence `C`. -/
def walkState (start : Lattice) (C : ℕ → Choice) (k : ℕ) : Lattice :=
  start + ∑ j ∈ range k, spatialJump (C j)

@[simp] lemma walkState_zero (start : Lattice) (C : ℕ → Choice) :
    walkState start C 0 = start := by
  simp [walkState]

@[simp] lemma walkState_succ (start : Lattice) (C : ℕ → Choice) (k : ℕ) :
    walkState start C (k + 1) = walkState start C k + spatialJump (C k) := by
  simp [walkState, sum_range_succ, add_assoc]

/-- The position after the moves `h 0, …, h k`. -/
def prefixState (start : Lattice) {k : ℕ} (h : (i : Iic k) → Choice) : Lattice :=
  start + ∑ j : Iic k, spatialJump (h j)

/-- The law of the move number `k + 1` given the moves `0, …, k`. -/
def nextChoiceKernel {dfix : ℕ} (ω : Environment dfix) (start : Lattice) (k : ℕ) :
    Kernel ((i : Iic k) → Choice) Choice :=
  Kernel.ofFunOfCountable (fun h => (choicePMF ω (prefixState start h)).toMeasure)

instance nextChoiceKernel_isMarkov {dfix : ℕ} (ω : Environment dfix) (start : Lattice) (k : ℕ) :
    IsMarkovKernel (nextChoiceKernel ω start k) where
  isProbabilityMeasure h := by
    change IsProbabilityMeasure (choicePMF ω (prefixState start h)).toMeasure
    infer_instance

/-- The quenched law of the sequence of moves of the walk started at `start`. -/
def skeletonLaw {dfix : ℕ} (ω : Environment dfix) (start : Lattice) : Measure (ℕ → Choice) :=
  Kernel.trajMeasure (choicePMF ω start).toMeasure (nextChoiceKernel ω start)

instance skeletonLaw_isProbability {dfix : ℕ} (ω : Environment dfix) (start : Lattice) :
    IsProbabilityMeasure (skeletonLaw ω start) := by
  unfold skeletonLaw
  infer_instance

/-- Conditional on a prefix, the law of the next move is the jump rates divided by three
at the position determined by that prefix. -/
theorem nextChoiceKernel_apply {dfix : ℕ} (ω : Environment dfix) (start : Lattice) (k : ℕ)
    (h : (i : Iic k) → Choice) (A : Set Choice) :
    nextChoiceKernel ω start k h A =
      (choicePMF ω (prefixState start h)).toMeasure A := rfl

/-- Every finite marginal is the iterated kernel supplied by the Ionescu-Tulcea theorem. -/
theorem skeletonLaw_map_frestrictLe {dfix : ℕ} (ω : Environment dfix) (start : Lattice) (k : ℕ) :
    (skeletonLaw ω start).map (Preorder.frestrictLe k) =
      (Kernel.partialTraj (X := fun _ : ℕ => Choice) (nextChoiceKernel ω start) 0 k) ∘ₘ
        ((choicePMF ω start).toMeasure.map (MeasurableEquiv.piUnique _).symm) := by
  unfold skeletonLaw Kernel.trajMeasure
  rw [Measure.map_comp _ _ (Preorder.measurable_frestrictLe k), Kernel.traj_map_frestrictLe]

lemma skeletonLaw_map_frestrictLe_zero {dfix : ℕ} (ω : Environment dfix) (start : Lattice) :
    (skeletonLaw ω start).map (Preorder.frestrictLe 0) =
      (choicePMF ω start).toMeasure.map (MeasurableEquiv.piUnique _).symm := by
  unfold skeletonLaw Kernel.trajMeasure
  rw [Measure.map_comp _ _ (Preorder.measurable_frestrictLe 0), Kernel.traj_map_frestrictLe,
    Kernel.partialTraj_self, Measure.id_comp]

/-- The first move has the law given by the jump rates at the starting point divided by
three. -/
theorem skeletonLaw_map_zero {dfix : ℕ} (ω : Environment dfix) (start : Lattice) :
    (skeletonLaw ω start).map (fun C => C 0) = (choicePMF ω start).toMeasure := by
  have heval : (fun C : ℕ → Choice => C 0) =
      (fun h : (i : Iic 0) → Choice => h ⟨0, by simp⟩) ∘ Preorder.frestrictLe 0 := rfl
  rw [heval, ← Measure.map_map (by fun_prop) (by fun_prop),
    skeletonLaw_map_frestrictLe_zero, Measure.map_map (by fun_prop) (by fun_prop)]
  convert Measure.map_id (μ := (choicePMF ω start).toMeasure) using 1
  congr 1

/-- The probability that the first move from `start` is `c` is `jumpRate ω start c / 3`. -/
theorem skeletonLaw_first_move {dfix : ℕ} (ω : Environment dfix) (start : Lattice) (c : Choice) :
    skeletonLaw ω start {C | C 0 = c} = ENNReal.ofReal (jumpRate ω start c / 3) := by
  have h := congrArg (fun μ : Measure Choice => μ {c}) (skeletonLaw_map_zero ω start)
  simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c), choicePMF_apply] at h
  rw [← h, Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton c)]
  rfl

lemma measurable_walkState (start : Lattice) (k : ℕ) :
    Measurable (fun C : ℕ → Choice => walkState start C k) := by
  induction k with
  | zero => simp
  | succ k ih =>
      simp only [walkState_succ]
      exact (measurable_of_countable
        (fun q : Choice × Lattice => q.2 + spatialJump q.1)).comp
          ((measurable_pi_apply k).prodMk ih)

end

end OrientedLines
