module

public import OrientedLines.Model.JumpChain

/-!
# The transition law of the jump chain at every step

Jointly with the first `k + 1` moves, the next move has the law given by the jump rates
divided by three at the current position. These lemmas were written and checked by the
independent audit of the statement of Theorem 1.1 (17 December 2026).
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Preorder OrientedLines
open scoped ENNReal NNReal

namespace OrientedLines

/-- the position computed from a prefix of `k+1` moves is the position of the walk after
`k+1` moves -/
theorem prefixState_frestrictLe (start : Lattice) (C : ℕ → Choice) (k : ℕ) :
    prefixState start (frestrictLe k C) = walkState start C (k + 1) := by
  unfold prefixState walkState
  congr 1
  have h1 : ∑ j : Iic k, spatialJump (frestrictLe k C j) =
      ∑ j ∈ Iic k, spatialJump (C j) :=
    Finset.sum_coe_sort (Finset.Iic k) (fun j => spatialJump (C j))
  rw [h1]
  congr 1
  ext j
  simp

/-- Markov property of the jump chain at EVERY step: jointly with the first `k+1` moves,
the move number `k+1` is drawn from the jump rates divided by three at the current position. -/
theorem skeleton_step {dfix : ℕ} (ω : Environment dfix) (start : Lattice) (k : ℕ) :
    (skeletonLaw ω start).map (fun C => (frestrictLe k C, C (k + 1))) =
      (skeletonLaw ω start).map (frestrictLe k) ⊗ₘ nextChoiceKernel ω start k := by
  unfold skeletonLaw
  exact (Kernel.map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
    (X := fun _ : ℕ => Choice) (μ₀ := (choicePMF ω start).toMeasure)
    (κ := nextChoiceKernel ω start) (a := k)).symm

/-- the transition kernel evaluated along a trajectory -/
theorem nextChoice_along {dfix : ℕ} (ω : Environment dfix) (start : Lattice) (k : ℕ)
    (C : ℕ → Choice) (c : Choice) :
    nextChoiceKernel ω start k (frestrictLe k C) {c} =
      ENNReal.ofReal (jumpRate ω (walkState start C (k + 1)) c / 3) := by
  rw [nextChoiceKernel_apply, prefixState_frestrictLe,
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton c), choicePMF_apply]

/-- the walk makes nearest-neighbour steps: consecutive positions differ by `±e_i` -/
theorem walkState_step (start : Lattice) (C : ℕ → Choice) (k : ℕ) :
    walkState start C (k + 1) - walkState start C k = unitVec (C k).1 ∨
    walkState start C (k + 1) - walkState start C k = - unitVec (C k).1 := by
  rw [walkState_succ]
  rcases h : (C k).2 with _ | _
  · right; simp [spatialJump, sgn, h]
  · left; simp [spatialJump, sgn, h]

end OrientedLines
