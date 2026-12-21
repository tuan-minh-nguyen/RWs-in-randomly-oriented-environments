module

public import OrientedLines.Model.StationaryRewardMartingale

/-! # Scalar projections of the corrected walk -/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset
open scoped NNReal ENNReal

namespace OrientedLines

variable {dfix : ℕ}

/-- The projection of the lattice displacement onto a real vector. -/
def projectedDisplacement (p : Axis → ℝ) (x : Lattice) : ℝ :=
  ∑ i, p i * (x i : ℝ)

@[simp] theorem projectedDisplacement_zero (p : Axis → ℝ) :
    projectedDisplacement p 0 = 0 := by simp [projectedDisplacement]

theorem projectedDisplacement_add (p : Axis → ℝ) (x y : Lattice) :
    projectedDisplacement p (x+y) = projectedDisplacement p x+projectedDisplacement p y := by
  simp [projectedDisplacement,Pi.add_apply,Int.cast_add,mul_add,Finset.sum_add_distrib]

theorem projectedDisplacement_jump (p : Axis → ℝ) (c : Choice) :
    projectedDisplacement p (spatialJump c) = p c.1*(sgn c.2:ℝ) := by
  rcases c with ⟨i,b⟩
  cases b <;> simp [projectedDisplacement,spatialJump,sgn,unitVec,Pi.single_apply,mul_ite,eq_comm]

/-- Reward corresponding to one jump of a scalar projection of the corrected walk.
For a vector corrector, take its scalar projection for u. -/
def projectedCorrectedReward (p : Axis → ℝ) (u : Environment dfix → ℝ)
    (ω : Environment dfix) (c : Choice) : ℝ :=
  projectedDisplacement p (spatialJump c) + u (translate (spatialJump c) ω) - u ω

theorem stationaryRewardRate_projectedCorrected (p : Axis → ℝ) (u : Environment dfix → ℝ)
    (ω : Environment dfix) :
    stationaryRewardRate (projectedCorrectedReward p u) ω =
      (∑ i, p i * (drift ω 0 i : ℝ)) + envGenerator u ω := by
  unfold stationaryRewardRate rewardRate projectedCorrectedReward envGenerator
  have h (c : Choice) : jumpRate ω 0 c *
      (projectedDisplacement p (spatialJump c) + u (translate (spatialJump c) ω) - u ω) =
      jumpRate ω 0 c * projectedDisplacement p (spatialJump c) +
      jumpRate ω 0 c * (u (translate (spatialJump c) ω) - u ω) := by ring
  simp_rw [h,Finset.sum_add_distrib]
  congr 1
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [projectedDisplacement_jump,jumpRate,sgn]
  ring

theorem sum_projectedCorrectedReward (p : Axis → ℝ) (u : Environment dfix → ℝ)
    (ω : Environment dfix) (n : ℕ) (C : Skeleton) :
    (∑ k ∈ range n, projectedCorrectedReward p u (translate (walkState 0 C k) ω) (C k)) =
      projectedDisplacement p (walkState 0 C n) +
        u (translate (walkState 0 C n) ω) - u ω := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [projectedCorrectedReward,translate_translate,walkState_succ,projectedDisplacement_add]
    rw [add_comm (spatialJump (C n)) (walkState 0 C n)]
    ring

/-- Exact pathwise formula for the corrected martingale with the original
continuous-time generator. -/
theorem compensatedReward_projectedCorrected (p : Axis → ℝ) (u : Environment dfix → ℝ)
    (ω : Environment dfix) (t : ℝ≥0) (z : WalkSpace) :
    compensatedReward ω (fun x c => projectedCorrectedReward p u (translate x ω) c) t z =
      projectedDisplacement p (continuousPath 0 z t) +
        u (translate (continuousPath 0 z t) ω) - u ω -
        ∫ s in (0:ℝ)..t, ((∑ i, p i*(drift (translate (continuousPath 0 z s) ω) 0 i:ℝ)) +
          envGenerator u (translate (continuousPath 0 z s) ω)) := by
  unfold compensatedReward walkRewardSum walkOccupation
  rw [sum_projectedCorrectedReward]
  simp only [rewardRate_translate,stationaryRewardRate_projectedCorrected,continuousPath]

theorem measurable_projectedCorrectedReward (p : Axis → ℝ) (u : Environment dfix → ℝ)
    (hu : Measurable u) (c : Choice) :
    Measurable (fun ω => projectedCorrectedReward p u ω c) :=
  (measurable_const.add (hu.comp (measurable_translate _))).sub hu

theorem integrable_projectedCorrectedReward (p : Axis → ℝ) (u : Environment dfix → ℝ)
    (hu : Integrable u (environmentLaw dfix)) (c : Choice) :
    Integrable (fun ω => projectedCorrectedReward p u ω c) (environmentLaw dfix) := by
  unfold projectedCorrectedReward
  exact ((integrable_const _).add (((measurePreserving_translate _).integrable_comp
    hu.aestronglyMeasurable).2 hu)).sub hu

/-- The actual corrected walk, projected along any fixed real vector, is a
martingale under the quenched law for almost every environment. -/
theorem ae_martingale_projectedCorrected (p : Axis → ℝ) (u : Environment dfix → ℝ)
    (hu : Measurable u) (hI : MemLp u 2 (environmentLaw dfix)) :
    ∀ᵐ ω ∂environmentLaw dfix,
      Martingale (fun (t : ℝ≥0) (z : WalkSpace) =>
        projectedDisplacement p (continuousPath 0 z t) +
          u (translate (continuousPath 0 z t) ω) - u ω -
          ∫ s in (0:ℝ)..t, ((∑ i, p i*(drift (translate (continuousPath 0 z s) ω) 0 i:ℝ)) +
            envGenerator u (translate (continuousPath 0 z s) ω)))
        walkHistoryFiltration (quenchedLaw ω 0) := by
  have h := ae_martingale_stationaryReward (projectedCorrectedReward p u)
    (measurable_projectedCorrectedReward p u hu)
    (integrable_projectedCorrectedReward p u (hI.integrable (by norm_num)))
  filter_upwards [h] with ω hω
  convert hω using 1
  funext t z
  exact (compensatedReward_projectedCorrected p u ω t z).symm

end OrientedLines
