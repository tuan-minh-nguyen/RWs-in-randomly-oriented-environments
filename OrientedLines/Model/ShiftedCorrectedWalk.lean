module
public import OrientedLines.Model.ShiftedRewardL2
public import OrientedLines.Model.ShiftedDrift

/-! # Corrected-walk martingale and bracket with the independent shift -/
@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal
namespace OrientedLines
open Discrete
variable {dfix R : ℕ} [NeZero R]

def shiftedProjectedCorrectedReward (p : Axis → ℝ) (u : ShiftedEnvironment dfix R → ℝ)
    (w : ShiftedEnvironment dfix R) (c : Choice) : ℝ :=
  projectedDisplacement p (spatialJump c)+u (shiftedTranslate (spatialJump c) w)-u w

omit [NeZero R] in
theorem shiftedRewardRate_projectedCorrected (p : Axis → ℝ) (u : ShiftedEnvironment dfix R → ℝ)
    (w : ShiftedEnvironment dfix R) :
    shiftedRewardRate (shiftedProjectedCorrectedReward p u) w=
      (∑ i,p i*(drift w.1 0 i:ℝ))+shiftedGenerator u w := by
  unfold shiftedRewardRate shiftedProjectedCorrectedReward shiftedGenerator
  have h (c : Choice) : jumpRate w.1 0 c*
      (projectedDisplacement p (spatialJump c)+u (shiftedTranslate (spatialJump c) w)-u w)=
      jumpRate w.1 0 c*projectedDisplacement p (spatialJump c)+
      jumpRate w.1 0 c*(u (shiftedTranslate (spatialJump c) w)-u w) := by ring
  simp_rw [h,Finset.sum_add_distrib]
  congr 1
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i hi
  simp [projectedDisplacement_jump,jumpRate,sgn]
  ring

omit [NeZero R] in
theorem sum_shiftedProjectedCorrectedReward (p : Axis → ℝ)
    (u : ShiftedEnvironment dfix R → ℝ) (w : ShiftedEnvironment dfix R) (n : ℕ) (C : Skeleton) :
    (∑ k∈range n,shiftedProjectedCorrectedReward p u (shiftedTranslate (walkState 0 C k) w) (C k))=
      projectedDisplacement p (walkState 0 C n)+u (shiftedTranslate (walkState 0 C n) w)-u w := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ,ih]
    simp only [shiftedProjectedCorrectedReward,shiftedTranslate_comp,walkState_succ,projectedDisplacement_add]
    rw [add_comm (spatialJump (C n)) (walkState 0 C n)]
    ring

omit [NeZero R] in
theorem compensatedReward_shiftedProjectedCorrected (p : Axis → ℝ)
    (u : ShiftedEnvironment dfix R → ℝ) (w : ShiftedEnvironment dfix R) (t : ℝ≥0) (z : WalkSpace) :
    compensatedReward w.1 (fun x c => shiftedProjectedCorrectedReward p u (shiftedTranslate x w) c) t z=
      projectedDisplacement p (continuousPath 0 z t)+u (shiftedTranslate (continuousPath 0 z t) w)-u w-
      walkOccupation (fun x => (∑ i,p i*(drift (shiftedTranslate x w).1 0 i:ℝ))+
        shiftedGenerator u (shiftedTranslate x w)) t z := by
  unfold compensatedReward walkRewardSum
  rw [sum_shiftedProjectedCorrectedReward]
  simp only [continuousPath]
  have he : rewardRate w.1 (fun x c => shiftedProjectedCorrectedReward p u (shiftedTranslate x w) c)=
      fun x => shiftedRewardRate (shiftedProjectedCorrectedReward p u) (shiftedTranslate x w) :=
    funext fun x => shiftedRewardRate_translate (shiftedProjectedCorrectedReward p u) w x
  rw [he]
  simp_rw [shiftedRewardRate_projectedCorrected]

theorem measurable_shiftedProjectedCorrectedReward (p : Axis → ℝ)
    (u : ShiftedEnvironment dfix R → ℝ) (hu : Measurable u) (c : Choice) :
    Measurable (fun w => shiftedProjectedCorrectedReward p u w c) :=
  (measurable_const.add (hu.comp (measurePreserving_shiftedTranslate _).measurable)).sub hu

theorem memLp_shiftedProjectedCorrectedReward (p : Axis → ℝ)
    (u : ShiftedEnvironment dfix R → ℝ)
    (hI : MemLp u 2 (shiftedEnvironmentLaw R dfix)) (c : Choice) :
    MemLp (fun w => shiftedProjectedCorrectedReward p u w c) 2 (shiftedEnvironmentLaw R dfix) := by
  have h : MemLp (fun w => u (shiftedTranslate (spatialJump c) w)) 2 (shiftedEnvironmentLaw R dfix) :=
    hI.comp_measurePreserving (measurePreserving_shiftedTranslate (spatialJump c))
  exact ((memLp_const (projectedDisplacement p (spatialJump c))).add h).sub hI

/-- Equations (mart) and (martbr) for the shifted corrector, in every
scalar projection and for almost every initial environment simultaneously
for every initial shift. -/
theorem ae_shiftedProjectedCorrected_bracket (p : Axis → ℝ)
    (u : ShiftedEnvironment dfix R → ℝ) (hu : Measurable u)
    (hI : MemLp u 2 (shiftedEnvironmentLaw R dfix)) :
    ∀ᵐ ω ∂environmentLaw dfix, ∀ θ : CellShift R,
      let w : ShiftedEnvironment dfix R := (ω,θ)
      let M := fun (t : ℝ≥0) (z : WalkSpace) =>
        projectedDisplacement p (continuousPath 0 z t)+u (shiftedTranslate (continuousPath 0 z t) w)-u w-
          walkOccupation (fun x => (∑ i,p i*(drift (shiftedTranslate x w).1 0 i:ℝ))+
            shiftedGenerator u (shiftedTranslate x w)) t z
      let Q := walkOccupation (fun x => shiftedRewardRate
        (fun η c => (shiftedProjectedCorrectedReward p u η c)^2) (shiftedTranslate x w))
      Martingale M walkHistoryFiltration (quenchedLaw ω 0) ∧
      (∀ t,MemLp (M t) 2 (quenchedLaw ω 0)) ∧
      IsStronglyPredictable walkHistoryFiltration Q ∧
      (∀ z,Q 0 z=0 ∧ Monotone (fun t => Q t z) ∧ Continuous (fun t => Q t z)) ∧
      Martingale (fun t z => (M t z)^2-Q t z) walkHistoryFiltration (quenchedLaw ω 0) := by
  have h := ae_shiftedReward_martingales (shiftedProjectedCorrectedReward p u)
    (measurable_shiftedProjectedCorrectedReward p u hu) (memLp_shiftedProjectedCorrectedReward p u hI)
  filter_upwards [h] with ω hω
  intro θ
  dsimp only
  obtain ⟨hM,hMI,hQI,hQ⟩ := hω θ
  have he : compensatedReward ω (fun x c => shiftedProjectedCorrectedReward p u
      (shiftedTranslate x (ω,θ)) c) =
      fun (t : ℝ≥0) (z : WalkSpace) => projectedDisplacement p (continuousPath 0 z t)+
        u (shiftedTranslate (continuousPath 0 z t) (ω,θ))-u (ω,θ)-
        walkOccupation (fun x => (∑ i,p i*(drift (shiftedTranslate x (ω,θ)).1 0 i:ℝ))+
          shiftedGenerator u (shiftedTranslate x (ω,θ))) t z := by
    funext t z
    exact compensatedReward_shiftedProjectedCorrected p u (ω,θ) t z
  have hQe : rewardRate ω (fun x c => (shiftedProjectedCorrectedReward p u (shiftedTranslate x (ω,θ)) c)^2)=
      fun x => shiftedRewardRate (fun η c => (shiftedProjectedCorrectedReward p u η c)^2)
        (shiftedTranslate x (ω,θ)) :=
    funext fun x => shiftedRewardRate_translate (fun η c => (shiftedProjectedCorrectedReward p u η c)^2) (ω,θ) x
  rw [he] at hM hMI hQ
  rw [← hQe]
  exact ⟨hM,hMI,stronglyPredictable_rewardBracket _ _,
    fun z => ⟨walkOccupation_zero _ z,monotone_rewardBracket _ _ z,continuous_walkOccupation _ z⟩,hQ⟩

/-- The bracket density used for the finite-cell corrected walk in Section 5
is exactly that of the martingale in Section 6. -/
theorem shiftedRewardRate_corrector_bracket (κ : Environment dfix → Site 3 → Axis → Axis → ℝ)
    (P : Datum 3) (w : ShiftedEnvironment dfix R) :
    shiftedRewardRate (fun η c => (shiftedProjectedCorrectedReward P.1
      (shiftedCorrector κ P) η c)^2) w=shiftedBracketDensity κ P w := by
  rw [shiftedBracketDensity_eq_jumpRate]
  unfold shiftedRewardRate shiftedProjectedCorrectedReward
  simp_rw [projectedDisplacement_jump,mul_comm (P.1 _)]

end OrientedLines
