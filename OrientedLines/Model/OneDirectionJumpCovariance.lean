module

public import OrientedLines.Model.OneDirectionBracket
import OrientedLines.Model.WalkMean
import Mathlib.Probability.Moments.Covariance

/-!
# Conditional second moments of corrected jump increments

These formulas evaluate the original six-choice law, before any limit is taken.
The centred discrete jump variance differs from the rate bracket of the
continuous-time martingale by the square of its conditional mean.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Set OrientedLines.Analysis
open scoped ENNReal NNReal
namespace OrientedLines

/-- One increment of the corrected one-direction walk. -/
noncomputable def correctedJump (u : Environment 1 → ℝ) (ω : Environment 1)
    (c : Choice) (i : Axis) : ℝ :=
  (spatialJump c i : ℝ) +
    if i = 0 then u (translate (spatialJump c) ω) - u ω else 0

/-- The moment per unit time obtained by summing jump products against the
original rates at the current state. -/
noncomputable def correctedJumpRateProduct (u : Environment 1 → ℝ) (ω : Environment 1)
    (i j : Axis) : ℝ :=
  ∑ c : Choice, jumpRate ω 0 c * (correctedJump u ω c i * correctedJump u ω c j)

theorem correctedJumpRateProduct_comm (u : Environment 1 → ℝ) (ω : Environment 1)
    (i j : Axis) :
    correctedJumpRateProduct u ω i j = correctedJumpRateProduct u ω j i := by
  simp only [correctedJumpRateProduct, mul_comm (correctedJump u ω _ i)]

private theorem drift_axis_free (ω : Environment 1) (j : Axis) (hj : j ≠ 0) :
    drift ω 0 j = 0 := by
  have h' : ¬ (j : ℕ) < 1 := by
    intro hj'
    apply hj
    apply Fin.ext
    change (j : ℕ) = 0
    omega
  simp [drift, h']

theorem correctedJump_mean (u : Environment 1 → ℝ) (ω : Environment 1) (i : Axis) :
    (∫ c, correctedJump u ω c i ∂(choicePMF ω 0).toMeasure) =
      if i = 0 then ((drift ω 0 i : ℝ) + envGenerator u ω) / 3 else 0 := by
  classical
  rw [PMF.integral_eq_sum]
  simp only [toReal_choicePMF, smul_eq_mul, correctedJump]
  by_cases hi : i = 0
  · simp only [hi, if_true, mul_add, Finset.sum_add_distrib, sum_choice_spatialJump]
    have h :
        (∑ c : Choice, jumpRate ω 0 c / 3 * (u (translate (spatialJump c) ω) - u ω)) =
          envGenerator u ω / 3 := by
      rw [envGenerator, Finset.sum_div]
      apply Finset.sum_congr rfl
      intro _ _
      ring
    rw [h]
    ring
  · simp only [hi, if_false, add_zero, sum_choice_spatialJump, drift_axis_free ω i hi,
      Int.cast_zero, zero_div]

private theorem spatialJump_cast_apply (j i : Axis) (b : Bool) :
    (spatialJump (j,b) i : ℝ) = if j = i then (sgn b : ℝ) else 0 := by
  by_cases h : j = i
  · subst j
    simp [spatialJump, unitVec, Pi.smul_apply]
  · simp [spatialJump, unitVec, Pi.smul_apply, h, Ne.symm h]

private theorem spatialJump_sign_true (j : Axis) : spatialJump (j,true) = unitVec j := by
  simp [spatialJump, sgn]

private theorem spatialJump_sign_false (j : Axis) : spatialJump (j,false) = -unitVec j := by
  simp [spatialJump, sgn]

theorem correctedJumpRateProduct_axial (u : Environment 1 → ℝ) (ω : Environment 1)
    (hplus : u (translate (unitVec 0) ω) = u ω)
    (hminus : u (translate (-unitVec 0) ω) = u ω) :
    correctedJumpRateProduct u ω 0 0 =
      1 + (∑ j : {j : Axis // j ≠ 0},
        ((u (translate (unitVec j.1) ω) - u ω) ^ 2 +
          (u (translate (-unitVec j.1) ω) - u ω) ^ 2)) / 2 := by
  classical
  rw [correctedJumpRateProduct, Fintype.sum_prod_type]
  have h (j : Axis) :
      (∑ b : Bool, jumpRate ω 0 (j, b) *
          (correctedJump u ω (j, b) 0 * correctedJump u ω (j, b) 0)) =
        if j = 0 then 1 else
          ((u (translate (unitVec j) ω) - u ω) ^ 2 +
            (u (translate (-unitVec j) ω) - u ω) ^ 2) / 2 := by
    rw [Fintype.sum_bool]
    by_cases hj : j = 0
    · subst j
      simp only [correctedJump, spatialJump_cast_apply]
      simp only [if_true, spatialJump_sign_true,
        spatialJump_sign_false, hplus, hminus, sub_self, add_zero, jumpRate]
      norm_num [sgn]
      ring
    · simp only [correctedJump, spatialJump_cast_apply]
      simp only [if_true, hj, if_false, zero_add,
        spatialJump_sign_true, spatialJump_sign_false, jumpRate, drift_axis_free ω _ hj,
        Int.cast_zero, mul_zero, add_zero]
      ring
  simp_rw [h]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (0 : Axis)), if_pos rfl]
  congr 1
  rw [Finset.sum_div]
  rw [← Finset.sum_subtype (Finset.univ.erase (0 : Axis))
    (p := fun j : Axis => j ≠ 0) (by simp) (fun j =>
      ((u (translate (unitVec j) ω) - u ω) ^ 2 +
        (u (translate (-unitVec j) ω) - u ω) ^ 2) / 2)]
  apply Finset.sum_congr rfl
  intro j hj
  have hne : j ≠ 0 := (Finset.mem_erase.mp hj).1
  rw [if_neg hne]

theorem correctedJumpRateProduct_mixed (u : Environment 1 → ℝ) (ω : Environment 1)
    (j : Axis) (hj : j ≠ 0) :
    correctedJumpRateProduct u ω 0 j =
      (u (translate (unitVec j) ω) - u (translate (-unitVec j) ω)) / 2 := by
  classical
  rw [correctedJumpRateProduct, Fintype.sum_prod_type,
    Finset.sum_eq_single j]
  · rw [Fintype.sum_bool]
    simp only [correctedJump, spatialJump_cast_apply]
    simp only [if_true, hj, if_false, add_zero, jumpRate, drift_axis_free ω j hj,
      Int.cast_zero, mul_zero, zero_add, spatialJump_sign_true,
      spatialJump_sign_false]
    norm_num [sgn]
    ring
  · intro k _ hk
    apply Finset.sum_eq_zero
    intro b _
    simp [correctedJump, hj, spatialJump_cast_apply, hk]
  · simp

theorem correctedJumpRateProduct_free (u : Environment 1 → ℝ) (ω : Environment 1)
    (i j : Axis) (hi : i ≠ 0) (hj : j ≠ 0) :
    correctedJumpRateProduct u ω i j = if i = j then 1 else 0 := by
  classical
  rw [correctedJumpRateProduct, Fintype.sum_prod_type, Finset.sum_eq_single i]
  · rw [Fintype.sum_bool]
    by_cases hij : i = j
    · subst i
      norm_num [correctedJump, jumpRate, drift_axis_free ω j hj, spatialJump_cast_apply, hj, sgn]
    · norm_num [correctedJump, jumpRate, spatialJump_cast_apply, hi, hj, hij, sgn]
  · intro k _ hk
    apply Finset.sum_eq_zero
    intro b _
    simp [correctedJump, hi, spatialJump_cast_apply, hk]
  · simp

/-- The exact covariance under the original choice law. Here the (1/3)
comes from the total jump rate; the mean correction is retained. -/
theorem correctedJump_covariance_eq (u : Environment 1 → ℝ) (ω : Environment 1) (i j : Axis) :
    cov[fun c => correctedJump u ω c i, fun c => correctedJump u ω c j;
      (choicePMF ω 0).toMeasure] = correctedJumpRateProduct u ω i j / 3 -
      (∫ c, correctedJump u ω c i ∂(choicePMF ω 0).toMeasure) *
        (∫ c, correctedJump u ω c j ∂(choicePMF ω 0).toMeasure) := by
  rw [covariance_eq_sub]
  · congr 1
    rw [PMF.integral_eq_sum, correctedJumpRateProduct, Finset.sum_div]
    exact Finset.sum_congr rfl fun c _ => by rw [toReal_choicePMF, smul_eq_mul, Pi.mul_apply]; ring
  · let f : Choice → ℝ := fun c => correctedJump u ω c i
    obtain ⟨C, hC⟩ := (Set.finite_range fun c => ‖f c‖).bddAbove
    exact MemLp.of_bound (measurable_of_countable f).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun c => hC (Set.mem_range_self c))
  · let f : Choice → ℝ := fun c => correctedJump u ω c j
    obtain ⟨C, hC⟩ := (Set.finite_range fun c => ‖f c‖).bddAbove
    exact MemLp.of_bound (measurable_of_countable f).aestronglyMeasurable C
      (Filter.Eventually.of_forall fun c => hC (Set.mem_range_self c))

theorem ae_realFourierCorrector_gradient {T : ℝ} [Fact (0 < T)] (i : OrientedAxis 1)
    (K : Cutoff (fun _ : {j : Axis // j ≠ i.1} => (1 / 2 : ℝ)) T) (j : Axis) :
    let u := realFourierCorrector i K
    let g := transLp (unitVec j) u - u
    ∀ᵐ ω ∂environmentLaw 1,
      g ω = u (translate (unitVec j) ω) - u ω ∧
      g (translate (-unitVec j) ω) = u ω - u (translate (-unitVec j) ω) := by
  let u := realFourierCorrector i K
  let g := transLp (unitVec j) u - u
  have hp : ∀ᵐ ω ∂environmentLaw 1, g ω = u (translate (unitVec j) ω) - u ω := by
    filter_upwards [Lp.coeFn_sub (transLp (unitVec j) u) u, coeFn_transLp (unitVec j) u]
      with ω h₁ h₂
    exact (show g ω = (transLp (unitVec j) u) ω - u ω from h₁).trans (by rw [h₂])
  have hm := (measurePreserving_translate (dfix := 1) (-unitVec j)).quasiMeasurePreserving.ae hp
  filter_upwards [hp, hm] with ω h₁ h₂
  refine ⟨h₁, ?_⟩
  change g (translate (-unitVec j) ω) =
    u (translate (unitVec j) (translate (-unitVec j) ω)) - _ at h₂
  rw [translate_translate, add_neg_cancel, translate_zero] at h₂
  exact h₂

/-- The diagonal rate moment agrees almost everywhere with the bracket density
whose mean and second moment are bounded in `OneDirectionBracket`. -/
theorem ae_correctedJumpRateProduct_axial {T : ℝ} [Fact (0 < T)]
    (i : OrientedAxis 1) (hi : i.1 = 0)
    (K : Cutoff (fun _ : {j : Axis // j ≠ i.1} => (1 / 2 : ℝ)) T) :
    let u := realFourierCorrector i K
    let g (j : Axis) := transLp (unitVec j) u - u
    ∀ᵐ ω ∂environmentLaw 1,
      correctedJumpRateProduct u ω 0 0 = 1 + (∑ j : {j : Axis // j ≠ 0},
        ((g j.1) ω ^ 2 + (g j.1) (translate (-unitVec j.1) ω) ^ 2)) / 2 := by
  let u := realFourierCorrector i K
  have hp := coeFn_transLp (unitVec i.1) u
  have hm := coeFn_transLp (-unitVec i.1) u
  rw [show transLp (unitVec i.1) u = u from transLp_self_realFourierCorrector K] at hp
  rw [show transLp (-unitVec i.1) u = u from transLp_neg_self_realFourierCorrector K] at hm
  filter_upwards [hp, hm, ae_all_iff.2 (ae_realFourierCorrector_gradient i K)] with ω h₁ h₂ hg
  rw [hi] at h₁ h₂
  rw [correctedJumpRateProduct_axial u ω h₁.symm h₂.symm]
  congr 1
  congr 1
  apply Finset.sum_congr rfl
  intro j _
  rw [(hg j.1).1, (hg j.1).2]
  ring

/-- The sharp-cutoff Poisson identity yields the exact conditional mean:
only the low-frequency drift remains in the corrected axial increment. -/
theorem ae_correctedJump_mean {T : ℝ} [Fact (0 < T)]
    (i : OrientedAxis 1) (hi : i.1 = 0)
    (K : Cutoff (fun _ : {j : Axis // j ≠ i.1} => (1 / 2 : ℝ)) T) :
    ∀ᵐ ω ∂environmentLaw 1, ∀ j : Axis,
      (∫ c, correctedJump (realFourierCorrector i K) ω c j ∂(choicePMF ω 0).toMeasure) =
        if j = 0 then realPartLp (lowFreqDrift i K) ω / 3 else 0 := by
  filter_upwards [ae_envGenerator_realFourierCorrector i K] with ω h j
  rw [correctedJump_mean, h]
  split_ifs with hj
  · have he : drift ω 0 j = drift ω 0 i.1 := congrArg (drift ω 0) (hj.trans hi.symm)
    rw [he]
    ring
  · rfl

end OrientedLines
