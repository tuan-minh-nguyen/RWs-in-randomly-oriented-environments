module

public import OrientedLines.Model.CenteredGradientAverage
public import OrientedLines.Model.OneDirectionBracket
public import OrientedLines.Model.OneDirectionJumpCovariance

/-!
# Second-moment bounds for the axial bracket on the original skeleton

The four forward or backward gradient squares are averaged separately,
then combined by Cauchy--Schwarz. The bound applies to the full fields.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Set OrientedLines.Analysis
open scoped ENNReal NNReal
namespace OrientedLines

private abbrev FreeAxis := {j : Axis // j ≠ 0}
private abbrev FreeIncrement := {j : Axis // j ≠ 0} × Bool

def bracketShift (a : {j : Axis // j ≠ 0} × Bool) : Lattice :=
  if a.2 then 0 else -unitVec a.1.1

/-- The axial rate bracket density minus its mean. -/
noncomputable def axialCenteredRateBracket (u : EnvL2 1) (ω : Environment 1) : ℝ :=
  (∑ a : {j : Axis // j ≠ 0} × Bool,
    let g := transLp (unitVec a.1.1) u - u
    g (translate (bracketShift a) ω) ^ 2 -
      ∫ η, g η ^ 2 ∂environmentLaw 1) / 2

private theorem cardinal_freeIncrement : Fintype.card FreeIncrement = 4 := by
  have h : Fintype.card FreeAxis = 2 := by
    change Fintype.card {j : Axis // ¬j = 0} = 2
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    decide
  rw [Fintype.card_prod, h, Fintype.card_bool]

local instance bracketAveragePositivePeriod : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The original annealed jump skeleton accumulates only logarithmic temporal
correlations of the centered axial rate bracket. -/
theorem integral_axialCenteredRateBracket_sum_sq_le {R : ℝ} (hR : 1 ≤ R)
    (N : ℕ) (hN : 0 < N) :
    let i : OrientedAxis 1 := ⟨0, by decide⟩
    let K := ballComplCutoff (T := 2 * Real.pi)
      (fun _ : {j : Axis // j ≠ 0} => by norm_num :
        ∀ _ : {j : Axis // j ≠ 0}, 0 < (1 / 2 : ℝ))
      (inv_pos.mpr (zero_lt_one.trans_le hR))
    let u := realFourierCorrector i K
    let g (j : {j : Axis // j ≠ 0}) := transLp (unitVec j.1) u - u
    MemLp (fun p : Environment 1 × (ℕ → Choice) => ∑ k ∈ Finset.range N,
      axialCenteredRateBracket u (translate (walkState 0 p.2 k) p.1)) 2 (annealedSkeletonLaw 1 0) ∧
    (∫ p : Environment 1 × (ℕ → Choice),
      (∑ k ∈ Finset.range N, axialCenteredRateBracket u (translate (walkState 0 p.2 k) p.1)) ^ 2
        ∂annealedSkeletonLaw 1 0) ≤
      2 * N * (∑ j, ∫ ω, g j ω ^ 4 ∂environmentLaw 1) +
        8 * N * (3 * Real.pi / 8 + 1) * (1 + Real.log N) * (Real.pi * R) ^ 2 *
          ∑ j, ‖g j‖ ^ 2 := by
  classical
  let i : OrientedAxis 1 := ⟨0, by decide⟩
  let K := ballComplCutoff (T := 2 * Real.pi)
    (fun _ : {j : Axis // j ≠ 0} => by norm_num :
      ∀ _ : {j : Axis // j ≠ 0}, 0 < (1 / 2 : ℝ))
    (inv_pos.mpr (zero_lt_one.trans_le hR))
  let u := realFourierCorrector i K
  let g (j : FreeAxis) := transLp (unitVec j.1) u - u
  let M := annealedSkeletonLaw 1 0
  let C : ℝ := 4 * N * (3 * Real.pi / 8 + 1) * (1 + Real.log N) * (Real.pi * R) ^ 2
  let F (a : FreeIncrement) (p : Environment 1 × (ℕ → Choice)) :=
    ∑ k ∈ Finset.range N,
      ((g a.1) (translate (walkState 0 p.2 k + bracketShift a) p.1) ^ 2 -
        ∫ ω, (g a.1) ω ^ 2 ∂environmentLaw 1)
  let E (p : Environment 1 × (ℕ → Choice)) :=
    ∑ k ∈ Finset.range N, axialCenteredRateBracket u (translate (walkState 0 p.2 k) p.1)
  have hcomp (a : FreeIncrement) :
      MemLp (F a) 2 M ∧
      (∫ p, F a p ^ 2 ∂M) ≤ (N : ℝ) * (∫ ω, g a.1 ω ^ 4 ∂environmentLaw 1) +
        C * ‖g a.1‖ ^ 2 :=
    cutoffGradient_annealed_skeleton_sum_sq_le a.1 hR (bracketShift a) N hN
  have heq (p : Environment 1 × (ℕ → Choice)) : E p = (∑ a, F a p) / 2 := by
    dsimp only [E, axialCenteredRateBracket, F, g]
    rw [← Finset.sum_div, Finset.sum_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro k _
    rw [translate_translate, add_comm (bracketShift a)]
  have hE : MemLp E 2 M := by
    have h₀ : MemLp (fun p => ∑ a, F a p) 2 M :=
      memLp_finsetSum Finset.univ fun a _ => (hcomp a).1
    have h : MemLp (fun p => (∑ a, F a p) / 2) 2 M := by
      convert h₀.const_mul (2⁻¹ : ℝ) using 1
      funext p
      ring
    exact (memLp_congr_ae (Filter.Eventually.of_forall heq)).mpr h
  have hpoint (p : Environment 1 × (ℕ → Choice)) : E p ^ 2 ≤ ∑ a, F a p ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset FreeIncrement)
      (fun _ => (1 : ℝ)) (fun a => F a p)
    simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ,
      cardinal_freeIncrement, nsmul_eq_mul, Nat.cast_ofNat, mul_one] at h
    rw [heq, div_pow, div_le_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 2)]
    linarith only [h]
  refine ⟨hE, ?_⟩
  change (∫ p, E p ^ 2 ∂M) ≤ 2 * N * (∑ j : FreeAxis, ∫ ω, g j ω ^ 4 ∂environmentLaw 1) +
    8 * N * (3 * Real.pi / 8 + 1) * (1 + Real.log N) * (Real.pi * R) ^ 2 * ∑ j : FreeAxis, ‖g j‖ ^ 2
  refine (integral_mono hE.integrable_sq
      (integrable_finsetSum _ fun a _ => (hcomp a).1.integrable_sq) hpoint).trans ?_
  rw [integral_finsetSum _ fun a _ => (hcomp a).1.integrable_sq]
  refine (Finset.sum_le_sum fun a _ => (hcomp a).2).trans_eq ?_
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool]
  simp_rw [← two_mul, mul_add, Finset.sum_add_distrib, ← Finset.mul_sum]
  dsimp only [C]
  ring

/-- The deterministic mean of the axial rate bracket. -/
noncomputable def axialRateBracketMean (u : EnvL2 1) : ℝ :=
  1 + ∑ j : {j : Axis // j ≠ 0}, ∫ ω,
    (transLp (unitVec j.1) u - u) ω ^ 2 ∂environmentLaw 1

/-- The centered observable in the averaging estimate is precisely the
actual axial rate bracket minus its deterministic mean. -/
theorem ae_axialRateBracket_centered {T : ℝ} [Fact (0 < T)]
    (K : Cutoff (fun _ : {j : Axis // j ≠ 0} => (1 / 2 : ℝ)) T) :
    let i : OrientedAxis 1 := ⟨0, by decide⟩
    let u := realFourierCorrector i K
    ∀ᵐ ω ∂environmentLaw 1,
      correctedJumpRateProduct u ω 0 0 =
        axialRateBracketMean u + axialCenteredRateBracket u ω := by
  let i : OrientedAxis 1 := ⟨0, by decide⟩
  let u := realFourierCorrector i K
  have h := ae_correctedJumpRateProduct_axial i rfl K
  filter_upwards [h] with ω hω
  change correctedJumpRateProduct u ω 0 0 = axialRateBracketMean u + axialCenteredRateBracket u ω
  rw [hω, axialRateBracketMean, axialCenteredRateBracket, Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, bracketShift, Bool.false_eq_true, if_false, if_true,
    translate_zero]
  have he :
      (∑ j : FreeAxis,
        (((transLp (unitVec j.1) u - u) ω ^ 2 -
          ∫ η, (transLp (unitVec j.1) u - u) η ^ 2 ∂environmentLaw 1) +
        ((transLp (unitVec j.1) u - u) (translate (-unitVec j.1) ω) ^ 2 -
          ∫ η, (transLp (unitVec j.1) u - u) η ^ 2 ∂environmentLaw 1))) =
      (∑ j : FreeAxis, ((transLp (unitVec j.1) u - u) ω ^ 2 +
        (transLp (unitVec j.1) u - u) (translate (-unitVec j.1) ω) ^ 2)) -
        2 * (∑ j : FreeAxis, ∫ η, (transLp (unitVec j.1) u - u) η ^ 2 ∂environmentLaw 1) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [he]
  ring

theorem sum_grad_four_le {R : ℝ} (hR : 1 ≤ R) :
    let i : OrientedAxis 1 := ⟨0, by decide⟩
    let K := ballComplCutoff (T := 2 * Real.pi)
      (fun _ : {j : Axis // j ≠ 0} => by norm_num :
        ∀ _ : {j : Axis // j ≠ 0}, 0 < (1 / 2 : ℝ))
      (inv_pos.mpr (zero_lt_one.trans_le hR))
    let u := realFourierCorrector i K
    let g (j : {j : Axis // j ≠ 0}) := transLp (unitVec j.1) u - u
    (∑ j, ∫ ω, g j ω ^ 4 ∂environmentLaw 1) ≤
      96 * Real.exp (1 / 2) * (2 / Real.pi + Real.pi ^ 2) ^ 2 * (1 + Real.log R) ^ 2 := by
  let i : OrientedAxis 1 := ⟨0, by decide⟩
  let K := ballComplCutoff (T := 2 * Real.pi)
    (fun _ : {j : Axis // j ≠ 0} => by norm_num :
      ∀ _ : {j : Axis // j ≠ 0}, 0 < (1 / 2 : ℝ))
    (inv_pos.mpr (zero_lt_one.trans_le hR))
  let u := realFourierCorrector i K
  let g (j : FreeAxis) := transLp (unitVec j.1) u - u
  let U (ω : Environment 1) := ∑ j : FreeAxis, (g j) ω ^ 2
  have h₄ (j : FreeAxis) : Integrable (fun ω => (g j) ω ^ 4) (environmentLaw 1) := by
    rw [show g j = realPartLp (fieldGrad j.1 (fourierCorrector i K)) by rw [realPartLp_fieldGrad]; rfl,
      fieldGrad_fourierCorrector (i := i) K (j := j.1) j.2, ← multiplierField_smul]
    have h := (hasSubgaussianMGF_realPartLp_multiplierField (i := i)
      ((-2 : ℂ) • cutLp K j)).memLp 4
    simpa only [Real.norm_eq_abs, show ∀ x : ℝ, |x| ^ 4 = x ^ 4 by
      intro x; rw [← abs_pow, abs_of_nonneg (by positivity)]] using h.integrable_norm_pow
        (by decide : (4 : ℕ) ≠ 0)
  have hU : Integrable (fun ω => U ω ^ 2) (environmentLaw 1) := by
    let F (ω : Environment 1) := ∑ j : FreeAxis, (g j) ω ^ 4
    have hi : Integrable (fun ω => 2 * F ω) (environmentLaw 1) :=
      (integrable_finsetSum Finset.univ fun j _ => h₄ j).const_mul 2
    have hmeas (j : FreeAxis) : AEStronglyMeasurable (fun ω => (g j) ω ^ 2) (environmentLaw 1) :=
      ((Lp.aestronglyMeasurable (g j)).aemeasurable.pow_const 2).aestronglyMeasurable
    have hm : AEStronglyMeasurable U (environmentLaw 1) :=
      Finset.aestronglyMeasurable_fun_sum _ fun j _ => hmeas j
    refine hi.mono' ((hm.aemeasurable.pow_const 2).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hc : Fintype.card FreeAxis = 2 := by
      change Fintype.card {j : Axis // ¬j = 0} = 2
      rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
      decide
    have hh := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset FreeAxis)
      (fun _ => (1 : ℝ)) (fun j => (g j) ω ^ 2)
    simpa only [U, F, one_mul, one_pow, Finset.sum_const, Finset.card_univ, hc,
      nsmul_eq_mul, Nat.cast_ofNat, mul_one, ← pow_mul, show (2 : ℕ) * 2 = 4 by decide] using hh
  have hsum : (∫ ω, ∑ j : FreeAxis, (g j) ω ^ 4 ∂environmentLaw 1) ≤
      ∫ ω, U ω ^ 2 ∂environmentLaw 1 := by
    apply integral_mono (integrable_finsetSum Finset.univ fun j _ => h₄ j) hU
    intro ω
    simpa only [U, ← pow_mul, show (2 : ℕ) * 2 = 4 by decide] using
      (Finset.sum_sq_le_sq_sum_of_nonneg (s := (Finset.univ : Finset FreeAxis))
        (f := fun j => (g j) ω ^ 2) (fun j _ => sq_nonneg _))
  rw [integral_finsetSum Finset.univ fun j _ => h₄ j] at hsum
  have h := (realFourierCorrector_onevar i hR).2.2
  have hb : (∫ ω, U ω ^ 2 ∂environmentLaw 1) ≤
      96 * Real.exp (1 / 2) * (2 / Real.pi + Real.pi ^ 2) ^ 2 * (1 + Real.log R) ^ 2 := by
    simpa only [U, g, u, K, sq_abs] using h
  exact hsum.trans hb

end OrientedLines
