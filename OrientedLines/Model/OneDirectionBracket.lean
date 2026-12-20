module

public import OrientedLines.Model.OneDirectionMoments

/-!
# Moments of the one-direction bracket density

This file bounds the bracket density appearing in Section 6.3. It does not
identify it with the predictable quadratic variation of the walk.
-/

@[expose] public section

open MeasureTheory Set OrientedLines.Analysis

namespace OrientedLines

local instance bracketPositivePeriod : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

variable {dfix : ℕ}

private theorem integral_translate_ae {f : Environment dfix → ℝ}
    (hf : AEStronglyMeasurable f (environmentLaw dfix)) (x : Lattice) :
    (∫ ω, f (translate x ω) ∂environmentLaw dfix) =
      ∫ ω, f ω ∂environmentLaw dfix := by
  have hx := measurePreserving_translate (dfix := dfix) x
  rw [← integral_map hx.measurable.aemeasurable (hx.map_eq.symm ▸ hf), hx.map_eq]

private theorem integrable_translate {f : Environment dfix → ℝ}
    (hf : Integrable f (environmentLaw dfix)) (x : Lattice) :
    Integrable (fun ω => f (translate x ω)) (environmentLaw dfix) := by
  have hx := measurePreserving_translate (dfix := dfix) x
  exact (hx.map_eq.symm ▸ hf).comp_aemeasurable hx.measurable.aemeasurable

theorem gradient_memLp_four (i : OrientedAxis dfix)
    (K : Cutoff (fun _ : {j : Axis // j ≠ i.1} => (1 / 2 : ℝ)) (2 * Real.pi))
    {j : Axis} (hj : j ≠ i.1) :
    MemLp (transLp (unitVec j) (realFourierCorrector i K) - realFourierCorrector i K)
      4 (environmentLaw dfix) := by
  rw [realFourierCorrector, ← realPartLp_fieldGrad, fourierCorrector,
    fieldGrad_multiplierField, transversePart_unitVec_of_ne hj]
  exact (hasSubgaussianMGF_realPartLp_multiplierField _).memLp 4

/-- The one-direction bracket density has the mean and second moment
bounds of Section 6.3, with explicit constants. -/
theorem oneDirection_bracket_density_moments (i : OrientedAxis dfix)
    {R : ℝ} (hR : 1 ≤ R) :
    let K := ballComplCutoff (T := 2 * Real.pi)
      (fun _ : {j : Axis // j ≠ i.1} => by norm_num :
        ∀ _ : {j : Axis // j ≠ i.1}, 0 < (1 / 2 : ℝ))
      (inv_pos.mpr (zero_lt_one.trans_le hR))
    let u := realFourierCorrector i K
    let g := fun j : {j : Axis // j ≠ i.1} => transLp (unitVec j.1) u - u
    let q := fun ω => 1 + (∑ j, ((g j) ω ^ 2 +
        (g j) (translate (-unitVec j.1) ω) ^ 2)) / 2
    Integrable (fun ω => q ω ^ 2) (environmentLaw dfix) ∧
    (0 ≤ (∫ ω, q ω ∂environmentLaw dfix) - (1 + (2 / Real.pi) * Real.log R) ∧
      (∫ ω, q ω ∂environmentLaw dfix) - (1 + (2 / Real.pi) * Real.log R) ≤ Real.pi ^ 2) ∧
    (∫ ω, q ω ^ 2 ∂environmentLaw dfix) ≤ 2 +
      288 * Real.exp (1 / 2) * (2 / Real.pi + Real.pi ^ 2) ^ 2 * (1 + Real.log R) ^ 2 := by
  classical
  let J := {j : Axis // j ≠ i.1}
  have hJ : Fintype.card J = 2 := by
    change Fintype.card {j : Axis // ¬ j = i.1} = 2
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    decide
  let K := ballComplCutoff (T := 2 * Real.pi)
    (fun _ : J => by norm_num : ∀ _ : J, 0 < (1 / 2 : ℝ))
    (inv_pos.mpr (zero_lt_one.trans_le hR))
  let u := realFourierCorrector i K
  let g (j : J) := transLp (unitVec j.1) u - u
  let A (ω : Environment dfix) := ∑ j, (g j) ω ^ 2
  let B (ω : Environment dfix) := ∑ j : J, (g j) (translate (-unitVec j.1) ω) ^ 2
  let q (ω : Environment dfix) := 1 + (A ω + B ω) / 2
  let C (ω : Environment dfix) := ∑ j : J, (g j) (translate (-unitVec j.1) ω) ^ 4
  have h₂ (j : J) : Integrable (fun ω => (g j) ω ^ 2) (environmentLaw dfix) :=
    (Lp.memLp (g j)).integrable_sq
  have h₄ (j : J) : Integrable (fun ω => (g j) ω ^ 4) (environmentLaw dfix) := by
    have h : MemLp (g j) 4 (environmentLaw dfix) := gradient_memLp_four i K j.2
    have habs (x : ℝ) : |x| ^ 4 = x ^ 4 := by
      rw [← abs_pow, abs_of_nonneg (by positivity)]
    simpa only [Real.norm_eq_abs, habs] using h.integrable_norm_pow (by decide : (4 : ℕ) ≠ 0)
  have hA : Integrable A (environmentLaw dfix) := integrable_finsetSum _ fun j _ => h₂ j
  have hB : Integrable B (environmentLaw dfix) := integrable_finsetSum _ fun j _ =>
    integrable_translate (h₂ j) (-unitVec j.1)
  have hC : Integrable C (environmentLaw dfix) := integrable_finsetSum _ fun j _ =>
    integrable_translate (h₄ j) (-unitVec j.1)
  have hBmean : (∫ ω, B ω ∂environmentLaw dfix) = ∫ ω, A ω ∂environmentLaw dfix := by
    dsimp only [A, B]
    rw [integral_finsetSum _ fun j _ => integrable_translate (h₂ j) (-unitVec j.1),
      integral_finsetSum _ fun j _ => h₂ j]
    exact Finset.sum_congr rfl fun j _ =>
      integral_translate_ae (h₂ j).aestronglyMeasurable (-unitVec j.1)
  have hqmean : (∫ ω, q ω ∂environmentLaw dfix) = 1 + ∫ ω, A ω ∂environmentLaw dfix := by
    dsimp only [q]
    have hAB : Integrable (fun ω => A ω + B ω) (environmentLaw dfix) := hA.add hB
    rw [integral_add (integrable_const _) (hAB.div_const _), integral_div,
      integral_add hA hB, hBmean, integral_const]
    simp
  have hA4 (ω : Environment dfix) : (∑ j, (g j) ω ^ 4) ≤ A ω ^ 2 := by
    simpa only [A, ← pow_mul, show (2 : ℕ) * 2 = 4 by decide] using
      (Finset.sum_sq_le_sq_sum_of_nonneg (s := Finset.univ)
        (f := fun j : J => (g j) ω ^ 2) (fun j _ => sq_nonneg _))
  have hA2 (ω : Environment dfix) : A ω ^ 2 ≤ 2 * ∑ j, (g j) ω ^ 4 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset J)
      (fun _ => (1 : ℝ)) (fun j => (g j) ω ^ 2)
    simpa only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, hJ, nsmul_eq_mul,
      Nat.cast_ofNat, mul_one, ← pow_mul, show (2 : ℕ) * 2 = 4 by decide] using h
  have hB2 (ω : Environment dfix) : B ω ^ 2 ≤ 2 * C ω := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset J)
      (fun _ => (1 : ℝ)) (fun j => (g j) (translate (-unitVec j.1) ω) ^ 2)
    simpa only [B, C, one_mul, one_pow, Finset.sum_const, Finset.card_univ, hJ, nsmul_eq_mul,
      Nat.cast_ofNat, mul_one, ← pow_mul, show (2 : ℕ) * 2 = 4 by decide] using h
  have hAint : Integrable (fun ω => A ω ^ 2) (environmentLaw dfix) := by
    refine ((integrable_finsetSum (Finset.univ : Finset J) fun j _ => h₄ j).const_mul (2 : ℝ)).mono'
      (hA.aestronglyMeasurable.pow _) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hA2 ω
  have hCmean : (∫ ω, C ω ∂environmentLaw dfix) ≤ ∫ ω, A ω ^ 2 ∂environmentLaw dfix := by
    dsimp only [C]
    rw [integral_finsetSum _ fun j _ => integrable_translate (h₄ j) (-unitVec j.1),
      show (∑ j : J, ∫ ω, (g j) (translate (-unitVec j.1) ω) ^ 4 ∂environmentLaw dfix) =
        ∑ j : J, ∫ ω, (g j) ω ^ 4 ∂environmentLaw dfix from Finset.sum_congr rfl
        fun j _ => integral_translate_ae (h₄ j).aestronglyMeasurable (-unitVec j.1),
      ← integral_finsetSum _ fun j _ => h₄ j]
    exact integral_mono (integrable_finsetSum (Finset.univ : Finset J) fun j _ => h₄ j) hAint hA4
  have hdom : ∀ ω, q ω ^ 2 ≤ 2 + A ω ^ 2 + 2 * C ω := by
    intro ω
    have h := hB2 ω
    dsimp only [q]
    nlinarith only [h, sq_nonneg (A ω - B ω), sq_nonneg ((A ω + B ω) / 2 - 1)]
  have hdomi : Integrable (fun ω => 2 + A ω ^ 2 + 2 * C ω) (environmentLaw dfix) :=
    ((integrable_const _).add hAint).add (hC.const_mul _)
  have hqi : Integrable q (environmentLaw dfix) :=
    (integrable_const _).add ((hA.add hB).div_const _)
  have hq2 : Integrable (fun ω => q ω ^ 2) (environmentLaw dfix) := by
    refine hdomi.mono' (hqi.aestronglyMeasurable.pow _) (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact hdom ω
  let q' (ω : Environment dfix) := 1 + (∑ j : J,
      ((g j) ω ^ 2 + (g j) (translate (-unitVec j.1) ω) ^ 2)) / 2
  have hq_repr : q' = q := by
    funext ω
    dsimp only [q', q, A, B]
    rw [Finset.sum_add_distrib]
  dsimp only
  change Integrable (fun ω => q' ω ^ 2) (environmentLaw dfix) ∧
    (0 ≤ (∫ ω, q' ω ∂environmentLaw dfix) - (1 + (2 / Real.pi) * Real.log R) ∧
      (∫ ω, q' ω ∂environmentLaw dfix) - (1 + (2 / Real.pi) * Real.log R) ≤ Real.pi ^ 2) ∧
    (∫ ω, q' ω ^ 2 ∂environmentLaw dfix) ≤ 2 +
      288 * Real.exp (1 / 2) * (2 / Real.pi + Real.pi ^ 2) ^ 2 * (1 + Real.log R) ^ 2
  rw [hq_repr]
  have hm := realFourierCorrector_onevar_integrals i hR
  dsimp only at hm
  simp_rw [sq_abs] at hm
  refine ⟨hq2, ?_, ?_⟩
  · rw [hqmean]
    have hh := hm.2.1
    change 0 ≤ (∫ ω, A ω ∂environmentLaw dfix) - (2 / Real.pi) * Real.log R ∧ _ at hh
    rw [show 1 + (∫ ω, A ω ∂environmentLaw dfix) - (1 + (2 / Real.pi) * Real.log R) =
      (∫ ω, A ω ∂environmentLaw dfix) - (2 / Real.pi) * Real.log R by ring]
    exact hh
  · have hM := hm.2.2
    change (∫ ω, A ω ^ 2 ∂environmentLaw dfix) ≤ _ at hM
    have hq_bound := integral_mono hq2 hdomi hdom
    have hDA : Integrable (fun ω => 2 + A ω ^ 2) (environmentLaw dfix) :=
      (integrable_const _).add hAint
    rw [integral_add hDA (hC.const_mul _),
      integral_add (integrable_const _) hAint, integral_const_mul, integral_const] at hq_bound
    simp at hq_bound
    linarith only [hq_bound, hCmean, hM]

end OrientedLines
