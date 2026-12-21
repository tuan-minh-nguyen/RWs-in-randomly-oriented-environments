module

public import OrientedLines.Model.ShortMean
public import OrientedLines.Model.DyadicGauge

/-! # The normalized mean matrix and the reference matrix of Lemma 4.6 -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

variable {b e : ℝ}

/-- The expected matrix N on the cube with side 2^l. The Fourier parameter
and normalization are independent of the side length. -/
noncomputable def dyadicMeanMatrix (l : ℕ) (hν : 0 < ν)
    (m : StreamMultipliers dfix (2*Real.pi)) (a : Axis → ℝ) :
    Matrix (Axis ⊕ Axis) (Axis ⊕ Axis) ℝ :=
  fun i j => ∫ ω, (dyadicBox l).normalizedCoarseMatrix (dyadicBox_pos l) hν
    (multiplierPlaquette m ω) a i j ∂environmentLaw dfix

theorem dyadicMeanMatrix_isSymm (l : ℕ) (hν : 0 < ν)
    (m : StreamMultipliers dfix (2*Real.pi)) (a : Axis → ℝ) :
    (dyadicMeanMatrix l hν m a).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall fun ω => ?_
  dsimp only
  rw [normalizedCoarseMatrix_apply_eq_coarseBil_basis,
    normalizedCoarseMatrix_apply_eq_coarseBil_basis,Box.coarseBil_comm]

theorem dot_dyadicMeanMatrix (l : ℕ) (hν : 0 < ν)
    (m : StreamMultipliers dfix (2*Real.pi)) (a : Axis → ℝ) (x : Axis ⊕ Axis → ℝ) :
    x ⬝ᵥ (dyadicMeanMatrix l hν m a *ᵥ x) = dyadicEnergy l hν m a x :=
  dot_expected_normalizedCoarseMatrix (dyadicBox l) (dyadicBox_pos l) hν m a x

/-- B₀ has reciprocal flux entries and leaves the unoriented direction unchanged. -/
noncomputable def referenceMatrix (dfix : ℕ) (b : ℝ) : Matrix (Axis ⊕ Axis) (Axis ⊕ Axis) ℝ :=
  let w := lineWeights dfix (1+b) 1
  Matrix.diagonal (Sum.elim w (fun i => (w i)⁻¹))

theorem reference_weight_bounds (dfix : ℕ) (hb : 0 ≤ b) (i : Axis) :
    1 ≤ lineWeights dfix (1+b) 1 i ∧ lineWeights dfix (1+b) 1 i ≤ 1+b := by
  unfold lineWeights
  split <;> constructor <;> linarith

theorem dot_referenceMatrix (dfix : ℕ) (b : ℝ) (p q : Axis → ℝ) :
    let w := lineWeights dfix (1+b) 1
    Sum.elim p q ⬝ᵥ (referenceMatrix dfix b *ᵥ Sum.elim p q) =
      (∑ i, w i*(p i)^2) + ∑ i, (w i)⁻¹*(q i)^2 := by
  intro w
  unfold referenceMatrix
  rw [dotProduct,Fintype.sum_sum_type]
  simp only [Matrix.mulVec_diagonal,Sum.elim_inl,Sum.elim_inr]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro i _ <;> unfold w <;> ring

/-- The one-sided inequality at the end of Step 5 of Lemma 4.6. -/
def ReferenceUpper (l : ℕ) (hν : 0 < ν)
    (m : StreamMultipliers dfix (2*Real.pi)) (a : Axis → ℝ) (b e : ℝ) : Prop :=
  ∀ x : Axis ⊕ Axis → ℝ, dyadicEnergy l hν m a x ≤
    x ⬝ᵥ (referenceMatrix dfix b *ᵥ x) + e*(∑ i, x i^2)

variable {l : ℕ} {hν : 0 < ν} {m : StreamMultipliers dfix (2*Real.pi)} {a u : Axis → ℝ}

theorem referenceUpper_of_norm
    (h : ‖(dyadicMeanMatrix l hν m a-referenceMatrix dfix b).toEuclideanLin.toContinuousLinearMap‖ ≤ e) :
    ReferenceUpper l hν m a b e := by
  intro x
  have hh := dotProduct_le_of_matrix_opNorm _ e h x
  rw [Matrix.sub_mulVec,dotProduct_sub,dot_dyadicMeanMatrix] at hh
  linarith only [hh]

theorem ReferenceUpper.entries (h : ReferenceUpper l hν m a b e)
    (ha : ∀ i, 0 < a i) (hc : (dyadicBox l).CanonicalMean (dyadicBox_pos l) hν m u)
    (i : Axis) :
    let w := lineWeights dfix (1+b) 1 i
    gradientEntry l hν m a i ≤ w+e ∧ a i/u i ≤ w⁻¹+e ∧ u i/a i ≤ w+e := by
  intro w
  let p := (Pi.single i 1 : Axis → ℝ)
  have h₁ := h (Sum.elim p 0)
  have h₂ := h (Sum.elim 0 p)
  rw [dyadicEnergy_single l hν m a ha hc i,dot_referenceMatrix] at h₁
  rw [dyadicEnergy_flux l hν m a ha hc i,dot_referenceMatrix] at h₂
  simp [p,Pi.single_apply] at h₁ h₂
  exact ⟨h₁,h₂,(gradientEntry_lower l hν m a ha hc i).trans h₁⟩

private theorem reference_ratio_lower {x y w : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hw : 0 < w) (hw' : w ≤ 2) (he : 0 ≤ e) (hu : x/y ≤ w⁻¹+e) :
    w-4*e ≤ y/x := by
  have h1 : 2*w ≤ y/x+w^2*(x/y) := by
    field_simp
    nlinarith only [sq_nonneg (y-w*x)]
  have h2 := mul_le_mul_of_nonneg_left hu (sq_nonneg w)
  rw [mul_add,show w^2*w⁻¹ = w by field_simp] at h2
  have h3 : w^2 ≤ 4 := by nlinarith
  linarith only [h1,h2,mul_le_mul_of_nonneg_right h3 he]

theorem ReferenceUpper.ratio_bounds (h : ReferenceUpper l hν m a b e)
    (ha : ∀ i, 0 < a i) (hu : ∀ i, 0 < u i)
    (hc : (dyadicBox l).CanonicalMean (dyadicBox_pos l) hν m u)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (he : 0 ≤ e) (i : Axis) :
    let w := lineWeights dfix (1+b) 1 i
    w-4*e ≤ u i/a i ∧ w⁻¹-4*e ≤ a i/u i := by
  intro w
  obtain ⟨hw,hw'⟩ := reference_weight_bounds dfix hb i
  obtain ⟨_,h₁,h₂⟩ := h.entries ha hc i
  have hw₀ : 0 < w := zero_lt_one.trans_le hw
  have hw₂ : w ≤ 2 := hw'.trans (by linarith)
  exact ⟨reference_ratio_lower (ha i) (hu i) hw₀ hw₂ he h₁,
    reference_ratio_lower (hu i) (ha i) (inv_pos.mpr hw₀)
      ((inv_le_one_of_one_le₀ hw).trans (by norm_num)) he (by rw [inv_inv]; exact h₂)⟩


theorem ReferenceUpper.lower (h : ReferenceUpper l hν m a b e)
    (ha : ∀ i, 0 < a i) (hu : ∀ i, 0 < u i)
    (hc : (dyadicBox l).CanonicalMean (dyadicBox_pos l) hν m u)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (he : 0 ≤ e) (x : Axis ⊕ Axis → ℝ) :
    x ⬝ᵥ (referenceMatrix dfix b *ᵥ x)-4*e*(∑ i,x i^2) ≤ dyadicEnergy l hν m a x := by
  let p := fun i => x (Sum.inl i)
  let q := fun i => x (Sum.inr i)
  have hx : x = Sum.elim p q := by funext i; cases i <;> rfl
  rw [hx,dot_referenceMatrix,dyadicEnergy_split l hν m a ha hc,Fintype.sum_sum_type]
  simp only [Sum.elim_inl,Sum.elim_inr,mul_add,Finset.mul_sum]
  rw [add_sub_add_comm,← Finset.sum_sub_distrib,← Finset.sum_sub_distrib]
  refine add_le_add (le_trans ?_ (hc.2 (fun i => p i/Real.sqrt (a i)))) ?_
  · apply Finset.sum_le_sum
    intro i _
    rw [← sub_mul,div_pow,Real.sq_sqrt (ha i).le,← mul_div_assoc,mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right (h.ratio_bounds ha hu hc hb hb' he i).1 (sq_nonneg _)
  · apply Finset.sum_le_sum
    intro i _
    rw [← sub_mul]
    exact mul_le_mul_of_nonneg_right (h.ratio_bounds ha hu hc hb hb' he i).2 (sq_nonneg _)

/-- The lower bound follows from the canonical flux block and the
gradient lower bound. It is enough to construct the upper trial estimate. -/
theorem ReferenceUpper.norm_le (h : ReferenceUpper l hν m a b e)
    (ha : ∀ i, 0 < a i) (hu : ∀ i, 0 < u i)
    (hc : (dyadicBox l).CanonicalMean (dyadicBox_pos l) hν m u)
    (hb : 0 ≤ b) (hb' : b ≤ 1) (he : 0 ≤ e) :
    ‖(dyadicMeanMatrix l hν m a-referenceMatrix dfix b).toEuclideanLin.toContinuousLinearMap‖ ≤
      4*e := by
  have hs : (referenceMatrix dfix b).IsSymm := Matrix.isSymm_diagonal _
  apply matrix_opNorm_le_of_quadratic _ ((dyadicMeanMatrix_isSymm _ _ _ _).sub hs) _ (by positivity)
  intro x
  rw [Matrix.sub_mulVec,dotProduct_sub,dot_dyadicMeanMatrix]
  have h₁ := h.lower ha hu hc hb hb' he x
  have h₂ := h x
  have hx : 0 ≤ ∑ i, (x i)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  exact abs_le.mpr ⟨by linarith only [h₁],by linarith only [h₂,mul_nonneg he hx]⟩

theorem referenceUpper_of_identity (hb : 0 ≤ b)
    (h : ∀ x, dyadicEnergy l hν m a x ≤ (1+e)*(∑ i,x i^2)) :
    ReferenceUpper l hν m a b (e+b) := by
  intro x
  let p := fun i => x (Sum.inl i)
  let q := fun i => x (Sum.inr i)
  let w := lineWeights dfix (1+b) 1
  have hx : x = Sum.elim p q := by funext i; cases i <;> rfl
  apply (h x).trans
  have h1 : (1-b)*(∑ i, x i^2) ≤ x ⬝ᵥ (referenceMatrix dfix b *ᵥ x) := by
    rw [hx,dot_referenceMatrix,Fintype.sum_sum_type,mul_add,Finset.mul_sum,Finset.mul_sum]
    refine add_le_add (Finset.sum_le_sum ?_) (Finset.sum_le_sum ?_)
    · intro i _
      exact mul_le_mul_of_nonneg_right ((sub_le_self 1 hb).trans
        (reference_weight_bounds dfix hb i).1) (sq_nonneg _)
    · intro i _
      obtain ⟨hw,hw'⟩ := reference_weight_bounds dfix hb i
      have hw₀ : 0 < w i := zero_lt_one.trans_le hw
      have hw₁ : 1-b ≤ (w i)⁻¹ := by
        rw [inv_eq_one_div,le_div_iff₀ hw₀]
        change w i ≤ 1+b at hw'
        change 1 ≤ w i at hw
        nlinarith
      exact mul_le_mul_of_nonneg_right hw₁ (sq_nonneg _)
  linarith only [h1]

end OrientedLines
