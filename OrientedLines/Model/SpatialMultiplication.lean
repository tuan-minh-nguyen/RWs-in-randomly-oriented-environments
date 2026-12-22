module
public import OrientedLines.Discrete.FiniteCellResponse
public import OrientedLines.Model.LineProfiles
public import OrientedLines.Analysis.DirectSumResponse

/-! # Multiplication by the spatial factors in the low-frequency expansion -/
@[expose] public section
open scoped RealInnerProductSpace
open Finset
namespace OrientedLines.Analysis

variable {E : Type*} [Fintype E]

noncomputable def spatialMultiplier (c : E→ℝ) : EuclideanSpace ℝ E →L[ℝ] EuclideanSpace ℝ E :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x=>WithLp.toLp 2 (fun e=>c e*x e)
      map_add' := by intro x y; ext e; simp [mul_add]
      map_smul' := by intro a x; ext e; simp [mul_left_comm] }

@[simp] theorem spatialMultiplier_apply (c : E→ℝ) (x : EuclideanSpace ℝ E) (e : E) :
    spatialMultiplier c x e=c e*x e := rfl

theorem norm_spatialMultiplier_le (c : E→ℝ) (hc : ∀ e,|c e|≤1) :
    ‖spatialMultiplier c‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [EuclideanSpace.real_norm_sq_eq,EuclideanSpace.real_norm_sq_eq]
  apply sum_le_sum
  intro e _
  simp only [spatialMultiplier_apply,mul_pow]
  have h : c e^2≤1 := by nlinarith only [hc e,abs_nonneg (c e),sq_abs (c e)]
  exact mul_le_of_le_one_left (sq_nonneg _) h

theorem spatialMultiplier_symmetric (c : E→ℝ) (x y : EuclideanSpace ℝ E) :
    ⟪spatialMultiplier c x,y⟫=⟪x,spatialMultiplier c y⟫ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  apply sum_congr rfl
  intro e _
  simp [mul_comm,mul_left_comm,mul_assoc]

/-- Each Taylor factor has absolute value at most one inside the cell. -/
theorem abs_spatialProfile_le_one {R : ℝ} (hR : 0<R) (x : Axis→ℝ)
    (hx : ∀ j, |x j|≤R) (a : Axis→ℕ) :
    |∏ j, (x j/R)^a j|≤1 := by
  rw [Finset.abs_prod]
  apply prod_le_one
  · intro j _; exact abs_nonneg _
  · intro j _
    rw [abs_pow,abs_div,abs_of_pos hR]
    exact pow_le_one₀ (div_nonneg (abs_nonneg _) hR.le) ((div_le_one hR).2 (hx j))

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Incorporation of two spatial multiplications into a normalized symmetric
quadratic response, by polarization. -/
noncomputable def spatialWeightedOp (A B D : H→L[ℝ] H) : H→L[ℝ] H :=
  (1/2:ℝ) • (A.comp (B.comp D)+D.comp (B.comp A))

theorem norm_spatialWeightedOp_le (A B D : H→L[ℝ] H)
    (hA : ‖A‖≤1) (hB : ‖B‖≤1) (hD : ‖D‖≤1) :
    ‖spatialWeightedOp A B D‖≤1 := by
  have h (P Q : H→L[ℝ] H) (hP : ‖P‖≤1) (hQ : ‖Q‖≤1) : ‖P.comp Q‖≤1 :=
    (P.opNorm_comp_le Q).trans (mul_le_one₀ hP (norm_nonneg _) hQ)
  unfold spatialWeightedOp
  rw [norm_smul]
  norm_num only [Real.norm_eq_abs,abs_of_nonneg (show (0:ℝ)≤1/2 by norm_num)]
  have h1 := h A (B.comp D) hA (h B D hB hD)
  have h2 := h D (B.comp A) hD (h B A hB hA)
  linarith only [norm_add_le (A.comp (B.comp D)) (D.comp (B.comp A)),h1,h2]

theorem spatialWeightedOp_symmetric (A B D : H→L[ℝ] H)
    (hA : ∀ x y,⟪A x,y⟫=⟪x,A y⟫) (hB : ∀ x y,⟪B x,y⟫=⟪x,B y⟫)
    (hD : ∀ x y,⟪D x,y⟫=⟪x,D y⟫) (x y : H) :
    ⟪spatialWeightedOp A B D x,y⟫=⟪x,spatialWeightedOp A B D y⟫ := by
  simp only [spatialWeightedOp,smul_apply,add_apply,
    ContinuousLinearMap.comp_apply,real_inner_smul_left,real_inner_smul_right,inner_add_left,inner_add_right]
  rw [hA,hB,hD]
  rw [hD,hB,hA]
  ring

theorem spatialWeightedOp_quadratic (A B D : H→L[ℝ] H)
    (hA : ∀ x y,⟪A x,y⟫=⟪x,A y⟫) (hB : ∀ x y,⟪B x,y⟫=⟪x,B y⟫)
    (hD : ∀ x y,⟪D x,y⟫=⟪x,D y⟫) (x : H) :
    ⟪spatialWeightedOp A B D x,x⟫=⟪B (D x),A x⟫ := by
  simp only [spatialWeightedOp,smul_apply,add_apply,
    ContinuousLinearMap.comp_apply,real_inner_smul_left,inner_add_left]
  rw [hA,hD,hB]
  rw [real_inner_comm (B (A x)) (D x)]
  ring

/-- The product of the spatial factors in a quadratic form does not enlarge the
operator bound in Propositions 3.1 and 3.3. -/
theorem exists_spatialWeightedQuadratic (B : EuclideanSpace ℝ E→L[ℝ] EuclideanSpace ℝ E)
    (hB : ‖B‖≤1) (hs : ∀ x y,⟪B x,y⟫=⟪x,B y⟫)
    (c d : E→ℝ) (hc : ∀ e,|c e|≤1) (hd : ∀ e,|d e|≤1) :
    ∃ C : EuclideanSpace ℝ E→L[ℝ] EuclideanSpace ℝ E,‖C‖≤1 ∧
      (∀ x y,⟪C x,y⟫=⟪x,C y⟫) ∧
      ∀ x, ⟪C x,x⟫=⟪B (spatialMultiplier d x),spatialMultiplier c x⟫ :=
  ⟨spatialWeightedOp (spatialMultiplier c) B (spatialMultiplier d),
    norm_spatialWeightedOp_le _ _ _ (norm_spatialMultiplier_le c hc) hB (norm_spatialMultiplier_le d hd),
    spatialWeightedOp_symmetric _ _ _ (spatialMultiplier_symmetric c) hs (spatialMultiplier_symmetric d),
    spatialWeightedOp_quadratic _ _ _ (spatialMultiplier_symmetric c) hs (spatialMultiplier_symmetric d)⟩

end OrientedLines.Analysis
