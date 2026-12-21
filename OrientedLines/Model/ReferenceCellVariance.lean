module

public import OrientedLines.Model.ReferenceEnergyError
public import OrientedLines.Model.ReferenceCellBoundary

/-! # The missing plaquettes at the boundary of a cell in Lemma 4.6 -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

local notation "μ" => environmentLaw dfix

theorem IsLineForm.affine_product {f g : Environment dfix → ℝ} (hf : IsLineForm f)
    (hg : IsLineForm g) (c : ℝ) :
    MemLp (fun ω => f ω * (c+g ω)) 2 μ ∧
    (∫ ω, (f ω * (c+g ω))^2 ∂μ) ≤ 6 * (∫ ω, (f ω)^2 ∂μ) * (∫ ω, (c+g ω)^2 ∂μ) := by
  constructor
  · simp_rw [mul_add]
    exact (hf.memLp_two.mul_const c).add (hf.product hg).1
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  have h₁ : (fun ω => (f ω)^2) =ᵐ[μ] fun ω => (lineField dfix a ω)^2 := ha.pow_const 2
  have h₂ : (fun ω => (c+g ω)^2) =ᵐ[μ] fun ω => (c+lineField dfix b ω)^2 :=
    hb.mono fun _ h => congrArg (fun t => (c+t)^2) h
  have h₃ : (fun ω => (f ω * (c+g ω))^2) =ᵐ[μ]
      fun ω => (lineField dfix a ω)^2 * (c+lineField dfix b ω)^2 := by
    filter_upwards [h₁,h₂] with ω h₄ h₅
    rw [mul_pow,h₄,h₅]
  rw [integral_congr_ae h₁,integral_congr_ae h₂,integral_congr_ae h₃]
  exact integral_lineField_sq_mul_affine_sq_le a b c

variable (Q : Box 3)

private theorem boundary_factor_moment (m : StreamMultipliers dfix (2*Real.pi))
    (x y : Lattice) (i j : Axis) :
    (∫ ω, (Q.streamBoundaryFactor x y i j * multiplierPlaquette m ω y i j)^2 ∂μ) ≤
      ‖streamLineCoeffs m y i j‖^2 := by
  have he : (∫ ω, (multiplierPlaquette m ω y i j)^2 ∂μ) = ‖streamLineCoeffs m y i j‖^2 := by
    rw [← integral_lineField_sq_eq]
    exact integral_congr_ae ((ae_lineField_streamLineCoeffs m y i j).symm.pow_const (2:ℕ))
  simp_rw [mul_pow,integral_const_mul,he]
  apply mul_le_of_le_one_left (sq_nonneg _)
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) (Q.streamBoundaryFactor_abs_le x y i j)

variable (d : ℕ) (hs : 0 < S) (hν : 0 < ν) (l n : ℕ) (p q : Axis → ℝ)

/-- The full-lattice and finite-cell streams are applied to exactly the
same stationary gradient F⁰. -/
noncomputable def referenceCellDifference (ω : Environment d) (x : Lattice) (i : Axis) : ℝ :=
  let F := (dyadicReferencePair d l (l+n) hs hν p q ω).1
  let κ := multiplierPlaquette (referenceStream d hs hν l n) ω
  (Real.sqrt (lineWeights d S ν i))⁻¹ * (streamFull κ F x i - Q.streamOp κ F x i)

private theorem stationary_gradient_entry (z : Lattice) (j : Axis) :
    let F := fun ω => (dyadicReferencePair d l (l+n) hs hν p q ω).1
    lineWeights d S ν j * (∫ ω, (F ω z j)^2 ∂environmentLaw d) =
      p j^2 + lineWeights d S ν j * ‖gradientLp j (dyadicReferenceCorrector d hs hν l n q)‖^2 := by
  intro F
  have h : IsLineForm (fun ω => grad (stationaryField (dyadicReferenceCorrector d hs hν l n q) ω) z j) :=
    isLineForm_referenceGrad d hs hν q _ _ z j
  rw [← stationary_gradient_sq _ z j]
  exact reference_gradient_square (lineWeights_pos d hs hν j) (p j) h

private theorem boundary_product_le (hd : d = 2 ∨ d = 3)
    (x y z : Lattice) (i j : Axis) :
    let m := referenceStream d hs hν l n
    let F := fun ω => (dyadicReferencePair d l (l+n) hs hν p q ω).1
    let a := lineWeights d S ν
    let K := fun ω => Q.streamBoundaryFactor x y i j * multiplierPlaquette m ω y i j
    let V := Real.pi^2 * meanStepB d S ν n
    MemLp (fun ω => K ω * F ω z j) 2 (environmentLaw d) ∧
      (∫ ω, (K ω * F ω z j)^2 ∂environmentLaw d) ≤
        6 * V * a i * (p j^2 + a j * ‖gradientLp j (dyadicReferenceCorrector d hs hν l n q)‖^2) := by
  intro m F a K V
  have hK : IsLineForm K := (isLineForm_multiplierPlaquette m y i j).const_mul _
  have hf : IsLineForm (fun ω => grad (stationaryField (dyadicReferenceCorrector d hs hν l n q) ω) z j) :=
    isLineForm_referenceGrad d hs hν q _ _ z j
  obtain ⟨h₁,h₂⟩ := hK.affine_product hf (referenceGradientData d S ν p j)
  refine ⟨h₁,h₂.trans ?_⟩
  have ha := lineWeights_pos d hs hν
  have h₃ : (∫ ω, (K ω)^2 ∂environmentLaw d) ≤ V*(a i*a j) :=
    (boundary_factor_moment Q m x y i j).trans
      ((div_le_iff₀ (mul_pos (ha i) (ha j))).mp (reference_stream_coefficient_le d hs hν l n hd y i j))
  rw [← stationary_gradient_entry d hs hν l n p q z j]
  change 6 * _ * (∫ ω, (F ω z j)^2 ∂environmentLaw d) ≤ _
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h₃ (by norm_num : (0:ℝ) ≤ 6))
    (integral_nonneg fun ω => sq_nonneg (F ω z j))).trans_eq (by unfold a F; ring)


theorem reference_cell_edge_estimate (hd : d = 2 ∨ d = 3) (x : Lattice) (i : Axis) :
    let D := fun ω => referenceCellDifference Q d hs hν l n p q ω x i
    MemLp D 2 (environmentLaw d) ∧
      (∫ ω, (D ω)^2 ∂environmentLaw d) ≤ 18 * (Real.pi^2 * meanStepB d S ν n) *
        ((∑ j, p j^2) + referenceGradEnergy d hs hν l n q) := by
  intro D
  let m := referenceStream d hs hν l n
  let a := lineWeights d S ν
  let V := Real.pi^2 * meanStepB d S ν n
  let F := fun ω => (dyadicReferencePair d l (l+n) hs hν p q ω).1
  let K := fun ω y k j => Q.streamBoundaryFactor x y k j * multiplierPlaquette m ω y k j
  let A := fun j => 6*V*a i*(p j^2+a j*‖gradientLp j (dyadicReferenceCorrector d hs hν l n q)‖^2)
  have he : D = fun ω => (Real.sqrt (a i))⁻¹ * streamFull (K ω) (F ω) x i := by
    funext ω
    exact congrArg ((Real.sqrt (a i))⁻¹ * ·)
      (Q.streamFull_sub_streamOp (multiplierPlaquette m ω) (multiplierPlaquette_antisymm m ω) (F ω) x i)
  obtain ⟨h₁,h₂⟩ := streamFull_sq_le_of_products K F x i A
    (fun y z j => boundary_product_le Q d hs hν l n p q hd x y z i j)
  rw [he]
  refine ⟨h₁.const_mul _,?_⟩
  have ha : 0 < a i := lineWeights_pos d hs hν i
  simp_rw [mul_pow,inv_pow,Real.sq_sqrt ha.le,integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ (a i)⁻¹)).trans_eq ?_
  unfold A referenceGradEnergy
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  apply mul_left_cancel₀ ha.ne'
  rw [← mul_assoc,mul_inv_cancel₀ ha.ne',one_mul]
  unfold V a
  ring

end OrientedLines
