module
public import OrientedLines.Model.ShiftedLaplacianL2

/-! # Symmetric translation transition and its resolvent -/
@[expose] public section
open MeasureTheory Finset
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
noncomputable section
variable {dfix R : ℕ} [NeZero R]

/-- One step of the simple symmetric lattice walk acting by translations. -/
def shiftedSymmetricTransition : ShiftedEnvL2 dfix R →L[ℝ] ShiftedEnvL2 dfix R :=
  (1/6:ℝ) • ∑ c : Choice,(shiftedTransLp (spatialJump c)).toContinuousLinearMap

theorem shiftedSymmetricTransition_apply (f : ShiftedEnvL2 dfix R) :
    shiftedSymmetricTransition f=(1/6:ℝ) • ∑ c : Choice,shiftedTransLp (spatialJump c) f := by
  simp [shiftedSymmetricTransition]

theorem norm_shiftedSymmetricTransition_le : ‖(shiftedSymmetricTransition (dfix:=dfix) (R:=R))‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro f
  rw [shiftedSymmetricTransition_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/6),one_mul]
  calc
    _ ≤ (1/6:ℝ)*∑ c : Choice,‖shiftedTransLp (spatialJump c) f‖ :=
      mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by norm_num)
    _ = _ := by simp

theorem shiftedEnvH_eq_transition :
    (shiftedEnvH (dfix:=dfix) (R:=R))= (3:ℝ) • (ContinuousLinearMap.id ℝ (ShiftedEnvL2 dfix R)-shiftedSymmetricTransition) := by
  ext f : 1
  rw [shiftedEnvH_apply]
  simp only [smul_apply,sub_apply,ContinuousLinearMap.id_apply,
    shiftedSymmetricTransition_apply,Fintype.sum_prod_type,Fintype.sum_bool,spatialJump,sgn]
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ]
  simp [Axis]
  module

/-- Explicit translation average over all simple symmetric walks of length n. -/
theorem shiftedSymmetricTransition_pow_apply (n : ℕ) (f : ShiftedEnvL2 dfix R) :
    (shiftedSymmetricTransition ^ n : ShiftedEnvL2 dfix R →L[ℝ] ShiftedEnvL2 dfix R) f=
      (1/6:ℝ)^n • ∑ c : Fin n→Choice,shiftedTransLp (∑ k,spatialJump (c k)) f := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,ih,map_smul,map_sum,
      pow_succ]
    simp_rw [shiftedSymmetricTransition_apply]
    rw [← Finset.smul_sum,smul_smul]
    have he : (∑ a : Fin n→Choice,∑ b : Choice,
        shiftedTransLp (spatialJump b) (shiftedTransLp (∑ k,spatialJump (a k)) f)) =
        ∑ c : Fin (n+1)→Choice,shiftedTransLp (∑ k,spatialJump (c k)) f := by
      simp_rw [shiftedTransLp_comp]
      rw [Finset.sum_comm]
      rw [← Fintype.sum_prod_type (f := fun p : Choice × (Fin n→Choice) => shiftedTransLp ((∑ k,spatialJump (p.2 k))+spatialJump p.1) f)]
      apply Fintype.sum_equiv (Fin.consEquiv (fun _ : Fin (n+1)=>Choice)) _ _
      rintro ⟨b,a⟩
      simp only [Fin.consEquiv,Equiv.coe_fn_mk,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
      rw [add_comm]
    rw [he]

/-- Geometric series for the resolvent of the symmetric translation
generator, without the use of any unproved semigroup identity. -/
theorem shiftedEnvResolvent_eq_geometric {lam : ℝ} (hlam : 0<lam) (f : ShiftedEnvL2 dfix R) :
    shiftedEnvResolvent hlam f =
      (lam+3)⁻¹ • ∑' n : ℕ, ((3/(lam+3):ℝ)^n) •
        (shiftedSymmetricTransition ^ n : ShiftedEnvL2 dfix R →L[ℝ] ShiftedEnvL2 dfix R) f := by
  let P : ShiftedEnvL2 dfix R →L[ℝ] ShiftedEnvL2 dfix R := shiftedSymmetricTransition
  let q : ℝ := 3/(lam+3)
  let T : ShiftedEnvL2 dfix R →L[ℝ] ShiftedEnvL2 dfix R := q • P
  have hq0 : 0≤q := by dsimp [q]; positivity
  have hq1 : q<1 := by dsimp [q]; apply (div_lt_one (by positivity)).mpr; linarith
  have hT : ‖T‖<1 := by
    rw [show T=q • P from rfl,norm_smul,Real.norm_eq_abs,abs_of_nonneg hq0]
    exact (mul_le_of_le_one_right hq0 norm_shiftedSymmetricTransition_le).trans_lt hq1
  have hs : (1-T)*(∑' n : ℕ,T^n)=1 := by
    exact (summable_geometric_of_norm_lt_one hT).one_sub_mul_tsum_pow
  have heq : (lam • ContinuousLinearMap.id ℝ (ShiftedEnvL2 dfix R)+shiftedEnvH :
      ShiftedEnvL2 dfix R →L[ℝ] ShiftedEnvL2 dfix R)
      = (lam+3) • (1-T) := by
    rw [shiftedEnvH_eq_transition]
    dsimp [T,q,P]
    simp only [smul_sub,smul_smul]
    have h : (lam+3)*(3/(lam+3))=3 := by field_simp
    rw [h]
    change lam • (1 : ShiftedEnvL2 dfix R →L[ℝ] ShiftedEnvL2 dfix R)+
      ((3:ℝ) • 1-(3:ℝ) • shiftedSymmetricTransition) = _
    module
  have hv : (∑' n : ℕ,T^n) f=∑' n : ℕ,q^n • (P^n) f := by
    calc
      _ = ∑' n : ℕ,(T^n) f := (ContinuousLinearMap.apply ℝ (ShiftedEnvL2 dfix R) f).map_tsum (summable_geometric_of_norm_lt_one hT)
      _ = _ := by simp [T,smul_pow]
  apply (shiftedEnvResolventEquiv hlam).injective
  rw [show shiftedEnvResolvent hlam f=(shiftedEnvResolventEquiv hlam).symm f from rfl,
    ContinuousLinearEquiv.apply_symm_apply]
  change f=(lam • ContinuousLinearMap.id ℝ (ShiftedEnvL2 dfix R)+shiftedEnvH :
    ShiftedEnvL2 dfix R →L[ℝ] ShiftedEnvL2 dfix R) ((lam+3)⁻¹ • ∑' n : ℕ,q^n • (P^n) f)
  rw [← hv,heq,smul_apply,map_smul,smul_smul]
  have h : (lam+3)*(lam+3)⁻¹=1 := by field_simp
  rw [h,one_smul,← mul_apply_eq_comp,hs]
  rfl

end
end OrientedLines
