module

public import OrientedLines.Discrete.SlabGeometry
public import OrientedLines.Discrete.SlabNorm

/-! # Normalized operator bound and the coarse form. -/

@[expose] public section

namespace OrientedLines.Discrete.Box
open Finset Matrix
open scoped RealInnerProductSpace Matrix
variable {d : ℕ} (U : Box d)

/-- An operator norm bound on the normalized matrix gives precisely the
weighted quadratic form bound used for the good event. -/
theorem coarseForm_le_of_normalizedCoarseMatrix_norm_le (hU : 0<U.volume)
    {ν C : ℝ} (hν : 0<ν) (κ : Site d→Fin d→Fin d→ℝ)
    (s : Fin d→ℝ) (hs : ∀ i,0<s i)
    (hM : ‖(U.normalizedCoarseMatrix hU hν κ s).toEuclideanLin.toContinuousLinearMap‖≤C)
    (p q : Fin d→ℝ) :
    U.coarseForm (fun _ _=>ν) κ p q≤C*(∑ i,(s i*p i^2+(s i)⁻¹*q i^2)) := by
  classical
  let x : Fin d ⊕ Fin d→ℝ := Sum.elim (fun i=>Real.sqrt (s i)*p i)
    (fun i=>(Real.sqrt (s i))⁻¹*q i)
  let M := U.normalizedCoarseMatrix hU hν κ s
  let T := M.toEuclideanLin.toContinuousLinearMap
  let v : EuclideanSpace ℝ (Fin d ⊕ Fin d) := WithLp.toLp 2 x
  have hh := (real_inner_le_norm (T v) v).trans
    (mul_le_mul_of_nonneg_right (T.le_opNorm v) (norm_nonneg _))
  have he : ⟪T v,v⟫=x ⬝ᵥ (M *ᵥ x) := by rw [PiLp.inner_apply]; rfl
  rw [he,mul_assoc,←pow_two,EuclideanSpace.norm_sq_eq] at hh
  simp only [Real.norm_eq_abs,sq_abs] at hh
  have hx : (∑ j : Fin d ⊕ Fin d,(v j)^2)=∑ i,(s i*p i^2+(s i)⁻¹*q i^2) := by
    rw [Fintype.sum_sum_type,Finset.sum_add_distrib]
    dsimp [v,x]
    congr 1
    · apply Finset.sum_congr rfl
      intro i _
      rw [mul_pow,Real.sq_sqrt (hs i).le]
    · apply Finset.sum_congr rfl
      intro i _
      rw [mul_pow,inv_pow,Real.sq_sqrt (hs i).le]
  rw [hx] at hh
  have hA : normalizationWeight s*x=Sum.elim p q := by
    funext j
    rcases j with i|i <;> simp only [normalizationWeight,x,Pi.mul_apply,Sum.elim_inl,Sum.elim_inr] <;>
      field_simp [Real.sqrt_ne_zero'.mpr (hs i)]
  have hform : x ⬝ᵥ (M *ᵥ x)=U.coarseForm (fun _ _=>ν) κ p q := by
    have hd (v w : Fin d ⊕ Fin d→ℝ) : Matrix.diagonal v *ᵥ w=v*w := by
      funext j; exact Matrix.mulVec_diagonal v w j
    unfold M normalizedCoarseMatrix
    rw [←Matrix.mulVec_mulVec,←Matrix.mulVec_mulVec,hd,hd,hA]
    have hprod : x ⬝ᵥ (normalizationWeight s*(U.coarseMatrix hU (fun _ _=>hν) κ *ᵥ Sum.elim p q))=
      (normalizationWeight s*x) ⬝ᵥ (U.coarseMatrix hU (fun _ _=>hν) κ *ᵥ Sum.elim p q) := by
      unfold dotProduct
      exact Finset.sum_congr rfl fun i _=>by simp only [Pi.mul_apply]; ring
    rw [hprod,hA,U.dotProduct_coarseMatrix]
    rfl
  rw [hform] at hh
  exact hh.trans (mul_le_mul_of_nonneg_right hM (Finset.sum_nonneg fun i _=>
    add_nonneg (mul_nonneg (hs i).le (sq_nonneg _)) (mul_nonneg (inv_nonneg.mpr (hs i).le) (sq_nonneg _))))

end OrientedLines.Discrete.Box
