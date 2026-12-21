module

public import OrientedLines.Model.MeanFine
/-! # The normalized canonical mean matrix -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped RealInnerProductSpace ENNReal NNReal Topology
namespace OrientedLines.Analysis
variable {I : Type*} [Fintype I] [DecidableEq I]

theorem dotProduct_trace_bound (A : Matrix I I ℝ) (hA : ∀ i j,A i j=A j i)
    (hpos : ∀ x,0≤x ⬝ᵥ (A *ᵥ x)) (x : I→ℝ) :
    x ⬝ᵥ (A *ᵥ x)≤A.trace*(∑ i,x i^2) := by
  let B := Matrix.toBilin' A
  have hB (v w : I→ℝ) : B v w=B w v := by
    simp only [B,Matrix.toBilin'_apply]
    rw [Finset.sum_comm]
    congr 1
    funext i
    apply Finset.sum_congr rfl
    intro j _
    rw [hA j i]
    ring
  have hBn (v : I→ℝ) : 0≤B v v := by dsimp only [B]; rw [Matrix.toBilin'_apply']; exact hpos _
  let z := B x x
  have hdiag (i : I) : 0≤A i i := by
    have h := hBn (Pi.single i 1)
    simpa [B] using h
  let f := fun i=>x i^2
  let g := fun i=>A i i*z
  let r := fun i=>x i*B (Pi.single i 1) x
  have hr (i : I) : r i^2≤f i*g i := by
    have h := sq_apply_le hB hBn (Pi.single i 1) x
    simp only [B,Matrix.toBilin'_single] at h
    change (x i*B (Pi.single i 1) x)^2≤x i^2*(A i i*z)
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)
  have h := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (fun i _=>sq_nonneg (x i)) (fun i _=>mul_nonneg (hdiag i) (hBn x)) (fun i _=>hr i)
  change (∑ i,r i)^2≤(∑ i,f i)*(∑ i,g i) at h
  have he : ∑ i,r i=z := by
    dsimp only [r,z,B]
    rw [Matrix.toBilin'_apply']
    simp only [Matrix.toBilin'_apply',dotProduct,Pi.single_apply]
    simp [Matrix.mulVec]
  have hg : (∑ i,g i)=A.trace*z := by rw [show (∑ i,g i)=∑ i,A i i*z from rfl,←Finset.sum_mul]; rfl
  rw [he,hg] at h
  rw [←Matrix.toBilin'_apply']
  change z≤A.trace*(∑ i,x i^2)
  have hz : 0≤z := hBn x
  by_cases hz' : z=0
  · rw [hz']; exact mul_nonneg (Finset.sum_nonneg fun i _=>hdiag i) (Finset.sum_nonneg fun _ _=>sq_nonneg _)
  · apply le_of_mul_le_mul_right _ (lt_of_le_of_ne hz (Ne.symm hz'))
    nlinarith only [h]

end OrientedLines.Analysis

namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 1500000 in
/-- The normalized canonical mean differs from the identity by a positive
semidefinite matrix of trace δ. In particular its operator norm is at most
1+δ, and its entries are uniformly bounded when δ≤1. -/
theorem normalized_mean_matrix_bounds (U : Box 3) (hU : 0<U.volume) {ν : ℝ} (hν : 0<ν)
    (m : StreamMultipliers dfix (2*Real.pi)) (s : Axis→ℝ) (hs : ∀ i,0<s i)
    (hcanon : ∀ P Q : Datum 3,U.meanCoarseBil (environmentLaw dfix) hU (fun _ _=>hν) (multiplierPlaquette m) P Q=
      U.meanCoarseBil (environmentLaw dfix) hU (fun _ _=>hν) (multiplierPlaquette m) (P.1,0) (Q.1,0)+∑ i,(s i)⁻¹*(P.2 i*Q.2 i))
    (hlower : ∀ p : Axis→ℝ,(∑ i,s i*(p i)^2)≤U.meanCoarseBil (environmentLaw dfix) hU (fun _ _=>hν) (multiplierPlaquette m) (p,0) (p,0)) :
    let μ := environmentLaw dfix
    let N : Matrix (Axis⊕Axis) (Axis⊕Axis) ℝ := fun i j=>∫ ω,U.normalizedCoarseMatrix hU hν (multiplierPlaquette m ω) s i j ∂μ
    let B : Matrix Axis Axis ℝ := Matrix.of fun i j=>U.meanCoarseBil μ hU (fun _ _=>hν) (multiplierPlaquette m)
      (Pi.single i 1,0) (Pi.single j 1,0)
    let Δ := Matrix.diagonal fun i=>(Real.sqrt (s i))⁻¹
    let δ := (Δ*B*Δ-1).trace
    0≤δ ∧
    (∀ x : Axis⊕Axis→ℝ, (∑ i,x i^2)≤x ⬝ᵥ (N *ᵥ x) ∧ x ⬝ᵥ (N *ᵥ x)≤(1+δ)*(∑ i,x i^2)) ∧
    (∀ i j,|N i j|≤1+δ) := by
  dsimp only
  let μ := environmentLaw dfix
  let N : Matrix (Axis⊕Axis) (Axis⊕Axis) ℝ := fun i j=>∫ ω,U.normalizedCoarseMatrix hU hν (multiplierPlaquette m ω) s i j ∂μ
  let B : Matrix Axis Axis ℝ := Matrix.of fun i j=>U.meanCoarseBil μ hU (fun _ _=>hν) (multiplierPlaquette m)
    (Pi.single i 1,0) (Pi.single j 1,0)
  let Δ := Matrix.diagonal fun i=>(Real.sqrt (s i))⁻¹
  let δ := (Δ*B*Δ-1).trace
  have hSym (i j : Axis⊕Axis) : N i j=N j i := by
    change (∫ ω,U.normalizedCoarseMatrix hU hν (multiplierPlaquette m ω) s i j ∂μ)=_
    apply integral_congr_ae
    exact Eventually.of_forall fun ω=>by
      dsimp only
      rw [normalizedCoarseMatrix_apply_eq_coarseBil_basis,normalizedCoarseMatrix_apply_eq_coarseBil_basis,U.coarseBil_comm]
  have hN (x : Axis⊕Axis→ℝ) :
      x ⬝ᵥ (N *ᵥ x)=U.meanCoarseBil μ hU (fun _ _=>hν) (multiplierPlaquette m)
        (datumEquiv 3 (Box.normalizationWeight s*x)) (datumEquiv 3 (Box.normalizationWeight s*x)) := by
    rw [dot_expected_normalizedCoarseMatrix U hU hν m s x]
    simp_rw [Box.dot_normalizedCoarseMatrix_eq_coarseForm,U.coarseForm_eq_coarseBil hU (fun _ _=>hν)]
    rfl
  have hsplit (p q : Axis→ℝ) : Sum.elim p q ⬝ᵥ (N *ᵥ Sum.elim p q)=
    U.meanCoarseBil μ hU (fun _ _=>hν) (multiplierPlaquette m) (fun i=>p i/Real.sqrt (s i),0)
      (fun i=>p i/Real.sqrt (s i),0)+∑ i,q i^2 := by
    rw [hN,normalizedDatum_eq,hcanon]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    rw [show (s i)⁻¹*(Real.sqrt (s i)*q i*(Real.sqrt (s i)*q i))=(s i)⁻¹*((Real.sqrt (s i))^2*q i^2) by ring,
      Real.sq_sqrt (hs i).le,←mul_assoc,inv_mul_cancel₀ (hs i).ne',one_mul]
  have hlow (x : Axis⊕Axis→ℝ) : (∑ i,x i^2)≤x ⬝ᵥ (N *ᵥ x) := by
    let p := fun i=>x (Sum.inl i)
    let q := fun i=>x (Sum.inr i)
    have he : x=Sum.elim p q := by funext i; cases i <;> rfl
    rw [he,hsplit,Fintype.sum_sum_type]
    simp only [Sum.elim_inl,Sum.elim_inr]
    have h := hlower (fun i=>p i/Real.sqrt (s i))
    have hh (i : Axis) : s i*(p i/Real.sqrt (s i))^2=p i^2 := by
      rw [div_pow,Real.sq_sqrt (hs i).le]
      field_simp [(hs i).ne']
    simp_rw [hh] at h
    linarith only [h]
  have hentry (i : Axis⊕Axis) : N i i=Pi.single i (1:ℝ) ⬝ᵥ (N *ᵥ Pi.single i 1) := by
    rw [←Matrix.toBilin'_apply',Matrix.toBilin'_single]
  have htrace : (N-1).trace=δ := by
    rw [Matrix.trace_sub]
    change (∑ i,N i i)-(1:Matrix (Axis⊕Axis) (Axis⊕Axis) ℝ).trace=δ
    rw [Fintype.sum_sum_type]
    have h1 (i : Axis) : Pi.single (Sum.inl i : Axis⊕Axis) (1:ℝ)=Sum.elim (Pi.single i 1) (0:Axis→ℝ) := by
      funext j; cases j <;> simp [Pi.single_apply]
    have h2 (i : Axis) : Pi.single (Sum.inr i : Axis⊕Axis) (1:ℝ)=Sum.elim (0:Axis→ℝ) (Pi.single i 1) := by
      funext j; cases j <;> simp [Pi.single_apply]
    have hg (i : Axis) : N (Sum.inl i) (Sum.inl i)=(Δ*B*Δ) i i := by
      rw [hentry,h1,hsplit]
      simp only [Pi.zero_apply,zero_pow (by norm_num : 2≠0),sum_const_zero,add_zero]
      have hp : ((fun j : Axis=>(Pi.single i (1:ℝ) : Axis→ℝ) j/Real.sqrt (s j)),(0 : Axis→ℝ))=
          (Real.sqrt (s i))⁻¹ • ((Pi.single i 1,0):Datum 3) := by
        ext j <;> by_cases hij : j=i <;> simp [hij,div_eq_mul_inv]
      rw [hp,U.meanCoarseBil_smul_left,U.meanCoarseBil_smul_right]
      simp only [Δ,B,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.of_apply]
      ring
    have hf (i : Axis) : N (Sum.inr i) (Sum.inr i)=1 := by
      rw [hentry,h2,hsplit]
      simp only [Pi.zero_apply,zero_div]
      have hzero : (fun i : Axis=>0:Axis→ℝ)=0 := rfl
      rw [hzero,show ((0:Axis→ℝ),(0:Axis→ℝ))=(0:Datum 3) by rfl]
      change U.meanCoarseBil μ hU (fun _ _=>hν) (multiplierPlaquette m) 0 0+(∑ j,(Pi.single i 1 j)^2)=1
      have hz : U.meanCoarseBil μ hU (fun _ _=>hν) (multiplierPlaquette m) 0 0=0 := by
        rw [←zero_smul ℝ (0:Datum 3),U.meanCoarseBil_smul_left,zero_mul]
      rw [hz,zero_add]
      simp [Pi.single_apply]
    simp_rw [hg,hf]
    rw [Matrix.trace_one]
    dsimp only [δ]
    rw [Matrix.trace_sub,Matrix.trace_one]
    simp [Matrix.trace]; ring
  have hdiff (x : Axis⊕Axis→ℝ) : x ⬝ᵥ ((N-1) *ᵥ x)=x ⬝ᵥ (N *ᵥ x)-(∑ i,x i^2) := by
    rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub]
    congr 1
    simp [dotProduct,pow_two]
  have hpos (x : Axis⊕Axis→ℝ) : 0≤x ⬝ᵥ ((N-1) *ᵥ x) := by rw [hdiff]; linarith [hlow x]
  have hδ : 0≤δ := by
    rw [←htrace]
    apply Finset.sum_nonneg
    intro i _
    have h := hpos (Pi.single i 1)
    rwa [←Matrix.toBilin'_apply',Matrix.toBilin'_single] at h
  have hupper (x : Axis⊕Axis→ℝ) : x ⬝ᵥ (N *ᵥ x)≤(1+δ)*(∑ i,x i^2) := by
    have h := dotProduct_trace_bound (N-1) (fun i j=>by simp only [Matrix.sub_apply]; rw [hSym i j,Matrix.one_apply,Matrix.one_apply]; by_cases hij : i=j <;> simp [hij,eq_comm]) hpos x
    rw [htrace,hdiff] at h
    linarith only [h]
  refine ⟨hδ,fun x=>⟨hlow x,hupper x⟩,?_⟩
  intro i j
  have hnn (x : Axis⊕Axis→ℝ) : 0≤Matrix.toBilin' N x x := by
    rw [Matrix.toBilin'_apply']
    exact (Finset.sum_nonneg (fun _ _=>sq_nonneg _)).trans (hlow x)
  have hsymm (v w : Axis⊕Axis→ℝ) : Matrix.toBilin' N v w=Matrix.toBilin' N w v := by
    simp only [Matrix.toBilin'_apply]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hSym j i]; ring
  have hh := sq_apply_le hsymm hnn (Pi.single i 1) (Pi.single j 1)
  simp only [Matrix.toBilin'_single] at hh
  have hb (i : Axis⊕Axis) : N i i≤1+δ := by
    have h := hupper (Pi.single i 1)
    rw [←Matrix.toBilin'_apply',Matrix.toBilin'_single] at h
    simpa [Pi.single_apply] using h
  have hn (i : Axis⊕Axis) : 0≤N i i := by simpa using hnn (Pi.single i 1)
  have h := hh.trans (mul_le_mul (hb i) (hb j) (hn j) (by linarith))
  change |N i j|≤1+δ
  exact (sq_le_sq₀ (abs_nonneg _) (by linarith)).mp (by rw [sq_abs]; nlinarith only [h])
end OrientedLines

open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped RealInnerProductSpace ENNReal NNReal Topology
namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
/-- The canonical mean of Section 2 applies at any choice of the parameter
s with the defining normalized flux identity. -/
theorem cutoff_expected_canonical_of_flux (U : Box 3) (hU : 0<U.volume) (hsize : ∀ i,0<U.size i)
    (hc : ∀ i j,U.corner i=U.corner j) (hsize' : ∀ i j,U.size i=U.size j) (hd : 0<dfix)
    {s ν r : ℝ} (hν : 0<ν) (hνs : ν≤s) (hr : 0<r)
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    (hσ : ∀ i j,0<σ i j) :
    let m := lineCutoffMultipliers σ hσ hr
    let a := fun i : Axis=>if (i:ℕ)<dfix then s else ν
    let A := U.meanCoarseBil (environmentLaw dfix) hU (fun _ _=>hν) (multiplierPlaquette m)
    (∫ ω,U.coarseForm (fun _ _=>ν) (multiplierPlaquette m ω) 0 (Pi.single (0:Axis) (Real.sqrt s)) ∂environmentLaw dfix)=1 →
    (∀ P Q : Datum 3,A P Q=A (P.1,0) (Q.1,0)+∑ i,(a i)⁻¹*(P.2 i*Q.2 i)) ∧
    (∀ p : Axis→ℝ,(∑ i,a i*(p i)^2)≤A (p,0) (p,0)) := by
  dsimp only
  intro hflux
  let m := lineCutoffMultipliers σ hσ hr
  let A := U.meanCoarseBil (environmentLaw dfix) hU (fun _ _=>hν) (multiplierPlaquette m)
  have hs : 0<s := hν.trans_le hνs
  obtain ⟨s',hs'ν,hcanonical⟩ := exists_cutoff_expected_canonical U hsize hc hsize' ν hν hd hr
  have hs' : 0<s' := hν.trans_le hs'ν
  obtain ⟨hcan,hlo⟩ := hcanonical σ hσ
  let a' := fun i : Axis=>if (i:ℕ)<dfix then s' else ν
  have hcan' (P Q : Datum 3) : A P Q=A (P.1,0) (Q.1,0)+∑ i,(a' i)⁻¹*(P.2 i*Q.2 i) := hcan P Q
  have ha : a' 0=s' := by dsimp [a']; simp [hd]
  have hz : A 0 0=0 := by
    dsimp [A]
    rw [←zero_smul ℝ (0:Datum 3),U.meanCoarseBil_smul_left,zero_mul]
  have he : (∫ ω,U.coarseForm (fun _ _=>ν) (multiplierPlaquette m ω) 0 (Pi.single (0:Axis) 1) ∂environmentLaw dfix)=s'⁻¹ := by
    have he' : (∫ ω,U.coarseForm (fun _ _=>ν) (multiplierPlaquette m ω) 0 (Pi.single (0:Axis) 1) ∂environmentLaw dfix)=
      A (0,Pi.single 0 1) (0,Pi.single 0 1) := by
      apply integral_congr_ae
      exact Eventually.of_forall fun ω=>U.coarseForm_eq_coarseBil hU (fun _ _=>hν) (multiplierPlaquette m ω) (0,Pi.single 0 1)
    rw [he',hcan']
    change A 0 0+(∑ i,(a' i)⁻¹*((Pi.single (0:Axis) (1:ℝ):Axis→ℝ) i*(Pi.single (0:Axis) (1:ℝ):Axis→ℝ) i))=s'⁻¹
    rw [hz,zero_add,Finset.sum_eq_single (0:Axis)]
    · simp [ha]
    · intro i _ hi; simp [Pi.single_eq_of_ne hi]
    · simp
  change (∫ ω,U.coarseForm (fun _ _=>ν) (multiplierPlaquette m ω) 0 (Pi.single (0:Axis) (Real.sqrt s)) ∂environmentLaw dfix)=1 at hflux
  rw [integral_coarseForm_flux_single_smul U hU ν hν,Real.sq_sqrt hs.le,he] at hflux
  have hss : s=s' := by field_simp [hs'.ne'] at hflux; linarith
  rw [hss]
  exact ⟨hcan',hlo⟩
end OrientedLines

namespace OrientedLines
theorem nonempty_lineIndex_equiv_nat {dfix : ℕ} (hd : 0<dfix) : Nonempty (ℕ≃LineIndex dfix) := by
  let f : ℤ→LineIndex dfix := fun z=>⟨⟨0,hd⟩,⟨Pi.single (1:Axis) z,by simp⟩⟩
  have hf : Function.Injective f := by
    intro z w h
    have h' : (f z).2.val 1=(f w).2.val 1 := congrArg (fun k : LineIndex dfix=>k.2.val 1) h
    simpa [f] using h'
  let : Infinite (LineIndex dfix) := Infinite.of_injective f hf
  infer_instance
end OrientedLines
