module

public import OrientedLines.Model.MeanFine
public import OrientedLines.Model.ProjectionSeries
/-! # Dependent rectangle concentration for the shifted fine-response energies -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial Matrix
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

/-- The six normalized inputs satisfy the direct sum constraint of Proposition 3.3. -/
theorem normalizedBasis_sum_sq_le :
    let p₀ : Axis⊕Axis→Axis→ℝ := fun l i=>if l=Sum.inl i then 1/3 else 0
    let q₀ : Axis⊕Axis→Axis→ℝ := fun l i=>if l=Sum.inr i then 1/3 else 0
    ∑ l,((∑ i,p₀ l i^2)+(∑ i,q₀ l i^2))≤1 := by
  let p₀ : Axis⊕Axis→Axis→ℝ := fun l i=>if l=Sum.inl i then 1/3 else 0
  let q₀ : Axis⊕Axis→Axis→ℝ := fun l i=>if l=Sum.inr i then 1/3 else 0
  have hp₀ (i : Axis) : ∑ l,p₀ l i^2=(1/3:ℝ)^2 := by
    rw [sum_eq_single (Sum.inl i)]
    · simp [p₀]
    · intro l _ hl
      simp [p₀,hl]
    · simp
  have hq₀ (i : Axis) : ∑ l,q₀ l i^2=(1/3:ℝ)^2 := by
    rw [sum_eq_single (Sum.inr i)]
    · simp [q₀]
    · intro l _ hl
      simp [q₀,hl]
    · simp
  change ∑ l,((∑ i,p₀ l i^2)+(∑ i,q₀ l i^2))≤1
  rw [sum_add_distrib,sum_comm (f:=fun l i=>p₀ l i^2),sum_comm (f:=fun l i=>q₀ l i^2)]
  simp only [hp₀,hq₀,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  norm_num

/-- Rectangle concentration instantiated at entries of the actual normalized
fine-cell matrix, with dependent polynomial weights. -/
theorem exists_cutoff_rectangle_matrix_entry_concentration
    (C₀ c₀ : ℝ) (hC₀ : 0<C₀) (hc₀ : 0<c₀)
    (d b₀ bη N₀ : ℕ) (hd : 1≤d) (K₁ : ℝ) (hK₁ : 0<K₁) :
    ∃ S₀ : ℝ, 2≤S₀ ∧ ∀ {K : Type*} [Fintype K] [DecidableEq K]
      {dfix : ℕ} (hdim : dfix=2 ∨ dfix=3) (e : ℕ ≃ LineIndex dfix)
      {U : Box 3} (P : Partition U) (M N R : ℕ) (hR : 2≤R)
      (hsize : ∀ k j,(P.cell k).size j=R)
      (hcorner : ∀ k j,(P.cell k).corner j=U.corner j+(R:ℤ)*(k j).val)
      (h0 : (P.grid 0).m=M) (h1 : (P.grid 1).m=M) (h2 : (P.grid 2).m=N)
      (β : ℝ) (hβ : 1≤β) (hrel : (N:ℝ)*β=M)
      (S ν : ℝ) (hν : 1≤ν) (hS : ν≤S) (hlarge : S₀≤S) (hβs : β≤2*Real.sqrt S)
      (hℓ : (R:ℝ)*S^(2*(b₀+7*d+17+(N₀+1)+2)+(b₀+7*d+17)+(N₀+1)+3)≤(M:ℝ)*R)
      (hRange : if dfix=2 then 1+Real.log (R:ℝ)≤C₀*Real.sqrt ν*S^(3/2:ℝ)
        else 1+Real.log (R:ℝ)≤C₀*S^2)
      (hRangeLower : c₀*S^(3/2:ℝ)≤1+Real.log (R:ℝ))
      (hr : 0<1/(R:ℝ)) (k₀ : ℝ) (hk₀ : 2≤k₀) (hk₁ : k₀≤K₁*Real.log S)
      (ζ : K→lp (fun _ : LineIndex dfix=>ℝ) 2)
      (_hζ₂ : ∀ k,‖ζ k‖^2≤1) (_hζ : ∀ k b,|ζ k b|≤S^bη/(R:ℝ))
      (poly : P.Index→MvPolynomial K ℝ) (_hpoly : ∀ k,(poly k).totalDegree≤d)
      (_hcoeff : ∀ k,coeffAbsSum (poly k)≤S^b₀)
      (i j : Axis⊕Axis),
      let a := fun j : Axis => if j.val<dfix then S else ν
      let K₀ : StreamMultipliers dfix (2*Real.pi) := fun i j =>
        cutLp (ballComplCutoff (T:=2*Real.pi) (σ:=fun j : {j : Axis // j≠i.1} => a j.val)
          (fun j => by change 0 < (if j.val.val<dfix then S else ν); split <;> linarith) hr) j
      (∀ k x i j,⟪ζ k,streamLineCoeffs K₀ x i j⟫=0) →
      let hU (k : P.Index) : 0<(P.cell k).volume := (P.cell k).volume_pos_iff.mpr fun j=>by rw [hsize]; omega
      let X := fun k ω=>(P.cell k).normalizedCoarseMatrix (hU k) (show 0<ν by linarith)
        (multiplierPlaquette K₀ ω) a i j
      let W := fun k ω=>eval (fun j=>lineField dfix (ζ j) ω) (poly k)
      MemLp (dependentCenteredAverage X W (environmentLaw dfix)) (ENNReal.ofReal k₀) (environmentLaw dfix) ∧
      lpNorm (dependentCenteredAverage X W (environmentLaw dfix)) (ENNReal.ofReal k₀) (environmentLaw dfix)≤9/S^N₀ := by
  classical
  obtain ⟨S₀,hS₀,hconc⟩ := exists_cutoff_rectangle_dependent_inverse_power C₀ c₀ hC₀ hc₀ d b₀ bη N₀ hd K₁ hK₁
  refine ⟨S₀,hS₀,?_⟩
  intro K instK instK' dfix hdim e U P M N R hR hsize hcorner h0 h1 h2 β hβ hrel S ν hν hS hlarge hβs hℓ
    hRange hRangeLower hr k₀ hk₀ hk₁ ζ hζ₂ hζ poly hpoly hcoeff i j
  dsimp only
  intro hcancel
  let a := fun j : Axis => if j.val<dfix then S else ν
  let K₀ : StreamMultipliers dfix (2*Real.pi) := fun i j =>
    cutLp (ballComplCutoff (T:=2*Real.pi) (σ:=fun j : {j : Axis // j≠i.1} => a j.val)
      (fun j => by change 0 < (if j.val.val<dfix then S else ν); split <;> linarith) hr) j
  let p₀ : Axis⊕Axis→Axis→ℝ := fun l i=>if l=Sum.inl i then 1/3 else 0
  let q₀ : Axis⊕Axis→Axis→ℝ := fun l i=>if l=Sum.inr i then 1/3 else 0
  have hc := normalizedBasis_sum_sq_le
  let B₀ (k : P.Index) : ResponseDirectSum (fun _ : Axis⊕Axis=>(P.cell k).ResponseSpace) →L[ℝ] ResponseDirectSum (fun _ : Axis⊕Axis=>(P.cell k).ResponseSpace) := responsePairOp i j
  have hB₀ (k : P.Index) : ‖B₀ k‖≤1 := norm_responsePairOp_le i j
  have hsym (k : P.Index) (x y : ResponseDirectSum (fun _ : Axis⊕Axis=>(P.cell k).ResponseSpace)) : ⟪B₀ k x,y⟫=⟪x,B₀ k y⟫ := responsePairOp_symm i j x y
  have h := hconc (K:=K) (dfix:=dfix) hdim e (U:=U) P M N R hR hsize hcorner h0 h1 h2 β hβ hrel S ν hν hS hlarge hβs hℓ
    hRange hRangeLower hr k₀ hk₀ hk₁ (J:=fun _=>Axis⊕Axis) (fun _=>p₀) (fun _=>q₀)
    (fun _=>hc) B₀ hB₀ hsym ζ hζ₂ hζ poly hpoly hcoeff hcancel
  dsimp only at h
  let μ := environmentLaw dfix
  let hU (k : P.Index) : 0<(P.cell k).volume := (P.cell k).volume_pos_iff.mpr fun j=>by rw [hsize]; omega
  let hν₀ : 0<ν := by linarith
  let X := fun k ω=>(P.cell k).normalizedCoarseMatrix (hU k) hν₀ (multiplierPlaquette K₀ ω) a i j
  let W := fun k ω=>eval (fun j=>lineField dfix (ζ j) ω) (poly k)
  let Y := fun k ω=>WithLp.toLp 2 (fun l : Axis⊕Axis=>transformedMinimizer
    ((P.cell k).responseVariations ν) ((P.cell k).responseBase ν (normalizedBasisP a l))
    (1+(P.cell k).responseCoefficient ν (multiplierPlaquette K₀ ω)))
  let X' := fun k ω=>⟪Y k ω,responsePairOp i j (Y k ω)⟫
  change MemLp (dependentCenteredAverage X' W μ) (ENNReal.ofReal k₀) μ ∧
    lpNorm (dependentCenteredAverage X' W μ) (ENNReal.ofReal k₀) μ≤1/S^N₀ at h
  have hX (k : P.Index) (ω : Environment dfix) : X k ω=9*X' k ω := by
    dsimp only [X,X']
    rw [normalizedCoarseMatrix_apply_eq_coarseBil_basis, (P.cell k).coarseBil_eq_response_inner (hU k) hν₀]
    rw [show ⟪Y k ω,responsePairOp i j (Y k ω)⟫=⟪responsePairOp i j (Y k ω),Y k ω⟫ from real_inner_comm _ _,
      inner_responsePairOp,real_inner_comm (Y k ω j) (Y k ω i)]
    simp only [Y]
    ring
  have he : dependentCenteredAverage X W μ=(9:ℝ) • dependentCenteredAverage X' W μ := by
    funext ω
    unfold dependentCenteredAverage
    simp_rw [hX,integral_const_mul,Pi.smul_apply,smul_eq_mul]
    simp_rw [←mul_sub,mul_assoc]
    rw [←Finset.mul_sum]
    ring
  change MemLp (dependentCenteredAverage X W μ) (ENNReal.ofReal k₀) μ ∧
    lpNorm (dependentCenteredAverage X W μ) (ENNReal.ofReal k₀) μ≤_
  rw [he]
  refine ⟨h.1.const_smul 9,?_⟩
  rw [lpNorm_const_smul]
  norm_num
  exact (mul_le_mul_of_nonneg_left h.2 (show 0≤(9:ℝ) by norm_num)).trans_eq (by ring)


/-- The centered spatial average of the actual fine energies at polynomial data. -/
theorem exists_cutoff_rectangle_centered_fine_energy
    (C₀ c₀ : ℝ) (hC₀ : 0<C₀) (hc₀ : 0<c₀)
    (d b₀ bη N₀ : ℕ) (hd : 1≤d) (K₁ : ℝ) (hK₁ : 0<K₁) :
    ∃ S₀ : ℝ, 2≤S₀ ∧ ∀ {K : Type*} [Fintype K] [DecidableEq K]
      {dfix : ℕ} (hdim : dfix=2 ∨ dfix=3) (e : ℕ ≃ LineIndex dfix)
      {U : Box 3} (P : Partition U) (M N R : ℕ) (hR : 2≤R)
      (hsize : ∀ k j,(P.cell k).size j=R)
      (hcorner : ∀ k j,(P.cell k).corner j=U.corner j+(R:ℤ)*(k j).val)
      (h0 : (P.grid 0).m=M) (h1 : (P.grid 1).m=M) (h2 : (P.grid 2).m=N)
      (β : ℝ) (hβ : 1≤β) (hrel : (N:ℝ)*β=M)
      (S ν : ℝ) (hν : 1≤ν) (hS : ν≤S) (hlarge : S₀≤S) (hβs : β≤2*Real.sqrt S)
      (hℓ : (R:ℝ)*S^(2*(2*b₀+7*(2*d)+17+(N₀+1)+2)+(2*b₀+7*(2*d)+17)+(N₀+1)+3)≤(M:ℝ)*R)
      (hRange : if dfix=2 then 1+Real.log (R:ℝ)≤C₀*Real.sqrt ν*S^(3/2:ℝ)
        else 1+Real.log (R:ℝ)≤C₀*S^2)
      (hRangeLower : c₀*S^(3/2:ℝ)≤1+Real.log (R:ℝ))
      (hr : 0<1/(R:ℝ)) (k₀ : ℝ) (hk₀ : 2≤k₀) (hk₁ : k₀≤K₁*Real.log S)
      (ζ : K→lp (fun _ : LineIndex dfix=>ℝ) 2)
      (hζ₂ : ∀ k,‖ζ k‖^2≤1) (hζ : ∀ k b,|ζ k b|≤S^bη/(R:ℝ))
      (poly : P.Index→(Axis⊕Axis)→MvPolynomial K ℝ) (hpoly : ∀ k i,(poly k i).totalDegree≤d)
      (hcoeff : ∀ k i,coeffAbsSum (poly k i)≤S^b₀),
      let a := fun j : Axis => if j.val<dfix then S else ν
      let K₀ : StreamMultipliers dfix (2*Real.pi) := fun i j =>
        cutLp (ballComplCutoff (T:=2*Real.pi) (σ:=fun j : {j : Axis // j≠i.1} => a j.val)
          (fun j => by change 0 < (if j.val.val<dfix then S else ν); split <;> linarith) hr) j
      (∀ k x i j,⟪ζ k,streamLineCoeffs K₀ x i j⟫=0) →
      let hU (k : P.Index) : 0<(P.cell k).volume := (P.cell k).volume_pos_iff.mpr fun j=>by rw [hsize]; omega
      let μ := environmentLaw dfix
      let A := fun k ω=>(P.cell k).normalizedCoarseMatrix (hU k) (show 0<ν by linarith)
        (multiplierPlaquette K₀ ω) a
      let Abar : P.Index→Matrix (Axis⊕Axis) (Axis⊕Axis) ℝ := fun k i j=>∫ ω,A k ω i j ∂μ
      let c := fun k ω i=>eval (fun j=>lineField dfix (ζ j) ω) (poly k i)
      let F := fun ω=>(Fintype.card P.Index:ℝ)⁻¹*∑ k,
        (‖(P.cell k).fineResponse (hU k) (show 0<ν by linarith) (multiplierPlaquette K₀ ω)
          (datumEquiv 3 (Box.normalizationWeight a*c k ω))‖^2-c k ω ⬝ᵥ (Abar k *ᵥ c k ω))
      MemLp F (ENNReal.ofReal k₀) μ ∧ lpNorm F (ENNReal.ofReal k₀) μ≤324/S^N₀ := by
  classical
  obtain ⟨S₀,hS₀,hconc⟩ := exists_cutoff_rectangle_matrix_entry_concentration C₀ c₀ hC₀ hc₀
    (2*d) (2*b₀) bη N₀ (by omega) K₁ hK₁
  refine ⟨S₀,hS₀,?_⟩
  intro K instK instK' dfix hdim e U P M N R hR hsize hcorner h0 h1 h2 β hβ hrel S ν hν hS hlarge hβs hℓ
    hRange hRangeLower hr k₀ hk₀ hk₁ ζ hζ₂ hζ poly hpoly hcoeff
  dsimp only
  intro hcancel
  let a := fun j : Axis => if j.val<dfix then S else ν
  let K₀ : StreamMultipliers dfix (2*Real.pi) := fun i j =>
    cutLp (ballComplCutoff (T:=2*Real.pi) (σ:=fun j : {j : Axis // j≠i.1} => a j.val)
      (fun j => by change 0 < (if j.val.val<dfix then S else ν); split <;> linarith) hr) j
  let μ := environmentLaw dfix
  let hU (k : P.Index) : 0<(P.cell k).volume := (P.cell k).volume_pos_iff.mpr fun j=>by rw [hsize]; omega
  let hν₀ : 0<ν := by linarith
  let A := fun k ω=>(P.cell k).normalizedCoarseMatrix (hU k) hν₀ (multiplierPlaquette K₀ ω) a
  let Abar : P.Index→Matrix (Axis⊕Axis) (Axis⊕Axis) ℝ := fun k i j=>∫ ω,A k ω i j ∂μ
  let c := fun k ω i=>eval (fun j=>lineField dfix (ζ j) ω) (poly k i)
  let F := fun ω=>(Fintype.card P.Index:ℝ)⁻¹*∑ k,
    (‖(P.cell k).fineResponse (hU k) hν₀ (multiplierPlaquette K₀ ω)
       (datumEquiv 3 (Box.normalizationWeight a*c k ω))‖^2-c k ω ⬝ᵥ (Abar k *ᵥ c k ω))
  let X := fun (i j : Axis⊕Axis) k ω=>A k ω i j
  let W := fun (i j : Axis⊕Axis) k ω=>c k ω i*c k ω j
  let G := fun (ij : (Axis⊕Axis)×(Axis⊕Axis))=>dependentCenteredAverage (X ij.1 ij.2) (W ij.1 ij.2) μ
  have hS₁ : 1≤S := by linarith
  have hG (ij : (Axis⊕Axis)×(Axis⊕Axis)) :
      MemLp (G ij) (ENNReal.ofReal k₀) μ ∧ lpNorm (G ij) (ENNReal.ofReal k₀) μ≤9/S^N₀ := by
    have hp (k : P.Index) : ((poly k ij.1)*(poly k ij.2)).totalDegree≤2*d :=
      (totalDegree_mul _ _).trans (by linarith [hpoly k ij.1,hpoly k ij.2])
    have hc (k : P.Index) : coeffAbsSum ((poly k ij.1)*(poly k ij.2))≤S^(2*b₀) := by
      refine (coeffAbsSum_mul_le _ _).trans ?_
      rw [mul_comm 2 b₀,pow_mul,pow_two]
      exact mul_le_mul (hcoeff k ij.1) (hcoeff k ij.2) (coeffAbsSum_nonneg _) (by positivity)
    have hh := hconc hdim e P M N R hR hsize hcorner h0 h1 h2 β hβ hrel S ν hν hS hlarge hβs hℓ
      hRange hRangeLower hr k₀ hk₀ hk₁ ζ hζ₂ hζ (fun k=>poly k ij.1*poly k ij.2) hp hc ij.1 ij.2 hcancel
    dsimp only at hh
    simp only [map_mul] at hh
    exact hh
  have he : F=fun ω=>∑ ij,G ij ω := by
    funext ω
    dsimp only [F,G,dependentCenteredAverage]
    simp_rw [(P.cell _).fineResponse_norm_sq_eq]
    -- Expand the matrix products and switch the finite sums over cells and entries.
    rw [Fintype.sum_prod_type]
    simp_rw [←Finset.mul_sum]
    congr 1
    calc
      _ = ∑ k,∑ i : Axis⊕Axis,∑ j : Axis⊕Axis,
          (X i j k ω-∫ e,X i j k e ∂μ)*W i j k ω := by
        apply Finset.sum_congr rfl
        intro k _
        simp only [dotProduct,mulVec,Finset.mul_sum]
        simp only [X,W,Abar]
        rw [←Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro i _
        rw [←Finset.sum_sub_distrib]
        apply Finset.sum_congr rfl
        intro j _
        dsimp [A]
        ring
      _ = _ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
  change MemLp F (ENNReal.ofReal k₀) μ ∧ lpNorm F (ENNReal.ofReal k₀) μ≤_
  rw [he]
  refine ⟨memLp_finsetSum univ (fun ij _=>(hG ij).1),?_⟩
  have hsum : (fun ω=>∑ ij,G ij ω)=∑ ij,G ij := by funext ω; simp [Finset.sum_apply]
  rw [hsum]
  calc
    _ ≤ ∑ ij,lpNorm (G ij) (ENNReal.ofReal k₀) μ := lpNorm_sum_le (fun ij _=>(hG ij).1) (by
      exact ENNReal.one_le_ofReal.mpr (by linarith))
    _ ≤ ∑ _ : (Axis⊕Axis)×(Axis⊕Axis),9/S^N₀ := sum_le_sum fun ij _=>(hG ij).2
    _ = _ := by simp [Fintype.card_prod,Fintype.card_sum]; ring


/-- The centered fine-response term of Lemma 4.5 for the actual added radial bands. -/
theorem exists_cutoff_rectangle_shifted_fine_energy
    (C₀ c₀ : ℝ) (hC₀ : 0<C₀) (hc₀ : 0<c₀)
    (N₀ : ℕ) (K₁ : ℝ) (hK₁ : 0<K₁) :
    ∃ S₀ : ℝ, 100000000≤S₀ ∧ ∀
      {dfix : ℕ} (hdim : dfix=2 ∨ dfix=3) (e : ℕ ≃ LineIndex dfix)
      {U : Box 3} (P : Partition U) (M N R : ℕ) (hR : 2≤R)
      (hsize : ∀ k j,(P.cell k).size j=R)
      (hcorner : ∀ k j,(P.cell k).corner j=U.corner j+(R:ℤ)*(k j).val)
      (h0 : (P.grid 0).m=M) (h1 : (P.grid 1).m=M) (h2 : (P.grid 2).m=N)
      (β : ℝ) (hβ : 1≤β) (hrel : (N:ℝ)*β=M)
      (S ν : ℝ) (hν : 1≤ν) (hS : ν≤S) (hlarge : S₀≤S) (hβs : β≤2*Real.sqrt S)
      (hℓ : (R:ℝ)*S^(2*(16+14+17+(N₀+1)+2)+(16+14+17)+(N₀+1)+3)≤(M:ℝ)*R)
      (hRange : if dfix=2 then 1+Real.log (R:ℝ)≤C₀*Real.sqrt ν*S^(3/2:ℝ)
        else 1+Real.log (R:ℝ)≤C₀*S^2)
      (hRangeLower : c₀*S^(3/2:ℝ)≤1+Real.log (R:ℝ))
      (hr : 0<1/(R:ℝ)) (k₀ : ℝ) (hk₀ : 2≤k₀) (hk₁ : k₀≤K₁*Real.log S)
      (L : ℝ) (hRL : (R:ℝ)≤L) (p q : Axis→ℝ) (hpq : (∑ i,p i^2)+(∑ i,q i^2)≤1),
      let a := fun j : Axis => if j.val<dfix then S else ν
      let K₀ : StreamMultipliers dfix (2*Real.pi) := fun i j =>
        cutLp (ballComplCutoff (T:=2*Real.pi) (σ:=fun j : {j : Axis // j≠i.1} => a j.val)
          (fun j => by change 0 < (if j.val.val<dfix then S else ν); split <;> linarith) hr) j
      let K₁ : StreamMultipliers dfix (2*Real.pi) := fun i j =>
        cutLp (ballComplCutoff (T:=2*Real.pi) (σ:=fun j : {j : Axis // j≠i.1} => a j.val)
          (fun j => by change 0 < (if j.val.val<dfix then S else ν); split <;> linarith)
          (inv_pos.mpr (show 0<L from lt_of_lt_of_le (by positivity : 0<(R:ℝ)) hRL))) j
      (∀ i j,‖K₀ i j‖≤S^4) → (∀ i j,‖K₁ i j‖≤S^4) →
      let hU (k : P.Index) : 0<(P.cell k).volume := (P.cell k).volume_pos_iff.mpr fun j=>by rw [hsize]; omega
      let μ := environmentLaw dfix
      let A := fun k ω=>(P.cell k).normalizedCoarseMatrix (hU k) (show 0<ν by linarith)
        (multiplierPlaquette K₀ ω) a
      let Abar : P.Index→Matrix (Axis⊕Axis) (Axis⊕Axis) ℝ := fun k i j=>∫ ω,A k ω i j ∂μ
      let H := fun k ω i=>(Real.sqrt (a i))⁻¹*(P.cell k).edgeMean
        ((P.cell k).streamOp (multiplierPlaquette (K₁-K₀) ω) (constField (fun j=>p j/Real.sqrt (a j)))) i
      let c := fun k ω=>Sum.elim p (fun i=>q i-H k ω i)
      let F := fun ω=>(Fintype.card P.Index:ℝ)⁻¹*∑ k,
        (‖(P.cell k).fineResponse (hU k) (show 0<ν by linarith) (multiplierPlaquette K₀ ω)
          (datumEquiv 3 (Box.normalizationWeight a*c k ω))‖^2-c k ω ⬝ᵥ (Abar k *ᵥ c k ω))
      MemLp F (ENNReal.ofReal k₀) μ ∧ lpNorm F (ENNReal.ofReal k₀) μ≤324/S^N₀ := by
  classical
  obtain ⟨S₁,hS₁,hconc⟩ := exists_cutoff_rectangle_centered_fine_energy C₀ c₀ hC₀ hc₀ 1 8 0 N₀ (by norm_num) K₁ hK₁
  let S₀ := max S₁ 100000000
  refine ⟨S₀,le_max_right _ _,?_⟩
  intro dfix hdim e U P M N R hR hsize hcorner h0 h1 h2 β hβ hrel S ν hν hS hlarge hβs hℓ
    hRange hRangeLower hr k₀ hk₀ hk₁ L hRL p q hpq
  dsimp only
  intro hm₀ hm₁
  let a := fun j : Axis => if j.val<dfix then S else ν
  let σ := fun i : OrientedAxis dfix=>fun j : {j : Axis // j≠i.1}=>a j.val
  have hσ (i : OrientedAxis dfix) (j : {j : Axis // j≠i.1}) : 0<σ i j := by
    dsimp [σ,a]; split <;> linarith
  have hRp : 0<(R:ℝ) := by positivity
  have hLp : 0<L := hRp.trans_le hRL
  let m₀ : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (ballComplCutoff (hσ i) hr) j
  let m₁ : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (ballComplCutoff (hσ i) (inv_pos.mpr hLp)) j
  let μ := environmentLaw dfix
  let hU (k : P.Index) : 0<(P.cell k).volume := (P.cell k).volume_pos_iff.mpr fun j=>by rw [hsize]; omega
  let hν₀ : 0<ν := by linarith
  let A := fun k ω=>(P.cell k).normalizedCoarseMatrix (hU k) hν₀ (multiplierPlaquette m₀ ω) a
  let Abar : P.Index→Matrix (Axis⊕Axis) (Axis⊕Axis) ℝ := fun k i j=>∫ ω,A k ω i j ∂μ
  let H := fun k ω i=>(Real.sqrt (a i))⁻¹*(P.cell k).edgeMean
    ((P.cell k).streamOp (multiplierPlaquette (m₁-m₀) ω) (constField (fun j=>p j/Real.sqrt (a j)))) i
  let c := fun k ω=>Sum.elim p (fun i=>q i-H k ω i)
  let F := fun ω=>(Fintype.card P.Index:ℝ)⁻¹*∑ k,
    (‖(P.cell k).fineResponse (hU k) hν₀ (multiplierPlaquette m₀ ω)
      (datumEquiv 3 (Box.normalizationWeight a*c k ω))‖^2-c k ω ⬝ᵥ (Abar k *ᵥ c k ω))
  have hbig : 100000000≤S := (le_max_right _ _).trans hlarge
  have hSone : 1≤S := by linarith
  have hS4 : 100000000≤S^4 := hbig.trans (by simpa using pow_le_pow_right₀ hSone (show 1≤4 by omega))
  have ha (i : Axis) : 1≤a i := by dsimp [a]; split <;> linarith
  have hp : ∑ i,p i^2≤1 := by linarith [Finset.sum_nonneg (fun i (_ : i∈univ)=>sq_nonneg (q i))]
  have hRr : 1≤(R:ℝ) := by exact_mod_cast (show 1≤R by omega)
  have hforms (k : P.Index) := exists_band_mean_lineForms_global (P.cell k) (hU k)
    (fun i=>by rw [hsize]; omega) σ hσ (R:ℝ) L (S^4) hRr hRL hS4 a ha p hp
  have hforms' (k : P.Index) : ∃ ζ : Axis→lp (fun _ : LineIndex dfix=>ℝ) 2,
      (∀ i,‖ζ i‖^2≤1) ∧ (∀ i b,|ζ i b|≤1/(R:ℝ)) ∧
      (∀ i x j l,⟪ζ i,streamLineCoeffs m₀ x j l⟫=0) ∧
      (∀ᵐ ω ∂μ,∀ i,H k ω i=(144*S^4)*lineField dfix (ζ i) ω) := by
    have h := hforms k
    simp only [one_div] at h hm₀
    simpa only [one_div,m₀,m₁,H,μ] using h hm₀ hm₁
  choose ζ hζ₂ hζ hcancel hH using hforms'
  let ζ' : P.Index×Axis→lp (fun _ : LineIndex dfix=>ℝ) 2 := fun z=>ζ z.1 z.2
  let poly := fun (k : P.Index) (i : Axis⊕Axis)=>rename (fun j : Axis=>(k,j)) (shiftedDatumPolynomial (S^4) p q i)
  have hpoly (k : P.Index) (i : Axis⊕Axis) : (poly k i).totalDegree≤1 :=
    (totalDegree_rename_le _ _).trans (shiftedDatumPolynomial_degree _ p q i)
  have hcoeff (k : P.Index) (i : Axis⊕Axis) : coeffAbsSum (poly k i)≤S^8 := by
    dsimp [poly]
    rw [coeffAbsSum_rename_of_injective _ _ (fun _ _ h=>Prod.mk.inj h |>.2)]
    exact (coeffAbsSum_shiftedDatumPolynomial_le (S^4) hS4 p q hpq i).trans_eq (by ring)
  have hh := hconc hdim e P M N R hR hsize hcorner h0 h1 h2 β hβ hrel S ν hν hS
    ((le_max_left _ _).trans hlarge) hβs hℓ hRange hRangeLower hr k₀ hk₀ hk₁
    ζ' (fun k=>hζ₂ k.1 k.2) (fun k b=>by simpa using hζ k.1 k.2 b)
    poly hpoly hcoeff (fun k=>hcancel k.1 k.2)
  dsimp only at hh
  have he : ∀ᵐ ω ∂μ,∀ k i,eval (fun j=>lineField dfix (ζ' j) ω) (poly k i)=c k ω i := by
    filter_upwards [ae_all_iff.2 hH] with ω hω k i
    dsimp [poly,ζ']
    rw [eval_rename]
    cases i <;> simp [shiftedDatumPolynomial,meanShiftPolynomial,c,hω,sub_eq_add_neg]
  have he' : ∀ᵐ ω ∂μ,∀ k,(fun i=>eval (fun j=>lineField dfix (ζ' j) ω) (poly k i))=c k ω :=
    he.mono fun ω hω k=>funext (hω k)
  have hF : (fun ω=>(Fintype.card P.Index:ℝ)⁻¹*∑ k,
    (‖(P.cell k).fineResponse (hU k) hν₀ (multiplierPlaquette m₀ ω)
      (datumEquiv 3 (Box.normalizationWeight a*(fun i=>eval (fun j=>lineField dfix (ζ' j) ω) (poly k i))))‖^2-
       (fun i=>eval (fun j=>lineField dfix (ζ' j) ω) (poly k i)) ⬝ᵥ
       (Abar k *ᵥ (fun i=>eval (fun j=>lineField dfix (ζ' j) ω) (poly k i))))) =ᵐ[μ] F := by
    filter_upwards [he'] with ω hω
    simp only [F,hω]
  change MemLp F (ENNReal.ofReal k₀) μ ∧ lpNorm F (ENNReal.ofReal k₀) μ≤_
  refine ⟨MemLp.ae_eq hF hh.1,?_⟩
  rw [lpNorm_congr_ae_line hF.symm hh.1]
  exact hh.2

end OrientedLines
