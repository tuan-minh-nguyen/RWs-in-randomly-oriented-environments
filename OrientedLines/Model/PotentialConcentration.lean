module

public import OrientedLines.Model.FineEnergyConcentration
/-! # Concentration of the squared minimizing potentials on rectangles -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial Matrix
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

namespace Discrete.Box

variable (U : Box 3)

/-- The sum over the six normalized data of the spatial means of `(u/R)²`. -/
noncomputable def potentialMass (hU : 0 < U.volume) {ν : ℝ} (hν : 0 < ν)
    (κ : Site 3 → Axis → Axis → ℝ) (a : Axis → ℝ) (R : ℝ) : ℝ :=
  ∑ x : ↥U.vertices, U.vertexWeight x.val / (U.volume : ℝ) *
    ∑ i, ((U.minimisingPotential hU (fun _ _ => hν) κ
      (normalizedBasisP a i) : Site 3 → ℝ) x.val / R)^2

theorem potentialMass_nonneg (hU : 0 < U.volume) {ν : ℝ} (hν : 0 < ν)
    (κ : Site 3 → Axis → Axis → ℝ) (a : Axis → ℝ) (R : ℝ) :
    0 ≤ U.potentialMass hU hν κ a R :=
  sum_nonneg fun x _ => mul_nonneg (div_nonneg (U.vertexWeight_pos _).le (by positivity))
    (sum_nonneg fun _ _ => sq_nonneg _)

private noncomputable def potentialOp (ν R : ℝ) :
    ResponseDirectSum (fun _ : Axis ⊕ Axis => U.ResponseSpace) →L[ℝ]
      ResponseDirectSum (fun _ : Axis ⊕ Axis => U.ResponseSpace) :=
  let A := (1/2 : ℝ) • U.responsePotentialU ν R
  responseBlockOp (fun _ : Axis ⊕ Axis => U.ResponseSpace) (fun _ => responseMapPair A A)

private theorem norm_potentialOp_le (hU : 0 < U.volume) {ν R : ℝ}
    (hν : 1 ≤ ν) (hR : 1 ≤ R) (hsize : (U.size 0 : ℝ) ≤ R) :
    ‖U.potentialOp ν R‖ ≤ 1 := by
  have h : ‖(1/2 : ℝ) • U.responsePotentialU ν R‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1/2)]
    linarith only [U.norm_responsePotentialU_le 0 hU hν hR hsize]
  apply norm_responseBlockOp_le _ _ zero_le_one
  intro i
  exact (norm_responseMapPair_le _ _).trans (mul_le_one₀ h (norm_nonneg _) h)

private theorem potentialOp_symm (ν R : ℝ)
    (x y : ResponseDirectSum (fun _ : Axis ⊕ Axis => U.ResponseSpace)) :
    ⟪U.potentialOp ν R x,y⟫ = ⟪x,U.potentialOp ν R y⟫ := by
  simp only [potentialOp,PiLp.inner_apply,responseBlockOp_apply,responseMapPair_symm]

private theorem potentialMass_eq (hU : 0 < U.volume) {ν R : ℝ} (hν : 0 < ν) (hR : 0 < R)
    (κ : Site 3 → Axis → Axis → ℝ) (a : Axis → ℝ) :
    let Y := WithLp.toLp 2 (fun i => transformedMinimizer
      (U.responseVariations ν) (U.responseBase ν (normalizedBasisP a i))
      (1+U.responseCoefficient ν κ))
    U.potentialMass hU hν κ a R = 4 * ⟪Y,U.potentialOp ν R Y⟫ := by
  dsimp only
  rw [PiLp.inner_apply]
  simp only [potentialOp,responseBlockOp_apply,inner_responseMapPair_self,
    _root_.smul_apply,
    U.responsePotentialU_minimiser 0 hU hν hR,real_inner_smul_left,real_inner_smul_right,
    U.inner_weightedVertexRestrict]
  unfold potentialMass
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Box.inner,Finset.sum_subtype U.vertices (fun _ => Iff.rfl),Finset.sum_div]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

end Discrete.Box

/-- Concentration of the normalized squared potentials with dependent
polynomial weights, uniformly over the number of line forms. -/
theorem exists_cutoff_rectangle_potential_concentration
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
      (_hcoeff : ∀ k,coeffAbsSum (poly k)≤S^b₀),
      let a := fun j : Axis => if j.val<dfix then S else ν
      let K₀ : StreamMultipliers dfix (2*Real.pi) := fun i j =>
        cutLp (ballComplCutoff (T:=2*Real.pi) (σ:=fun j : {j : Axis // j≠i.1} => a j.val)
          (fun j => by change 0 < (if j.val.val<dfix then S else ν); split <;> linarith) hr) j
      (∀ k x i j,⟪ζ k,streamLineCoeffs K₀ x i j⟫=0) →
      let hU (k : P.Index) : 0<(P.cell k).volume := (P.cell k).volume_pos_iff.mpr fun j=>by rw [hsize]; omega
      let X := fun k ω=>(P.cell k).potentialMass (hU k) (show 0<ν by linarith)
        (multiplierPlaquette K₀ ω) a R
      let W := fun k ω=>eval (fun j=>lineField dfix (ζ j) ω) (poly k)
      MemLp (dependentCenteredAverage X W (environmentLaw dfix)) (ENNReal.ofReal k₀) (environmentLaw dfix) ∧
      lpNorm (dependentCenteredAverage X W (environmentLaw dfix)) (ENNReal.ofReal k₀) (environmentLaw dfix)≤4/S^N₀ := by
  classical
  obtain ⟨S₀,hS₀,hconc⟩ := exists_cutoff_rectangle_dependent_inverse_power C₀ c₀ hC₀ hc₀ d b₀ bη N₀ hd K₁ hK₁
  refine ⟨S₀,hS₀,?_⟩
  intro K instK instK' dfix hdim e U P M N R hR hsize hcorner h0 h1 h2 β hβ hrel S ν hν hS hlarge hβs hℓ
    hRange hRangeLower hr k₀ hk₀ hk₁ ζ hζ₂ hζ poly hpoly hcoeff
  dsimp only
  intro hcancel
  let a := fun j : Axis => if j.val<dfix then S else ν
  let K₀ : StreamMultipliers dfix (2*Real.pi) := fun i j =>
    cutLp (ballComplCutoff (T:=2*Real.pi) (σ:=fun j : {j : Axis // j≠i.1} => a j.val)
      (fun j => by change 0 < (if j.val.val<dfix then S else ν); split <;> linarith) hr) j
  let p₀ : Axis⊕Axis→Axis→ℝ := fun l i=>if l=Sum.inl i then 1/3 else 0
  let q₀ : Axis⊕Axis→Axis→ℝ := fun l i=>if l=Sum.inr i then 1/3 else 0
  have hc := normalizedBasis_sum_sq_le
  let B := fun k => (P.cell k).potentialOp ν R
  let hU (k : P.Index) : 0 < (P.cell k).volume :=
    (P.cell k).volume_pos_iff.mpr fun j => by rw [hsize]; omega
  have hR' : 1 ≤ (R:ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
  have hB (k : P.Index) : ‖B k‖ ≤ 1 :=
    (P.cell k).norm_potentialOp_le (hU k) hν hR' (by rw [hsize])
  have h := hconc hdim e P M N R hR hsize hcorner h0 h1 h2 β hβ hrel S ν hν hS hlarge hβs hℓ
    hRange hRangeLower hr k₀ hk₀ hk₁ (J:=fun _=>Axis⊕Axis) (fun _=>p₀) (fun _=>q₀)
    (fun _=>hc) B hB (fun k => (P.cell k).potentialOp_symm ν R) ζ hζ₂ hζ poly hpoly hcoeff hcancel
  let μ := environmentLaw dfix
  let X := fun k ω => (P.cell k).potentialMass (hU k) (show 0 < ν by linarith)
    (multiplierPlaquette K₀ ω) a R
  let W := fun k ω => eval (fun j => lineField dfix (ζ j) ω) (poly k)
  let Y := fun k ω => WithLp.toLp 2 (fun i => transformedMinimizer
    ((P.cell k).responseVariations ν) ((P.cell k).responseBase ν (normalizedBasisP a i))
    (1+(P.cell k).responseCoefficient ν (multiplierPlaquette K₀ ω)))
  let X' := fun k ω => ⟪Y k ω,B k (Y k ω)⟫
  have he : dependentCenteredAverage X W μ = (4:ℝ) • dependentCenteredAverage X' W μ := by
    have hX (k : P.Index) (ω : Environment dfix) : X k ω = 4 * X' k ω :=
      (P.cell k).potentialMass_eq (hU k) (by linarith : 0 < ν) (by positivity : 0 < (R:ℝ)) _ _
    funext ω
    unfold dependentCenteredAverage
    simp_rw [hX,integral_const_mul,Pi.smul_apply,smul_eq_mul]
    simp_rw [←mul_sub,mul_assoc]
    rw [←Finset.mul_sum]
    ring
  change MemLp (dependentCenteredAverage X' W μ) (ENNReal.ofReal k₀) μ ∧
    lpNorm (dependentCenteredAverage X' W μ) (ENNReal.ofReal k₀) μ ≤ 1/S^N₀ at h
  change MemLp (dependentCenteredAverage X W μ) (ENNReal.ofReal k₀) μ ∧
    lpNorm (dependentCenteredAverage X W μ) (ENNReal.ofReal k₀) μ ≤ _
  rw [he]
  refine ⟨h.1.const_smul 4,?_⟩
  rw [lpNorm_const_smul]
  norm_num
  exact (mul_le_mul_of_nonneg_left h.2 (show 0 ≤ (4:ℝ) by norm_num)).trans_eq (by ring)

end OrientedLines
