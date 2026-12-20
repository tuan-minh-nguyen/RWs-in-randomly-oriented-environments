module

public import OrientedLines.Model.SingleCellReplacement
public import OrientedLines.Discrete.PotentialResponse

/-! # Weighted potential replacement and finite spatial profiles -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace OrientedLines.Analysis
open ContinuousLinearMap
variable {H E : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- The self-adjoint operator of a bilinear pairing between two response maps. -/
noncomputable def responseMapPair (A B : H →L[ℝ] E) : H →L[ℝ] H :=
  (1/2:ℝ) • ((adjoint A).comp B+(adjoint B).comp A)

omit [FiniteDimensional ℝ H] in
theorem norm_responseMapPair_le (A B : H →L[ℝ] E) :
    ‖responseMapPair A B‖≤‖A‖*‖B‖ := by
  rw [responseMapPair,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ))]
  have h₁ := opNorm_comp_le (adjoint A) B
  have h₂ := opNorm_comp_le (adjoint B) A
  rw [LinearIsometryEquiv.norm_map] at h₁ h₂
  have h₃ := norm_add_le ((adjoint A).comp B) ((adjoint B).comp A)
  nlinarith

omit [FiniteDimensional ℝ H] in
theorem inner_responseMapPair (A B : H →L[ℝ] E) (x y : H) :
    ⟪responseMapPair A B x,y⟫=(1/2:ℝ)*(⟪B x,A y⟫+⟪A x,B y⟫) := by
  simp only [responseMapPair,_root_.smul_apply,_root_.add_apply,real_inner_smul_left,
    inner_add_left,comp_apply,adjoint_inner_left]

theorem responseMapPair_symm (A B : H →L[ℝ] E) (x y : H) :
    ⟪responseMapPair A B x,y⟫=⟪x,responseMapPair A B y⟫ := by
  rw [inner_responseMapPair,show ⟪x,responseMapPair A B y⟫=⟪responseMapPair A B y,x⟫ from real_inner_comm _ _,
    inner_responseMapPair,show ⟪B y,A x⟫=⟪A x,B y⟫ from real_inner_comm _ _,
    show ⟪A y,B x⟫=⟪B x,A y⟫ from real_inner_comm _ _]
  ring

theorem inner_responseMapPair_self (A B : H →L[ℝ] E) (x : H) :
    ⟪x,responseMapPair A B x⟫=⟪A x,B x⟫ := by
  rw [show ⟪x,responseMapPair A B x⟫=⟪responseMapPair A B x,x⟫ from real_inner_comm _ _,
    inner_responseMapPair,show ⟪B x,A x⟫=⟪A x,B x⟫ from real_inner_comm _ _]
  ring

/-- Deterministic multiplication by a bounded scalar field on a finite weighted
response space, expressed in the weighted Euclidean representation. -/
noncomputable def responseMultiplier {J : Type} [Fintype J] (w : J→ℝ) :
    ResponseDirectSum (fun _ : J=>ℝ) →L[ℝ] ResponseDirectSum (fun _ : J=>ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := fun x=>WithLp.toLp 2 (fun j=>w j*x j)
    map_add' := by intro x y; ext j; simp [mul_add]
    map_smul' := by intro c x; ext j; simp [mul_left_comm] }

theorem responseMultiplier_apply {J : Type} [Fintype J] (w : J→ℝ)
    (x : ResponseDirectSum (fun _ : J=>ℝ)) (j : J) : responseMultiplier w x j=w j*x j := rfl

theorem norm_responseMultiplier_le {J : Type} [Fintype J] (w : J→ℝ) {C : ℝ} (hC : 0≤C)
    (hw : ∀ j,|w j|≤C) : ‖responseMultiplier w‖≤C := by
  apply (responseMultiplier w).opNorm_le_bound hC
  intro x
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_sq_responseDirectSum,mul_pow,norm_sq_responseDirectSum,mul_sum]
  apply sum_le_sum
  intro j _
  rw [responseMultiplier_apply,Real.norm_eq_abs,abs_mul,mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (hw j) 2) (sq_nonneg _)

end OrientedLines.Analysis

namespace OrientedLines
open Analysis Discrete ContinuousLinearMap
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {K : Type*} {I E : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 1500000 in
/-- A single-cell replacement for an inner product of two deterministic
contractions of the augmented response. Taking one contraction to extract the
constant component also includes linear response functionals. -/
theorem exists_single_cell_map_pair_replacement (e : ℕ≃LineIndex dfix)
    (m₀ : StreamMultipliers dfix (2*Real.pi)) (U : Box 3) (hU : 0<U.volume)
    {ν V : ℝ} (hν : 1≤ν) (hV : 0≤V) (hm₀ : ∀ i j,‖m₀ i j‖^2≤V)
    (s : Axis→ℝ)
    (a : K→lp (fun _ : LineIndex dfix=>ℝ) 2)
    (hA₂ : ∀ k,‖a k‖^2≤1) {η : ℝ} (hη : 0≤η)
    (hA : ∀ k b,|a k b|≤η)
    (hcancel : ∀ k (p : ↥U.plaquettes),⟪a k,streamLineCoeffs m₀ p.val.1 p.val.2.1 p.val.2.2⟫=0)
    (R A S : ℝ) (hR : 1≤R) (hA₀ : 0≤A) (hηR : η≤A/R)
    (hS : 100000000≤S) (hνS : ν≤S) (hVS : V≤S) (hAS : A≤S)
    (hs : ∀ i,1≤s i ∧ s i≤S) :
    let μ := environmentLaw dfix
    let ρ := Measure.infinitePi fun _ : ℕ=>gaussianReal 0 1
    let Z := fun (ω : Environment dfix) k=>lineField dfix (a k) ω
    ∃ G : (ℕ→ℝ)→K→ℝ, HasGaussianLaw G ρ ∧
      (∀ k,(∫ z,G z k ∂ρ)=0) ∧ (∀ k l,(∫ z,G z k*G z l ∂ρ)=⟪a k,a l⟫) ∧
      (∀ (p : MvPolynomial K ℝ) (d b₀ : ℕ) (_hd : 1≤d) (_hp : p.totalDegree≤d)
        (_hcoeff : coeffAbsSum p≤S^b₀) (_hdS : (d:ℝ)+2≤S),
        |(∫ ω,eval (Z ω) p ∂μ)-(∫ z,eval (G z) p ∂ρ)|≤S^(b₀+3300*(d+2))*R^(-(1:ℝ)/2)) ∧
      ∀ (p₀ q₀ : I→Axis→ℝ) (_hc : ∑ l,((∑ i,p₀ l i^2)+(∑ i,q₀ l i^2))≤1)
        (p : MvPolynomial K ℝ) (d b₀ : ℕ) (_hd : 1≤d) (_hp : p.totalDegree≤d)
        (_hcoeff : coeffAbsSum p≤S^b₀) (_hdS : (d:ℝ)+2≤S)
        (L M : ConstantResponseSpace (ResponseDirectSum (fun _ : I=>U.ResponseSpace)) →L[ℝ] E)
        (_hL : ‖L‖≤1) (_hM : ‖M‖≤1),
      let P : I→Datum 3 := fun l=>(fun i=>p₀ l i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q₀ l i)
      let Y := fun (ω : Environment dfix)=>WithLp.toLp 2 (fun l=>transformedMinimizer
        (U.responseVariations ν) (U.responseBase ν (P l)) (1+U.responseCoefficient ν (multiplierPlaquette m₀ ω)))
      let X := fun ω=>⟪L (constantResponseDatum (Y ω)),M (constantResponseDatum (Y ω))⟫
      |(∫ ω,X ω*eval (Z ω) p ∂μ)-(∫ ω,X ω ∂μ)*(∫ z,eval (G z) p ∂ρ)|≤
        S^(b₀+3300*(d+2))*R^(-(1:ℝ)/2) := by
  dsimp only
  obtain ⟨G,hLaw,hmean,hcov,hrep⟩ := exists_single_cell_replacement (I:=I) e m₀ U hU hν hV hm₀
    s a hA₂ hη hA hcancel R A S hR hA₀ hηR hS hνS hVS hAS hs
  refine ⟨G,hLaw,hmean,hcov,?_,?_⟩
  · intro p d b₀ hd hp hcoeff hdS
    have h := hrep 0 0 (by simp) p d b₀ 0 hd hp hcoeff hdS
      constantResponseProjection norm_constantResponseProjection_le constantResponseProjection_symm 0 (by simp)
    simpa only [inner_constantResponseProjection,sub_zero,one_mul,integral_const,probReal_univ,
      one_smul,add_zero] using h
  intro p₀ q₀ hc p d b₀ hd hp hcoeff hdS L M hL hM
  have hnorm : ‖responseMapPair L M‖≤1 := (norm_responseMapPair_le L M).trans
    (by simpa using mul_le_mul hL hM (norm_nonneg M) zero_le_one)
  have h := hrep p₀ q₀ hc p d b₀ 0 hd hp hcoeff hdS (responseMapPair L M) hnorm
    (responseMapPair_symm L M) 0 (by simp)
  simpa only [inner_responseMapPair_self,sub_zero,add_zero] using h

end OrientedLines

namespace OrientedLines.Discrete.Box
open Analysis
variable {I : Type} [Fintype I] [DecidableEq I] (U : Box 3)

noncomputable def scaledPotentialComponent (ν R : ℝ) (i : I) :
    ConstantResponseSpace (ResponseDirectSum (fun _ : I=>U.ResponseSpace)) →L[ℝ] U.VertexSpace :=
  (1/2:ℝ) • ((U.responsePotentialU ν R).comp
    ((PiLp.proj 2 (fun _ : I=>U.ResponseSpace) i).comp
      (PiLp.proj 2 (ConstantResponseFamily (ResponseDirectSum (fun _ : I=>U.ResponseSpace))) true)))

omit [DecidableEq I] in
theorem scaledPotentialComponent_apply (ν R : ℝ) (i : I)
    (z : ConstantResponseSpace (ResponseDirectSum (fun _ : I=>U.ResponseSpace))) :
    U.scaledPotentialComponent ν R i z=(1/2:ℝ) • U.responsePotentialU ν R (z true i) := rfl

theorem norm_scaledPotentialComponent_le (hU : 0<U.volume) {ν R : ℝ}
    (hν : 1≤ν) (hR : 1≤R) (hsize : (U.size 0:ℝ)≤R) (i : I) :
    ‖U.scaledPotentialComponent ν R i‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [scaledPotentialComponent_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ)),one_mul]
  have h₁ := (U.responsePotentialU ν R).le_opNorm (z true i)
  have h₂ := U.norm_responsePotentialU_le 0 hU hν hR hsize
  have h₃ := norm_proj_responseDirectSum_le (fun _ : I=>U.ResponseSpace) i (z true)
  have h₄ := norm_proj_responseDirectSum_le (ConstantResponseFamily (ResponseDirectSum (fun _ : I=>U.ResponseSpace))) true z
  nlinarith [mul_le_mul h₂ (h₃.trans h₄) (norm_nonneg _) (show 0≤(2:ℝ) by norm_num)]

omit [DecidableEq I] in
theorem scaledPotentialComponent_constantResponseDatum (ν R : ℝ) (i : I)
    (z : ResponseDirectSum (fun _ : I=>U.ResponseSpace)) :
    U.scaledPotentialComponent ν R i (constantResponseDatum z)=(1/2:ℝ) • U.responsePotentialU ν R (z i) := rfl

end OrientedLines.Discrete.Box

namespace OrientedLines
open Analysis Discrete ContinuousLinearMap
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {K : Type*} {I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

set_option maxHeartbeats 1500000 in
/-- Replacement estimate for every weighted pairing of the actual normalized
minimizing potentials, with weights bounded by one. The Gaussian vector is
common to all pairs and all bounded deterministic weights. -/
theorem exists_single_cell_potential_replacement (e : ℕ≃LineIndex dfix)
    (m₀ : StreamMultipliers dfix (2*Real.pi)) (U : Box 3) (hU : 0<U.volume)
    {ν V : ℝ} (hν : 1≤ν) (hV : 0≤V) (hm₀ : ∀ i j,‖m₀ i j‖^2≤V)
    (s : Axis→ℝ)
    (a : K→lp (fun _ : LineIndex dfix=>ℝ) 2)
    (hA₂ : ∀ k,‖a k‖^2≤1) {η : ℝ} (hη : 0≤η)
    (hA : ∀ k b,|a k b|≤η)
    (hcancel : ∀ k (p : ↥U.plaquettes),⟪a k,streamLineCoeffs m₀ p.val.1 p.val.2.1 p.val.2.2⟫=0)
    (R A S : ℝ) (hR : 1≤R) (hsize : (U.size 0:ℝ)≤R) (hA₀ : 0≤A) (hηR : η≤A/R)
    (hS : 100000000≤S) (hνS : ν≤S) (hVS : V≤S) (hAS : A≤S)
    (hs : ∀ i,1≤s i ∧ s i≤S) :
    let μ := environmentLaw dfix
    let ρ := Measure.infinitePi fun _ : ℕ=>gaussianReal 0 1
    let Z := fun (ω : Environment dfix) k=>lineField dfix (a k) ω
    ∃ G : (ℕ→ℝ)→K→ℝ, HasGaussianLaw G ρ ∧
      (∀ k,(∫ z,G z k ∂ρ)=0) ∧ (∀ k l,(∫ z,G z k*G z l ∂ρ)=⟪a k,a l⟫) ∧
      (∀ (p : MvPolynomial K ℝ) (d b₀ : ℕ) (_hd : 1≤d) (_hp : p.totalDegree≤d)
        (_hcoeff : coeffAbsSum p≤S^b₀) (_hdS : (d:ℝ)+2≤S),
        |(∫ ω,eval (Z ω) p ∂μ)-(∫ z,eval (G z) p ∂ρ)|≤S^(b₀+3300*(d+2))*R^(-(1:ℝ)/2)) ∧
      ∀ (p₀ q₀ : I→Axis→ℝ) (_hc : ∑ l,((∑ i,p₀ l i^2)+(∑ i,q₀ l i^2))≤1)
        (p : MvPolynomial K ℝ) (d b₀ : ℕ) (_hd : 1≤d) (_hp : p.totalDegree≤d)
        (_hcoeff : coeffAbsSum p≤S^b₀) (_hdS : (d:ℝ)+2≤S)
        (i j : I) (w : ↥U.vertices→ℝ) (_hw : ∀ x,|w x|≤1),
      let P : I→Datum 3 := fun l=>(fun i=>p₀ l i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q₀ l i)
      let u := fun (ω : Environment dfix) l x=>(U.minimisingPotential hU (fun _ _=> (show 0<ν by linarith))
        (multiplierPlaquette m₀ ω) (P l) : Site 3→ℝ) x/R
      let X := fun ω=>⟪U.weightedVertexRestrict (u ω i),responseMultiplier w (U.weightedVertexRestrict (u ω j))⟫
      |(∫ ω,X ω*eval (Z ω) p ∂μ)-(∫ ω,X ω ∂μ)*(∫ z,eval (G z) p ∂ρ)|≤
        4*S^(b₀+3300*(d+2))*R^(-(1:ℝ)/2) := by
  dsimp only
  obtain ⟨G,hLaw,hmean,hcov,hpoly,hrep⟩ := exists_single_cell_map_pair_replacement (I:=I) (E:=U.VertexSpace)
    e m₀ U hU hν hV hm₀ s a hA₂ hη hA hcancel R A S hR hA₀ hηR hS hνS hVS hAS hs
  refine ⟨G,hLaw,hmean,hcov,hpoly,?_⟩
  intro p₀ q₀ hc p d b₀ hd hp hcoeff hdS i j w hw
  let L := U.scaledPotentialComponent ν R i
  let M := (responseMultiplier w).comp (U.scaledPotentialComponent ν R j)
  have hL : ‖L‖≤1 := U.norm_scaledPotentialComponent_le hU hν hR hsize i
  have hM : ‖M‖≤1 := by
    refine (opNorm_comp_le _ _).trans ?_
    calc
      _ ≤ 1*1 := mul_le_mul (norm_responseMultiplier_le w zero_le_one hw)
        (U.norm_scaledPotentialComponent_le hU hν hR hsize j)
        (norm_nonneg (U.scaledPotentialComponent ν R j)) zero_le_one
      _ = _ := by ring
  have h := hrep p₀ q₀ hc p d b₀ hd hp hcoeff hdS L M hL hM
  dsimp only at h
  simp only [L,M,comp_apply,U.scaledPotentialComponent_constantResponseDatum,map_smul,real_inner_smul_left,
    real_inner_smul_right] at h
  simp only [U.responsePotentialU_minimiser 0 hU (show 0<ν by linarith) (show 0<R by linarith)] at h
  let P : I→Datum 3 := fun l=>(fun i=>p₀ l i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q₀ l i)
  let u := fun (ω : Environment dfix) l x=>(U.minimisingPotential hU (fun _ _=> (show 0<ν by linarith))
        (multiplierPlaquette m₀ ω) (P l) : Site 3→ℝ) x/R
  have hu (ω : Environment dfix) (l : I) :
      R⁻¹ • U.weightedVertexRestrict (U.minimisingPotential hU (fun _ _=> (show 0<ν by linarith))
        (multiplierPlaquette m₀ ω) (P l) : Site 3→ℝ) = U.weightedVertexRestrict (u ω l) := by
    rw [←map_smul]
    congr 1
    funext x
    simp [u,div_eq_mul_inv,mul_comm]
  dsimp only [P] at hu
  simp_rw [hu] at h
  let X := fun ω=>⟪U.weightedVertexRestrict (u ω i),responseMultiplier w (U.weightedVertexRestrict (u ω j))⟫
  let Z := fun (ω : Environment dfix) k=>lineField dfix (a k) ω
  let μ := environmentLaw dfix
  let ρ := Measure.infinitePi fun _ : ℕ=>gaussianReal 0 1
  change |(∫ ω,(1/2:ℝ)*((1/2:ℝ)*X ω)*eval (Z ω) p ∂μ)-
    (∫ ω,(1/2:ℝ)*((1/2:ℝ)*X ω) ∂μ)*(∫ z,eval (G z) p ∂ρ)|≤_ at h
  simp_rw [←mul_assoc,show (1/2:ℝ)*(1/2)=1/4 by norm_num,mul_assoc (1/4:ℝ),integral_const_mul,
    mul_assoc (1/4:ℝ),←mul_sub,abs_mul,abs_of_nonneg (by norm_num : 0≤(1/4:ℝ))] at h
  change |(∫ ω,X ω*eval (Z ω) p ∂μ)-(∫ ω,X ω ∂μ)*(∫ z,eval (G z) p ∂ρ)|≤_
  nlinarith

end OrientedLines

namespace OrientedLines.Discrete.Box
open Analysis
variable (U : Box 3)

/-- The response multiplier represents exactly the weighted spatial pairing. -/
theorem inner_weightedVertexRestrict_responseMultiplier (f g : Site 3→ℝ)
    (w : ↥U.vertices→ℝ) :
    ⟪U.weightedVertexRestrict f,responseMultiplier w (U.weightedVertexRestrict g)⟫=
      (∑ x : ↥U.vertices,U.vertexWeight x.val*f x.val*w x*g x.val)/(U.volume:ℝ) := by
  rw [PiLp.inner_apply,Finset.sum_div]
  apply sum_congr rfl
  intro x _
  simp only [responseMultiplier_apply,weightedVertexRestrict,LinearMap.coe_mk,AddHom.coe_mk,
    PiLp.toLp_apply,RCLike.inner_apply,conj_trivial]
  rw [show w x*(U.vertexScale x*g x.val)*(U.vertexScale x*f x.val)=U.vertexScale x*f x.val*(w x*(U.vertexScale x*g x.val)) by ring]
  unfold vertexScale
  rw [show ∀ a b c d : ℝ,a*b*(c*(a*d))=a^2*b*c*d by intro a b c d; ring]
  rw [Real.sq_sqrt (by positivity [U.vertexWeight_pos x.val])]
  ring

end OrientedLines.Discrete.Box

namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

/-- Fourth moments of the minimizing potentials follow from the bounded
potential response map and the square-integrable coarse energy. -/
theorem memLp_cutoff_normalized_potential_four
    (U : Box 3) (hU : 0<U.volume) (m₀ : StreamMultipliers dfix (2*Real.pi))
    {ν R : ℝ} (hν : 1≤ν) (hR : 1≤R) (hsize : (U.size 0:ℝ)≤R)
    (P : Datum 3) (x : ↥U.vertices) :
    MemLp (fun ω=>(U.minimisingPotential hU (fun _ _=> (show 0<ν by linarith))
      (multiplierPlaquette m₀ ω) P : Site 3→ℝ) x.val/R) 4 (environmentLaw dfix) := by
  let μ := environmentLaw dfix
  let U₀ := fun ω=>(U.minimisingPotential hU (fun _ _=> (show 0<ν by linarith))
      (multiplierPlaquette m₀ ω) P : Site 3→ℝ)
  let F := fun ω=>U₀ ω x.val/R
  let E := fun ω=>U.coarseForm (fun _ _=>ν) (multiplierPlaquette m₀ ω) P.1 P.2
  have hE : MemLp E 2 μ := U.memLp_coarseForm_two (fun _ _=>by linarith) (measurable_multiplierPlaquette m₀)
    (memLp_multiplierPlaquette_four m₀) P
  have hF : Measurable F :=
    (U.measurable_minimisingPotential_apply hU (fun _ _=>by linarith) (measurable_multiplierPlaquette m₀) P x.val).div_const _
  have hbound (ω : Environment dfix) : (F ω)^2≤(4/(U.vertexScale x)^2)*E ω := by
    let Y := transformedMinimizer (U.responseVariations ν) (U.responseBase ν P)
      (1+U.responseCoefficient ν (multiplierPlaquette m₀ ω))
    have h := U.responsePotentialU_minimiser 0 hU (show 0<ν by linarith) (show 0<R by linarith)
      (multiplierPlaquette m₀ ω) P
    have h' := (U.responsePotentialU ν R).le_opNorm Y
    have hL := U.norm_responsePotentialU_le 0 hU hν hR hsize
    have h₂ : ‖U.responsePotentialU ν R Y‖≤2*‖Y‖ := h'.trans
      (mul_le_mul_of_nonneg_right hL (norm_nonneg _))
    have hcoord := norm_proj_responseDirectSum_le (fun _ : ↥U.vertices=>ℝ) x (U.responsePotentialU ν R Y)
    have hx : (U.responsePotentialU ν R Y) x=U.vertexScale x*F ω := by
      change (U.responsePotentialU ν R Y) x=_
      rw [show U.responsePotentialU ν R Y=R⁻¹ • U.weightedVertexRestrict (U₀ ω) from h]
      change R⁻¹*(U.vertexScale x*U₀ ω x.val)=U.vertexScale x*F ω
      dsimp [F]
      ring
    rw [hx,Real.norm_eq_abs,abs_mul,abs_of_pos (U.vertexScale_pos hU x)] at hcoord
    have hh := pow_le_pow_left₀ (mul_nonneg (U.vertexScale_pos hU x).le (abs_nonneg _)) (hcoord.trans h₂) 2
    rw [mul_pow,sq_abs,mul_pow,show (2:ℝ)^2=4 by norm_num,←U.coarseForm_eq_response_norm_sq hU (show 0<ν by linarith)] at hh
    change (U.vertexScale x)^2*(F ω)^2≤4*E ω at hh
    rw [div_eq_mul_inv,mul_comm 4,mul_assoc,←div_eq_inv_mul]
    exact (le_div_iff₀ (pow_pos (U.vertexScale_pos hU x) 2)).2 (by simpa [mul_comm] using hh)
  have h2 : MemLp (fun ω=>(F ω)^2) 2 μ := by
    refine (hE.const_mul (4/(U.vertexScale x)^2)).mono' (hF.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω=>?_ )
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hbound ω
  rw [←integrable_norm_rpow_iff hF.aestronglyMeasurable (by norm_num) (by norm_num)]
  have hI := h2.integrable_norm_pow (by norm_num : 2≠0)
  have hh : Integrable (fun ω=>(F ω)^4) μ := by
    simpa only [Real.norm_eq_abs,sq_abs,←pow_mul,show 2*2=4 by norm_num,
      (show Even 4 by decide : Even (4:ℕ)).pow_abs] using hI
  have he : (fun ω=>‖F ω‖ ^ (4:ℝ≥0∞).toReal) = fun ω=>F ω^4 := by
    funext ω
    rw [Real.norm_eq_abs]
    norm_num [Real.rpow_natCast]
    exact (show Even 4 by decide : Even (4:ℕ)).pow_abs _
  rw [he]
  exact hh

end OrientedLines

namespace OrientedLines.Analysis
variable {Ω Ω' J X : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    [Fintype J] [Fintype X] {μ : Measure Ω} {ρ : Measure Ω'}

/-- Sum the single-cell replacement errors in a finite spatial expansion.
The error depends on the sum of the absolute profile coefficients, not on
the number of spatial points. -/
theorem abs_integral_profile_product_split_le
    (w : X→ℝ) (t : J→ℝ) (v : J→Ω→X→ℝ) (z : J→Ω→ℝ) (g : J→Ω'→ℝ)
    {ε : ℝ} (_hε : 0≤ε)
    (hI : ∀ a b,Integrable (fun ω=>(∑ x,w x*v a ω x*v b ω x)*z a ω*z b ω) μ)
    (hV : ∀ a b,Integrable (fun ω=>∑ x,w x*v a ω x*v b ω x) μ)
    (hG : ∀ a b,Integrable (fun γ=>g a γ*g b γ) ρ)
    (hrep : ∀ a b,|(∫ ω,(∑ x,w x*v a ω x*v b ω x)*z a ω*z b ω ∂μ)-
      (∫ ω,∑ x,w x*v a ω x*v b ω x ∂μ)*(∫ γ,g a γ*g b γ ∂ρ)|≤ε) :
    |(∫ ω,∑ x,w x*(∑ a,t a*v a ω x*z a ω)^2 ∂μ)-
      (∫ ω,∫ γ,∑ x,w x*(∑ a,t a*v a ω x*g a γ)^2 ∂ρ ∂μ)|≤
        (∑ a,|t a|)^2*ε := by
  let B := fun a b ω=>∑ x,w x*v a ω x*v b ω x
  have hexp (ω : Ω) (c : J→ℝ) :
      (∑ x,w x*(∑ a,t a*v a ω x*c a)^2)=
      ∑ a,∑ b,t a*t b*(B a b ω*c a*c b) := by
    simp_rw [pow_two,sum_mul,mul_sum]
    rw [sum_comm (f:=fun x a=>∑ b,w x*(t a*v a ω x*c a*(t b*v b ω x*c b)))]
    apply sum_congr rfl
    intro a _
    rw [sum_comm]
    apply sum_congr rfl
    intro b _
    dsimp only [B]
    rw [sum_mul,sum_mul,mul_sum]
    apply sum_congr rfl
    intro x _
    ring
  simp_rw [hexp]
  have hI' (a b : J) : Integrable (fun ω=>t a*t b*(B a b ω*z a ω*z b ω)) μ :=
    (hI a b).const_mul _
  have hG' (ω : Ω) (a b : J) : Integrable (fun γ=>t a*t b*(B a b ω*g a γ*g b γ)) ρ := by
    have h := (hG a b).const_mul (t a*t b*B a b ω)
    exact h.congr (Eventually.of_forall fun γ=>by ring)
  have hinner (ω : Ω) :
      (∫ γ,∑ a,∑ b,t a*t b*(B a b ω*g a γ*g b γ) ∂ρ)=
      ∑ a,∑ b,t a*t b*(B a b ω*(∫ γ,g a γ*g b γ ∂ρ)) := by
    rw [integral_finsetSum _ (fun a _=>integrable_finsetSum _ (fun b _=>hG' ω a b))]
    simp_rw [integral_finsetSum _ (fun b _=>hG' ω _ b)]
    simp_rw [mul_assoc (B _ _ ω),integral_const_mul]
  simp_rw [hinner]
  have hJ (a b : J) : Integrable (fun ω=>t a*t b*(B a b ω*(∫ γ,g a γ*g b γ ∂ρ))) μ :=
    ((hV a b).mul_const _).const_mul _
  rw [integral_finsetSum _ (fun a _=>integrable_finsetSum _ (fun b _=>hI' a b)),
    integral_finsetSum _ (fun a _=>integrable_finsetSum _ (fun b _=>hJ a b))]
  simp_rw [integral_finsetSum _ (fun b _=>hI' _ b),integral_finsetSum _ (fun b _=>hJ _ b),
    integral_const_mul,integral_mul_const,←sum_sub_distrib,←mul_sub]
  calc
    _ ≤ ∑ a,|∑ b,t a*t b*((∫ ω,B a b ω*z a ω*z b ω ∂μ)-
      (∫ ω,B a b ω ∂μ)*(∫ γ,g a γ*g b γ ∂ρ))| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ a,∑ b,|t a| * |t b| * ε := by
      apply sum_le_sum
      intro a _
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun b _=>?_ )
      rw [abs_mul,abs_mul]
      exact mul_le_mul_of_nonneg_left (hrep a b) (mul_nonneg (abs_nonneg _) (abs_nonneg _))
    _ = _ := by simp_rw [←sum_mul,←mul_sum]; rw [←sum_mul]; ring

end OrientedLines.Analysis

namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {K : Type*} {I J : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I] [Fintype J]

set_option maxHeartbeats 2000000 in
/-- The finite-profile replacement estimate for the squared product in
(projerr), expressed as a finite sum of weighted minimizing potentials
times polynomials. The error uses the sum of the absolute profile coefficients. -/
theorem exists_single_cell_finite_profile_replacement (e : ℕ≃LineIndex dfix)
    (m₀ : StreamMultipliers dfix (2*Real.pi)) (U : Box 3) (hU : 0<U.volume)
    {ν V : ℝ} (hν : 1≤ν) (hV : 0≤V) (hm₀ : ∀ i j,‖m₀ i j‖^2≤V)
    (s : Axis→ℝ)
    (a : K→lp (fun _ : LineIndex dfix=>ℝ) 2)
    (hA₂ : ∀ k,‖a k‖^2≤1) {η : ℝ} (hη : 0≤η)
    (hA : ∀ k b,|a k b|≤η)
    (hcancel : ∀ k (p : ↥U.plaquettes),⟪a k,streamLineCoeffs m₀ p.val.1 p.val.2.1 p.val.2.2⟫=0)
    (R A S : ℝ) (hR : 1≤R) (hsize : (U.size 0:ℝ)≤R) (hA₀ : 0≤A) (hηR : η≤A/R)
    (hS : 100000000≤S) (hνS : ν≤S) (hVS : V≤S) (hAS : A≤S)
    (hs : ∀ i,1≤s i ∧ s i≤S) :
    let μ := environmentLaw dfix
    let ρ := Measure.infinitePi fun _ : ℕ=>gaussianReal 0 1
    let Z := fun (ω : Environment dfix) k=>lineField dfix (a k) ω
    ∃ G : (ℕ→ℝ)→K→ℝ, HasGaussianLaw G ρ ∧
      (∀ k,(∫ z,G z k ∂ρ)=0) ∧ (∀ k l,(∫ z,G z k*G z l ∂ρ)=⟪a k,a l⟫) ∧
      (∀ (p : MvPolynomial K ℝ) (d b₀ : ℕ) (_hd : 1≤d) (_hp : p.totalDegree≤d)
        (_hcoeff : coeffAbsSum p≤S^b₀) (_hdS : (d:ℝ)+2≤S),
        |(∫ ω,eval (Z ω) p ∂μ)-(∫ z,eval (G z) p ∂ρ)|≤S^(b₀+3300*(d+2))*R^(-(1:ℝ)/2)) ∧
      ∀ (p₀ q₀ : I→Axis→ℝ) (_hc : ∑ l,((∑ i,p₀ l i^2)+(∑ i,q₀ l i^2))≤1)
        (p : J→MvPolynomial K ℝ) (d b₀ : ℕ) (_hd : 1≤d) (_hp : ∀ j,(p j).totalDegree≤d)
        (_hcoeff : ∀ j,coeffAbsSum (p j)≤S^b₀) (_hdS : (2*d:ℝ)+2≤S)
        (l : J→I) (w : J→↥U.vertices→ℝ) (_hw : ∀ j x,|w j x|≤1) (t : J→ℝ),
      let P : I→Datum 3 := fun l=>(fun i=>p₀ l i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q₀ l i)
      let u := fun (ω : Environment dfix) l x=>(U.minimisingPotential hU (fun _ _=> (show 0<ν by linarith))
        (multiplierPlaquette m₀ ω) (P l) : Site 3→ℝ) x/R
      let W := fun (x : ↥U.vertices)=>U.vertexWeight x.val/(U.volume:ℝ)
      |(∫ ω,∑ x:↥U.vertices,W x*(∑ j,t j*w j x*u ω (l j) x.val*eval (Z ω) (p j))^2 ∂μ)-
        (∫ ω,∫ γ,∑ x:↥U.vertices,W x*(∑ j,t j*w j x*u ω (l j) x.val*eval (G γ) (p j))^2 ∂ρ ∂μ)|≤
        (∑ j,|t j|)^2*(4*S^(b₀+b₀+3300*(2*d+2))*R^(-(1:ℝ)/2)) := by
  dsimp only
  obtain ⟨G,hLaw,hmean,hcov,hpoly,hrep⟩ := exists_single_cell_potential_replacement (I:=I)
    e m₀ U hU hν hV hm₀ s a hA₂ hη hA hcancel R A S hR hsize hA₀ hηR hS hνS hVS hAS hs
  refine ⟨G,hLaw,hmean,hcov,hpoly,?_⟩
  intro p₀ q₀ hc p d b₀ hd hp hcoeff hdS l w hw t
  let P : I→Datum 3 := fun l=>(fun i=>p₀ l i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q₀ l i)
  let u := fun (ω : Environment dfix) l x=>(U.minimisingPotential hU (fun _ _=> (show 0<ν by linarith))
      (multiplierPlaquette m₀ ω) (P l) : Site 3→ℝ) x/R
  let W := fun (x : ↥U.vertices)=>U.vertexWeight x.val/(U.volume:ℝ)
  let v := fun (j : J) ω (x : ↥U.vertices)=>w j x*u ω (l j) x.val
  let μ := environmentLaw dfix
  let ρ := Measure.infinitePi fun _ : ℕ=>gaussianReal 0 1
  let Z := fun (ω : Environment dfix) k=>lineField dfix (a k) ω
  let z := fun j ω=>eval (Z ω) (p j)
  let g := fun j γ=>eval (G γ) (p j)
  have hD (i j : J) : (p i*p j).totalDegree≤2*d :=
    (totalDegree_mul _ _).trans (by have hi := hp i; have hj := hp j; omega)
  have hC (i j : J) : coeffAbsSum (p i*p j)≤S^(b₀+b₀) := by
    rw [pow_add]
    exact (coeffAbsSum_mul_le _ _).trans
      (mul_le_mul (hcoeff i) (hcoeff j) (coeffAbsSum_nonneg _) (by positivity))
  have hv (j : J) (x : ↥U.vertices) : MemLp (fun ω=>v j ω x) 4 μ :=
    (memLp_cutoff_normalized_potential_four U hU m₀ hν hR hsize (P (l j)) x).const_mul _
  have hB (i j : J) : MemLp (fun ω=>∑ x:↥U.vertices,W x*v i ω x*v j ω x) 2 μ := by
    have hh (x : ↥U.vertices) : MemLp (fun ω=>W x*v i ω x*v j ω x) 2 μ := by
      let : ENNReal.HolderTriple 4 4 2 := ⟨by
        rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 2,
          ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
          ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
          ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
        norm_num⟩
      have h : MemLp (fun ω=>v i ω x*v j ω x) 2 μ := (hv j x).mul' (r:=2) (hv i x)
      exact (memLp_congr_ae (Eventually.of_forall fun ω=>by simp [mul_assoc])).1 (h.const_mul (W x))
    have h := memLp_finsetSum univ (fun x _=>hh x)
    simpa only [Finset.sum_apply] using h
  have hZ (k : K) : HasSubgaussianMGF (fun ω=>Z ω k) 1 μ := hasSubgaussianMGF_lineField_unit _ (hA₂ k)
  have hexp : Real.exp 2≤S := by
    have hh : Real.exp (1/2:ℝ)≤2 := by
      have h := Real.exp_bound_div_one_sub_of_interval (x:=1/2) (by norm_num) (by norm_num)
      norm_num at h ⊢
      exact h
    have h : Real.exp 1≤4 := by rw [show (1:ℝ)=1/2+1/2 by norm_num,Real.exp_add]; nlinarith [Real.exp_pos (1/2)]
    have h' : Real.exp 2≤16 := by rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]; nlinarith [Real.exp_pos 1]
    linarith
  have hz (i j : J) : MemLp (fun ω=>z i ω*z j ω) 2 μ := by
    have h := (lpNorm_polynomial_le_of_subgaussian Z hZ (p i*p j) (2*d) (b₀+b₀) 2
      (by omega) (hD i j) (by omega) (by linarith : 2≤S) (by push_cast; linarith)
      (by norm_num; nlinarith) hexp (hC i j)).1
    simpa only [map_mul,Nat.cast_ofNat,z] using h
  have hG (i j : J) : Integrable (fun γ=>g i γ*g j γ) ρ := by
    -- Gaussian coordinates have all finite moments; we use the polynomial moment estimate.
    have hGk (k : K) : HasSubgaussianMGF (fun γ=>G γ k) 1 ρ := by
      have h := hLaw.eval k
      have hm := hmean k
      have hv : Var[fun γ=>G γ k;ρ]≤1 := by
        rw [variance_eq_integral h.aemeasurable,hm]
        simp only [sub_zero,pow_two,hcov,real_inner_self_eq_norm_sq]
        simpa only [pow_two] using hA₂ k
      let v : NNReal := (Var[fun γ=>G γ k;ρ]).toNNReal
      have hv₀ : (v:ℝ)≤1 := by
        dsimp [v]
        exact max_le hv (by norm_num)
      have hm' : ρ.map (fun γ=>G γ k)=gaussianReal 0 v := by
        rw [h.map_eq_gaussianReal,hm]
      refine ⟨fun t=>?_,fun t=>?_⟩
      · rw [←mgf_pos_iff,mgf_gaussianReal hm']
        exact Real.exp_pos _
      · rw [mgf_gaussianReal hm']
        apply Real.exp_le_exp.mpr
        simp only [zero_mul,zero_add,NNReal.coe_one]
        gcongr
    have h := (lpNorm_polynomial_le_of_subgaussian G hGk (p i*p j) (2*d) (b₀+b₀) 1
      (by omega) (hD i j) (by omega) (by linarith : 2≤S) (by push_cast; linarith)
      (by norm_num; rw [abs_of_pos (by linarith : 0<S)]; linarith) hexp (hC i j)).1
    exact (by simpa only [map_mul,Nat.cast_one,g] using h.integrable (by norm_num))
  have hI (i j : J) : Integrable (fun ω=>(∑ x:↥U.vertices,W x*v i ω x*v j ω x)*z i ω*z j ω) μ := by
    have h := (hB i j).integrable_mul (hz i j)
    exact h.congr (Eventually.of_forall fun ω=>by simp only [Pi.mul_apply]; ring)
  have hV' (i j : J) : Integrable (fun ω=>∑ x:↥U.vertices,W x*v i ω x*v j ω x) μ :=
    (hB i j).integrable (by norm_num)
  let ε := 4*S^(b₀+b₀+3300*(2*d+2))*R^(-(1:ℝ)/2)
  have hrep' (i j : J) :
      |(∫ ω,(∑ x:↥U.vertices,W x*v i ω x*v j ω x)*z i ω*z j ω ∂μ)-
      (∫ ω,∑ x:↥U.vertices,W x*v i ω x*v j ω x ∂μ)*(∫ γ,g i γ*g j γ ∂ρ)|≤ε := by
    have h := hrep p₀ q₀ hc (p i*p j) (2*d) (b₀+b₀) (by omega) (hD i j) (hC i j)
      (by push_cast; linarith) (l i) (l j) (fun x=>w i x*w j x)
      (fun x=>by rw [abs_mul]; exact (mul_le_mul (hw i x) (hw j x) (abs_nonneg _) zero_le_one).trans_eq (by norm_num))
    dsimp only at h
    simp_rw [map_mul,U.inner_weightedVertexRestrict_responseMultiplier] at h
    have he (ω : Environment dfix) :
        (∑ x:↥U.vertices,U.vertexWeight x.val*u ω (l i) x.val*(w i x*w j x)*u ω (l j) x.val)/(U.volume:ℝ)=
          ∑ x:↥U.vertices,W x*v i ω x*v j ω x := by
      rw [sum_div]
      apply sum_congr rfl
      intro x _
      dsimp [W,v]
      ring
    change |(∫ ω,((∑ x:↥U.vertices,U.vertexWeight x.val*u ω (l i) x.val*(w i x*w j x)*u ω (l j) x.val)/(U.volume:ℝ))*(z i ω*z j ω) ∂μ)-
      (∫ ω,(∑ x:↥U.vertices,U.vertexWeight x.val*u ω (l i) x.val*(w i x*w j x)*u ω (l j) x.val)/(U.volume:ℝ) ∂μ)*
        (∫ γ,g i γ*g j γ ∂ρ)|≤ε at h
    simp_rw [he,←mul_assoc] at h
    exact h
  have h := abs_integral_profile_product_split_le W t v z g (by positivity : 0≤ε) hI hV' hG hrep'
  simpa only [v,z,g,mul_assoc,ε,W,u,P,Z,μ,ρ] using h

end OrientedLines
