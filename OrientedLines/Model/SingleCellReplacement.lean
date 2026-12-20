module

public import OrientedLines.Model.RectangleReplacement
public import OrientedLines.Model.MeanLower

/-! # Single-cell joint replacement and the polynomial fine energy -/

@[expose] public section
open scoped RealInnerProductSpace
namespace OrientedLines.Analysis
variable {I H : Type} [Fintype I] [DecidableEq I]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [CompleteSpace H]

noncomputable def responsePairOp (i j : I) :
    ResponseDirectSum (fun _ : I=>H) →L[ℝ] ResponseDirectSum (fun _ : I=>H) :=
  (1/2:ℝ) • ((responseEmbed (fun _ : I=>H) i).comp (PiLp.proj 2 (fun _ : I=>H) j) +
    (responseEmbed (fun _ : I=>H) j).comp (PiLp.proj 2 (fun _ : I=>H) i))

omit [CompleteSpace H] in
theorem responsePairOp_apply (i j : I) (z : ResponseDirectSum (fun _ : I=>H)) :
    responsePairOp i j z = (1/2:ℝ) •
      (responseEmbed (fun _ : I=>H) i (z j)+responseEmbed (fun _ : I=>H) j (z i)) := rfl

theorem norm_responsePairOp_le (i j : I) : ‖responsePairOp (H:=H) i j‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [responsePairOp_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ)),one_mul]
  have h₁ := norm_proj_responseDirectSum_le (fun _ : I=>H) i z
  have h₂ := norm_proj_responseDirectSum_le (fun _ : I=>H) j z
  have hh := norm_add_le (responseEmbed (fun _ : I=>H) i (z j)) (responseEmbed (fun _ : I=>H) j (z i))
  rw [norm_responseEmbed,norm_responseEmbed] at hh
  linarith

theorem inner_responsePairOp (i j : I) (z w : ResponseDirectSum (fun _ : I=>H)) :
    ⟪responsePairOp i j z,w⟫=(1/2:ℝ)*(⟪z j,w i⟫+⟪z i,w j⟫) := by
  rw [responsePairOp_apply,real_inner_smul_left,inner_add_left,inner_responseEmbed,inner_responseEmbed]

theorem responsePairOp_symm (i j : I) (z w : ResponseDirectSum (fun _ : I=>H)) :
    ⟪responsePairOp i j z,w⟫=⟪z,responsePairOp i j w⟫ := by
  rw [inner_responsePairOp,show ⟪z,responsePairOp i j w⟫ = ⟪responsePairOp i j w,z⟫ from real_inner_comm _ _,inner_responsePairOp,show ⟪w j,z i⟫ = ⟪z i,w j⟫ from real_inner_comm _ _,show ⟪w i,z j⟫ = ⟪z j,w i⟫ from real_inner_comm _ _]
  ring

omit [CompleteSpace H] in
theorem constantResponseOp_symm (B : H →L[ℝ] H) (hB : ∀ x y,⟪B x,y⟫=⟪x,B y⟫)
    (z w : ConstantResponseSpace H) :
    ⟪constantResponseOp B z,w⟫=⟪z,constantResponseOp B w⟫ := by
  rw [PiLp.inner_apply,PiLp.inner_apply,Fintype.sum_bool,Fintype.sum_bool]
  simp [constantResponseOp,responseBlockOp_apply,hB]

omit [CompleteSpace H] in
theorem inner_constantResponseOp (B : H →L[ℝ] H) (z : H) :
    ⟪constantResponseDatum z,constantResponseOp B (constantResponseDatum z)⟫=⟪z,B z⟫ := by
  rw [PiLp.inner_apply,Fintype.sum_bool]
  simp [constantResponseOp,responseBlockOp_apply,constantResponseDatum]

theorem inner_constantResponsePairOp (i j : I) (z : ResponseDirectSum (fun _ : I=>H)) :
    ⟪constantResponseDatum z,constantResponseOp (responsePairOp i j) (constantResponseDatum z)⟫=⟪z i,z j⟫ := by
  rw [inner_constantResponseOp,show ⟪z,responsePairOp i j z⟫ = ⟪responsePairOp i j z,z⟫ from real_inner_comm _ _,inner_responsePairOp,show ⟪z j,z i⟫ = ⟪z i,z j⟫ from real_inner_comm _ _]
  ring
end OrientedLines.Analysis

open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {K : Type*} {I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

set_option maxHeartbeats 1000000 in
/-- Single-cell replacement (cutoffs.replacement), including linear observables
and the constant observable through the augmented response space. The same
Gaussian vector is valid for all choices of polynomial and response operator. -/
theorem exists_single_cell_replacement (e : ℕ≃LineIndex dfix)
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
      ∀ (p₀ q₀ : I→Axis→ℝ) (_hc : ∑ l,((∑ i,p₀ l i^2)+(∑ i,q₀ l i^2))≤1)
        (p : MvPolynomial K ℝ) (d b₀ b₁ : ℕ) (_hd : 1≤d) (_hp : p.totalDegree≤d)
        (_hcoeff : coeffAbsSum p≤S^b₀) (_hdS : (d:ℝ)+2≤S)
        (B : ConstantResponseSpace (ResponseDirectSum (fun _ : I=>U.ResponseSpace)) →L[ℝ]
          ConstantResponseSpace (ResponseDirectSum (fun _ : I=>U.ResponseSpace)))
        (_hB : ‖B‖≤1) (_hsym : ∀ x y,⟪B x,y⟫=⟪x,B y⟫)
        (c : ℝ) (_hcS : 1+|c|≤S^b₁),
      let P : I→Datum 3 := fun l=>(fun i=>p₀ l i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q₀ l i)
      let Y := fun (ω : Environment dfix)=>WithLp.toLp 2 (fun l=>transformedMinimizer
        (U.responseVariations ν) (U.responseBase ν (P l)) (1+U.responseCoefficient ν (multiplierPlaquette m₀ ω)))
      let X := fun ω=>⟪constantResponseDatum (Y ω),B (constantResponseDatum (Y ω))⟫
      |(∫ ω,(X ω-c)*eval (Z ω) p ∂μ)-
        (∫ ω,X ω-c ∂μ)*(∫ z,eval (G z) p ∂ρ)|≤
        S^(b₀+b₁+3300*(d+2))*R^(-(1:ℝ)/2) := by
  dsimp only
  obtain ⟨G,hGt,hLaw,hmean,hcov⟩ := exists_gaussian_line_coarse e a
  refine ⟨G,hLaw,hmean,hcov,?_⟩
  intro p₀ q₀ hc p d b₀ b₁ hd hp hcoeff hdS B hB hsym c hcS
  have h := abs_augmented_line_tuple_replacement (n:=1) (J:=Unit) (I:=fun _=>I) (by norm_num) e m₀
    (fun _=>U) (fun _=>hU) hν hV hm₀ s (fun _=>p₀) (fun _=>q₀) (fun _=>hc)
    a hA₂ hη hA (fun _=>hcancel) (fun _=>p) d b₀ b₁ hd (fun _=>hp)
    (fun _=>B) (fun _=>hB) (fun _=>hsym) R A S hR hA₀ hηR hS hνS hVS hAS hs (fun _=>hcoeff)
    hdS (by norm_num only [Nat.cast_one]; exact one_le_pow₀ (by linarith : 1≤S)) (fun _=>c) (fun _=>hcS) G hGt (fun _=>())
  simpa only [Fin.prod_univ_one,Nat.mul_one,Nat.cast_one,show (1:ℝ)+1=2 by norm_num,
    multiplierPlaquette] using h

end OrientedLines


namespace OrientedLines
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial Analysis Discrete
open scoped ENNReal NNReal Topology RealInnerProductSpace
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem memLp_multiplierPlaquette_four (m : StreamMultipliers dfix (2*Real.pi)) (x : Site 3) (i j : Axis) :
    MemLp (fun ω=>multiplierPlaquette m ω x i j) 4 (environmentLaw dfix) := by
  apply (memLp_congr_ae (ae_lineField_streamLineCoeffs m x i j)).mp
  exact (hasSubgaussianMGF_lineField _).memLp 4

theorem memLp_multiplier_coarseBil_two (m : StreamMultipliers dfix (2*Real.pi))
    (U : Box 3) (hU : 0<U.volume) {ν : ℝ} (hν : 0<ν) (P P' : Datum 3) :
    MemLp (fun ω=>U.coarseBil hU (fun _ _=>hν) (multiplierPlaquette m ω) P P') 2 (environmentLaw dfix) := by
  have h (Q : Datum 3) := U.memLp_coarseForm_two (fun _ _=>hν.le)
    (measurable_multiplierPlaquette m) (memLp_multiplierPlaquette_four m) Q
  have heq : (fun ω=>U.coarseBil hU (fun _ _=>hν) (multiplierPlaquette m ω) P P') =
      fun ω=>(U.coarseForm (fun _ _=>ν) (multiplierPlaquette m ω) (P+P').1 (P+P').2 -
        U.coarseForm (fun _ _=>ν) (multiplierPlaquette m ω) P.1 P.2 -
        U.coarseForm (fun _ _=>ν) (multiplierPlaquette m ω) P'.1 P'.2)/2 :=
    funext fun ω=>U.coarseBil_polarization hU (fun _ _=>hν) (multiplierPlaquette m ω) P P'
  rw [heq]
  simpa only [Pi.sub_apply,div_eq_mul_inv,mul_comm _ ((2:ℝ)⁻¹)] using (((h (P+P')).sub (h P)).sub (h P')).const_mul ((2:ℝ)⁻¹)

variable {K : Type*} {I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

set_option maxHeartbeats 1500000 in
/-- Centered local coarse matrix entries tested by a polynomial in the added linear forms. -/
theorem abs_integral_centered_coarseBil_polynomial_le (e : ℕ≃LineIndex dfix)
    (m₀ : StreamMultipliers dfix (2*Real.pi)) (U : Box 3) (hU : 0<U.volume)
    {ν V : ℝ} (hν : 1≤ν) (hV : 0≤V) (hm₀ : ∀ i j,‖m₀ i j‖^2≤V)
    (s : Axis→ℝ)
    (a : K→lp (fun _ : LineIndex dfix=>ℝ) 2)
    (hA₂ : ∀ k,‖a k‖^2≤1) {η : ℝ} (hη : 0≤η)
    (hA : ∀ k b,|a k b|≤η)
    (hcancel : ∀ k (p : ↥U.plaquettes),⟪a k,streamLineCoeffs m₀ p.val.1 p.val.2.1 p.val.2.2⟫=0)
    (R A S : ℝ) (hR : 1≤R) (hA₀ : 0≤A) (hηR : η≤A/R)
    (hS : 100000000≤S) (hνS : ν≤S) (hVS : V≤S) (hAS : A≤S)
    (hs : ∀ i,1≤s i ∧ s i≤S)
    (p₀ q₀ : I→Axis→ℝ) (hc : ∑ l,((∑ i,p₀ l i^2)+(∑ i,q₀ l i^2))≤1)
    (p : MvPolynomial K ℝ) (d b₀ b₁ : ℕ) (hd : 1≤d) (hp : p.totalDegree≤d)
    (hcoeff : coeffAbsSum p≤S^b₀) (hdS : (d:ℝ)+2≤S) (i j : I) :
    let μ := environmentLaw dfix
    let Z := fun (ω : Environment dfix) k=>lineField dfix (a k) ω
    let P : I→Datum 3 := fun l=>(fun i=>p₀ l i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q₀ l i)
    let C := fun ω=>U.coarseBil hU (fun _ _=> (show 0<ν by linarith)) (multiplierPlaquette m₀ ω) (P i) (P j)
    let c := ∫ ω,C ω ∂μ
    1+|c|≤S^b₁ →
      |∫ ω,(C ω-c)*eval (Z ω) p ∂μ|≤
        S^(b₀+b₁+3300*(d+2))*R^(-(1:ℝ)/2) := by
  dsimp only
  intro hcS
  obtain ⟨G,hLaw,hmean,hcov,hrep⟩ := exists_single_cell_replacement (I:=I) e m₀ U hU hν hV hm₀ s a
    hA₂ hη hA hcancel R A S hR hA₀ hηR hS hνS hVS hAS hs
  let P : I→Datum 3 := fun l=>(fun i=>p₀ l i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q₀ l i)
  let C := fun ω=>U.coarseBil hU (fun _ _=> (show 0<ν by linarith)) (multiplierPlaquette m₀ ω) (P i) (P j)
  let c := ∫ ω,C ω ∂(environmentLaw dfix)
  let B := constantResponseOp (responsePairOp (H:=U.ResponseSpace) i j)
  have hB : ‖B‖≤1 := (constantResponseOp_norm_le _).trans (norm_responsePairOp_le i j)
  have hsym : ∀ x y,⟪B x,y⟫=⟪x,B y⟫ := constantResponseOp_symm _ (responsePairOp_symm i j)
  have h := hrep p₀ q₀ hc p d b₀ b₁ hd hp hcoeff hdS B hB hsym c hcS
  dsimp only at h
  simp only [B,inner_constantResponsePairOp] at h
  simp only [← U.coarseBil_eq_response_inner hU (show 0<ν by linarith)] at h
  change |(∫ ω,(C ω-c)*eval (fun k=>lineField dfix (a k) ω) p ∂(environmentLaw dfix))-
    (∫ ω,C ω-c ∂(environmentLaw dfix))*
      (∫ z,eval (G z) p ∂(Measure.infinitePi fun _ : ℕ=>gaussianReal 0 1))|≤_ at h
  have hC := (memLp_multiplier_coarseBil_two m₀ U hU (show 0<ν by linarith) (P i) (P j)).integrable (by norm_num)
  have hzero : ∫ ω,C ω-c ∂(environmentLaw dfix)=0 := by
    rw [integral_sub hC (integrable_const _),integral_const]
    rw [probReal_univ,one_smul]
    change (∫ ω,C ω ∂(environmentLaw dfix)) - (∫ ω,C ω ∂(environmentLaw dfix)) = 0; exact sub_self _
  rwa [hzero,zero_mul,sub_zero] at h

end OrientedLines

namespace OrientedLines
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial Analysis Discrete
open scoped ENNReal NNReal Topology RealInnerProductSpace
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {K : Type*} {I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

set_option maxHeartbeats 2000000 in
/-- The expected fine energy of a polynomial datum is approximated by the
quadratic form of the expected fine matrix, with an explicit replacement error. -/
theorem abs_integral_coarseForm_polynomial_sub_mean_le (e : ℕ≃LineIndex dfix)
    (m₀ : StreamMultipliers dfix (2*Real.pi)) (U : Box 3) (hU : 0<U.volume)
    {ν V : ℝ} (hν : 1≤ν) (hV : 0≤V) (hm₀ : ∀ i j,‖m₀ i j‖^2≤V)
    (s : Axis→ℝ)
    (a : K→lp (fun _ : LineIndex dfix=>ℝ) 2)
    (hA₂ : ∀ k,‖a k‖^2≤1) {η : ℝ} (hη : 0≤η)
    (hA : ∀ k b,|a k b|≤η)
    (hcancel : ∀ k (p : ↥U.plaquettes),⟪a k,streamLineCoeffs m₀ p.val.1 p.val.2.1 p.val.2.2⟫=0)
    (R A S : ℝ) (hR : 1≤R) (hA₀ : 0≤A) (hηR : η≤A/R)
    (hS : 100000000≤S) (hνS : ν≤S) (hVS : V≤S) (hAS : A≤S)
    (hs : ∀ i,1≤s i ∧ s i≤S)
    (p₀ q₀ : I→Axis→ℝ) (hc : ∑ l,((∑ i,p₀ l i^2)+(∑ i,q₀ l i^2))≤1)
    (p : I→MvPolynomial K ℝ) (b₀ b₁ : ℕ)
    (hp : ∀ i,(p i).totalDegree≤2)
    (hcoeff : ∀ i,coeffAbsSum (p i)≤S^b₀) :
    let μ := environmentLaw dfix
    let Z := fun (ω : Environment dfix) k=>lineField dfix (a k) ω
    let P : I→Datum 3 := fun l=>(fun i=>p₀ l i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q₀ l i)
    let C := fun i j ω=>U.coarseBil hU (fun _ _=> (show 0<ν by linarith)) (multiplierPlaquette m₀ ω) (P i) (P j)
    let N := fun i j=>∫ ω,C i j ω ∂μ
    let f := fun i ω=>eval (Z ω) (p i)
    let P' := fun ω=>∑ i,f i ω • P i
    (∀ i j,1+|N i j|≤S^b₁) →
      |(∫ ω,U.coarseForm (fun _ _=>ν) (multiplierPlaquette m₀ ω) (P' ω).1 (P' ω).2 ∂μ)-
        (∫ ω,∑ i,∑ j,N i j*f i ω*f j ω ∂μ)|≤
        (Fintype.card I:ℝ)^2*S^(b₀+b₀+b₁+19800)*R^(-(1:ℝ)/2) := by
  dsimp only
  intro hNS
  let μ := environmentLaw dfix
  let Z := fun (ω : Environment dfix) k=>lineField dfix (a k) ω
  let P : I→Datum 3 := fun l=>(fun i=>p₀ l i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q₀ l i)
  let C := fun i j ω=>U.coarseBil hU (fun _ _=> (show 0<ν by linarith)) (multiplierPlaquette m₀ ω) (P i) (P j)
  let N := fun i j=>∫ ω,C i j ω ∂μ
  let f := fun i ω=>eval (Z ω) (p i)
  let P' := fun ω=>∑ i,f i ω • P i
  let M := S^(b₀+b₀+b₁+19800)*R^(-(1:ℝ)/2)
  have hpos : 0<S := by linarith
  have hC (i j : I) : MemLp (C i j) 2 μ :=
    memLp_multiplier_coarseBil_two m₀ U hU (by linarith) (P i) (P j)
  have hZ (k : K) : HasSubgaussianMGF (fun ω=>Z ω k) 1 μ := hasSubgaussianMGF_lineField_unit _ (hA₂ k)
  have hdegree (i j : I) : (p i*p j).totalDegree≤4 :=
    (totalDegree_mul _ _).trans (by have hi := hp i; have hj := hp j; omega)
  have hco (i j : I) : coeffAbsSum (p i*p j)≤S^(b₀+b₀) := by
    rw [pow_add]
    exact (coeffAbsSum_mul_le _ _).trans
      (mul_le_mul (hcoeff i) (hcoeff j) (coeffAbsSum_nonneg _) (by positivity))
  have hexp : Real.exp 2≤S := by
    have hh : Real.exp (1/2:ℝ)≤2 := by
      have h := Real.exp_bound_div_one_sub_of_interval (x:=1/2) (by norm_num) (by norm_num)
      norm_num at h ⊢
      exact h
    have h : Real.exp 1≤4 := by
      rw [show (1:ℝ)=1/2+1/2 by norm_num,Real.exp_add]
      nlinarith [Real.exp_pos (1/2)]
    have h' : Real.exp 2≤16 := by
      rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
      nlinarith [Real.exp_pos 1]
    linarith
  have hf (i j : I) : MemLp (fun ω=>f i ω*f j ω) 2 μ := by
    have h := (lpNorm_polynomial_le_of_subgaussian Z hZ (p i*p j) 4 (b₀+b₀) 2
      (by omega) (hdegree i j) (by omega) (by linarith : 2≤S) (by norm_num; linarith)
      (by norm_num; nlinarith) hexp (hco i j)).1
    simpa only [map_mul,Nat.cast_ofNat,f] using h
  have hcov (i j : I) : |∫ ω,(C i j ω-N i j)* (f i ω*f j ω) ∂μ|≤M := by
    have h := abs_integral_centered_coarseBil_polynomial_le e m₀ U hU hν hV hm₀ s a hA₂ hη hA hcancel
      R A S hR hA₀ hηR hS hνS hVS hAS hs p₀ q₀ hc (p i*p j) 4 (b₀+b₀) b₁
      (by omega) (hdegree i j) (hco i j) (by norm_num; linarith) i j (hNS i j)
    simpa only [map_mul,C,N,f,Z,μ,M,show 3300*(4+2)=19800 by norm_num] using h
  have hI (i j : I) : Integrable (fun ω=>C i j ω*(f i ω*f j ω)) μ := (hC i j).integrable_mul (hf i j)
  have hJ (i j : I) : Integrable (fun ω=>N i j*(f i ω*f j ω)) μ :=
    ((hf i j).integrable (by norm_num)).const_mul _
  have hform (ω : Environment dfix) :
      U.coarseForm (fun _ _=>ν) (multiplierPlaquette m₀ ω) (P' ω).1 (P' ω).2 =
        ∑ i,∑ j,C i j ω*(f i ω*f j ω) := by
    rw [U.coarseForm_eq_coarseBil hU (fun _ _=> (show 0<ν by linarith))]
    simp only [P',map_sum,map_smul,LinearMap.sum_apply,LinearMap.smul_apply,smul_eq_mul]
    apply sum_congr rfl
    intro i _
    rw [mul_sum]
    apply sum_congr rfl
    intro j _
    dsimp [C]
    rw [U.coarseBil_comm hU (fun _ _=> (show 0<ν by linarith)) (multiplierPlaquette m₀ ω) (P j) (P i)]
    ring
  change |(∫ ω,U.coarseForm (fun _ _=>ν) (multiplierPlaquette m₀ ω) (P' ω).1 (P' ω).2 ∂μ)-
    (∫ ω,∑ i,∑ j,N i j*f i ω*f j ω ∂μ)|≤_
  simp_rw [hform,mul_assoc (N _ _)]
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hI i j)),
    integral_finsetSum _ (fun i _=>integrable_finsetSum _ (fun j _=>hJ i j))]
  simp_rw [integral_finsetSum _ (fun j _=>hI _ j),integral_finsetSum _ (fun j _=>hJ _ j)]
  rw [←sum_sub_distrib]
  simp_rw [←sum_sub_distrib]
  calc
    _ ≤ ∑ i,|∑ j,((∫ ω,C i j ω*(f i ω*f j ω) ∂μ)-(∫ ω,N i j*(f i ω*f j ω) ∂μ))| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ i,∑ j,M := by
      apply sum_le_sum
      intro i _
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _=>?_ )
      rw [←integral_sub (hI i j) (hJ i j)]
      simp only [←sub_mul]
      exact hcov i j
    _ = _ := by simp [M,pow_two]; ring
end OrientedLines

namespace OrientedLines
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial Analysis Discrete Matrix
open scoped ENNReal NNReal Topology RealInnerProductSpace
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {K : Type*} [Fintype K] [DecidableEq K]

/-- Normalized standard basis, divided by three so that the sum of its squared
unscaled norms is at most one. -/
noncomputable def normalizedBasisP (s : Axis→ℝ) (l : Axis⊕Axis) : Datum 3 :=
  (fun i=>(if l=Sum.inl i then (1/3:ℝ) else 0)/Real.sqrt (s i),
   fun i=>Real.sqrt (s i)*(if l=Sum.inr i then (1/3:ℝ) else 0))

theorem normalizedBasisP_eq (s : Axis→ℝ) (l : Axis⊕Axis) :
    normalizedBasisP s l = (1/3:ℝ) • datumEquiv 3 (Box.normalizationWeight s * Pi.single l 1) := by
  apply Prod.ext <;> funext i
  · change (if l=Sum.inl i then (1/3:ℝ) else 0)/Real.sqrt (s i) =
      (1/3:ℝ)*((Real.sqrt (s i))⁻¹*(Pi.single l (1:ℝ) : Axis⊕Axis→ℝ) (Sum.inl i))
    by_cases h : l=Sum.inl i
    · subst l
      simp [div_eq_mul_inv]
    · rw [if_neg h,Pi.single_eq_of_ne (Ne.symm h)]
      simp
  · change Real.sqrt (s i)*(if l=Sum.inr i then (1/3:ℝ) else 0) =
      (1/3:ℝ)*(Real.sqrt (s i)*(Pi.single l (1:ℝ) : Axis⊕Axis→ℝ) (Sum.inr i))
    by_cases h : l=Sum.inr i
    · subst l
      simp
      ring
    · rw [if_neg h,Pi.single_eq_of_ne (Ne.symm h)]
      simp

theorem sum_normalizedBasisP (s : Axis→ℝ) (c : Axis⊕Axis→ℝ) :
    (∑ i,(3*c i) • normalizedBasisP s i)=datumEquiv 3 (Box.normalizationWeight s*c) := by
  simp_rw [normalizedBasisP_eq,smul_smul,show ∀ x : ℝ,3*x*(1/3)=x by intro x; ring]
  simp_rw [←map_smul]
  rw [←map_sum]
  congr 1
  funext j
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul,Pi.mul_apply]
  rw [sum_eq_single j]
  · simp
    ring
  · intro i _ hij
    rw [Pi.single_eq_of_ne (Ne.symm hij),mul_zero,mul_zero]
  · simp

theorem normalizedCoarseMatrix_apply_eq_coarseBil_basis (U : Box 3) (hU : 0<U.volume)
    {ν : ℝ} (hν : 0<ν) (κ : Site 3→Axis→Axis→ℝ) (s : Axis→ℝ) (i j : Axis⊕Axis) :
    U.normalizedCoarseMatrix hU hν κ s i j =
      9*U.coarseBil hU (fun _ _=>hν) κ (normalizedBasisP s i) (normalizedBasisP s j) := by
  rw [Box.normalizedCoarseMatrix,Matrix.mul_diagonal,Matrix.diagonal_mul]
  simp only [normalizedBasisP_eq, map_smul,LinearMap.smul_apply,smul_eq_mul]
  rw [Box.coarseMatrix,LinearMap.BilinForm.toMatrix'_apply]
  change Box.normalizationWeight s i *
    U.coarseBil hU (fun _ _=>hν) κ (datumEquiv 3 (Pi.single i 1)) (datumEquiv 3 (Pi.single j 1))*
      Box.normalizationWeight s j = _
  have h (k : Axis⊕Axis) :
      Box.normalizationWeight s * Pi.single k 1 = Box.normalizationWeight s k • Pi.single k 1 := by
    funext l
    by_cases hk : l=k
    · subst l; simp
    · simp [Pi.single_eq_of_ne hk]
  simp_rw [h,map_smul,LinearMap.smul_apply,smul_eq_mul]
  ring

end OrientedLines

namespace OrientedLines
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial Analysis Discrete Matrix
open scoped ENNReal NNReal Topology RealInnerProductSpace
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {K : Type*} [Fintype K] [DecidableEq K]

set_option maxHeartbeats 2000000 in
/-- Equation (trial.fine.mean) for the actual normalized coarse-grained matrix,
for any six quadratic polynomials of the added line forms. -/
theorem abs_integral_normalizedCoarseMatrix_polynomial_sub_mean_le (e : ℕ≃LineIndex dfix)
    (m₀ : StreamMultipliers dfix (2*Real.pi)) (U : Box 3) (hU : 0<U.volume)
    {ν V : ℝ} (hν : 1≤ν) (hV : 0≤V) (hm₀ : ∀ i j,‖m₀ i j‖^2≤V)
    (s : Axis→ℝ)
    (a : K→lp (fun _ : LineIndex dfix=>ℝ) 2)
    (hA₂ : ∀ k,‖a k‖^2≤1) {η : ℝ} (hη : 0≤η)
    (hA : ∀ k b,|a k b|≤η)
    (hcancel : ∀ k (p : ↥U.plaquettes),⟪a k,streamLineCoeffs m₀ p.val.1 p.val.2.1 p.val.2.2⟫=0)
    (R A S : ℝ) (hR : 1≤R) (hA₀ : 0≤A) (hηR : η≤A/R)
    (hS : 100000000≤S) (hνS : ν≤S) (hVS : V≤S) (hAS : A≤S)
    (hs : ∀ i,1≤s i ∧ s i≤S)
    (p : (Axis⊕Axis)→MvPolynomial K ℝ) (b₀ b₁ : ℕ)
    (hp : ∀ i,(p i).totalDegree≤2) (hcoeff : ∀ i,coeffAbsSum (p i)≤S^b₀) :
    let μ := environmentLaw dfix
    let Z := fun (ω : Environment dfix) k=>lineField dfix (a k) ω
    let c := fun ω i=>eval (Z ω) (p i)
    let M := fun ω=>U.normalizedCoarseMatrix hU (show 0<ν by linarith) (multiplierPlaquette m₀ ω) s
    let N : Matrix (Axis⊕Axis) (Axis⊕Axis) ℝ := fun i j=>∫ ω,M ω i j ∂μ
    (∀ i j,1+|N i j|≤S^b₁) →
      |(∫ ω,c ω ⬝ᵥ (M ω *ᵥ c ω) ∂μ)-(∫ ω,c ω ⬝ᵥ (N *ᵥ c ω) ∂μ)|≤
        36*S^(b₀+b₀+b₁+19802)*R^(-(1:ℝ)/2) := by
  dsimp only
  intro hNS
  let μ := environmentLaw dfix
  let Z := fun (ω : Environment dfix) k=>lineField dfix (a k) ω
  let c := fun ω i=>eval (Z ω) (p i)
  let M := fun ω=>U.normalizedCoarseMatrix hU (show 0<ν by linarith) (multiplierPlaquette m₀ ω) s
  let N : Matrix (Axis⊕Axis) (Axis⊕Axis) ℝ := fun i j=>∫ ω,M ω i j ∂μ
  let p₀ : Axis⊕Axis→Axis→ℝ := fun l i=>if l=Sum.inl i then 1/3 else 0
  let q₀ : Axis⊕Axis→Axis→ℝ := fun l i=>if l=Sum.inr i then 1/3 else 0
  let p' := fun i=>C (3:ℝ)*p i
  have hc : ∑ l,((∑ i,p₀ l i^2)+(∑ i,q₀ l i^2))≤1 := by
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
    rw [sum_add_distrib,sum_comm (f:=fun l i=>p₀ l i^2),sum_comm (f:=fun l i=>q₀ l i^2)]
    simp only [hp₀,hq₀,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  have hd (i : Axis⊕Axis) : (p' i).totalDegree≤2 := by
    simpa only [p',totalDegree_C,zero_add] using (totalDegree_mul (C (3:ℝ)) (p i)).trans (by simpa using hp i)
  have hcoef (i : Axis⊕Axis) : coeffAbsSum (p' i)≤S^(b₀+1) := by
    change coeffAbsSum (C (3:ℝ)*p i)≤S^(b₀+1)
    rw [coeffAbsSum_C_mul,abs_of_nonneg (by norm_num : 0≤(3:ℝ)),pow_succ]
    calc
      _ ≤ 3*S^b₀ := mul_le_mul_of_nonneg_left (hcoeff i) (by norm_num)
      _ ≤ _ := by rw [mul_comm 3]; gcongr; linarith
  let B := fun i j ω=>U.coarseBil hU (fun _ _=> (show 0<ν by linarith)) (multiplierPlaquette m₀ ω)
      (normalizedBasisP s i) (normalizedBasisP s j)
  let N' := fun i j=>∫ ω,B i j ω ∂μ
  have hM (ω : Environment dfix) (i j : Axis⊕Axis) : M ω i j=9*B i j ω :=
    normalizedCoarseMatrix_apply_eq_coarseBil_basis U hU (by linarith) (multiplierPlaquette m₀ ω) s i j
  have hN (i j : Axis⊕Axis) : N i j=9*N' i j := by
    dsimp only [N,N']
    simp_rw [hM,integral_const_mul]
  have hN' (i j : Axis⊕Axis) : 1+|N' i j|≤S^b₁ := by
    have h := hNS i j
    change 1+|N i j|≤S^b₁ at h
    rw [hN,abs_mul,abs_of_nonneg (by norm_num : 0≤(9:ℝ))] at h
    linarith [abs_nonneg (N' i j)]
  have h := abs_integral_coarseForm_polynomial_sub_mean_le e m₀ U hU hν hV hm₀ s a hA₂ hη hA hcancel
    R A S hR hA₀ hηR hS hνS hVS hAS hs p₀ q₀ hc p' (b₀+1) b₁ hd hcoef hN'
  dsimp only at h
  change |(∫ ω,U.coarseForm (fun _ _=>ν) (multiplierPlaquette m₀ ω)
      (∑ i,eval (Z ω) (p' i) • normalizedBasisP s i).1
      (∑ i,eval (Z ω) (p' i) • normalizedBasisP s i).2 ∂μ)-
    (∫ ω,∑ i,∑ j,N' i j*eval (Z ω) (p' i)*eval (Z ω) (p' j) ∂μ)|≤_ at h
  simp only [p',map_mul,eval_C] at h
  change |(∫ ω,U.coarseForm (fun _ _=>ν) (multiplierPlaquette m₀ ω)
      (∑ i,(3*c ω i) • normalizedBasisP s i).1
      (∑ i,(3*c ω i) • normalizedBasisP s i).2 ∂μ)-
    (∫ ω,∑ i,∑ j,N' i j*(3*c ω i)*(3*c ω j) ∂μ)|≤_ at h
  simp_rw [sum_normalizedBasisP,←Box.dot_normalizedCoarseMatrix_eq_coarseForm U hU (show 0<ν by linarith)] at h
  change |(∫ ω,c ω ⬝ᵥ (M ω *ᵥ c ω) ∂μ)-(∫ ω,c ω ⬝ᵥ (N *ᵥ c ω) ∂μ)|≤_
  have hn (ω : Environment dfix) : c ω ⬝ᵥ (N *ᵥ c ω)=
      ∑ i,∑ j,N' i j*(3*c ω i)*(3*c ω j) := by
    simp only [dotProduct,mulVec,mul_sum]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hN]
    ring
  simp_rw [hn]
  convert h using 1
  norm_num [Fintype.card_sum]
  rw [show b₀+b₀+b₁+19802=b₀+1+(b₀+1)+b₁+19800 by omega]
  exact Or.inl rfl
end OrientedLines
