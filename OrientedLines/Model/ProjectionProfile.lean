module

public import OrientedLines.Model.PotentialReplacement
public import OrientedLines.Analysis.GaussianJointMoments

/-! # Projection estimates for finite spatial profiles -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial
open scoped RealInnerProductSpace ENNReal NNReal Topology
namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {K I J : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I] [Fintype J]

set_option maxHeartbeats 2000000 in
/-- A finite spatial profile times the minimizing potential of a polynomial
datum of degree at most two: the error is independent of the cell volume
and of the number of coarse linear forms. -/
theorem integral_finite_profile_potential_sq_le (e : ℕ≃LineIndex dfix)
    (m₀ : StreamMultipliers dfix (2*Real.pi)) (U : Box 3) (hU : 0<U.volume)
    {ν V : ℝ} (hν : 1≤ν) (hV : 0≤V) (hm₀ : ∀ i j,‖m₀ i j‖^2≤V)
    (s : Axis→ℝ)
    (a : K→lp (fun _ : LineIndex dfix=>ℝ) 2)
    (hA₂ : ∀ k,‖a k‖^2≤1) {η : ℝ} (hη : 0≤η)
    (hA : ∀ k b,|a k b|≤η)
    (hcancel : ∀ k (p : ↥U.plaquettes),⟪a k,streamLineCoeffs m₀ p.val.1 p.val.2.1 p.val.2.2⟫=0)
    (R A S : ℝ) (hR : 1≤R) (hsize : (U.size 0:ℝ)≤R) (hA₀ : 0≤A) (hηR : η≤A/R)
    (hS : 100000000≤S) (hνS : ν≤S) (hVS : V≤S) (hAS : A≤S)
    (hs : ∀ i,1≤s i ∧ s i≤S)
    (p₀ q₀ : I→Axis→ℝ) (hc : ∑ l,((∑ i,p₀ l i^2)+(∑ i,q₀ l i^2))≤1)
    (p : I→MvPolynomial K ℝ) (b₀ : ℕ) (hp : ∀ i,(p i).totalDegree≤2)
    (hcoeff : ∀ i,coeffAbsSum (p i)≤S^b₀)
    (k : J→K) (t : J→ℝ) (w : J→↥U.vertices→ℝ) (hw : ∀ j x,|w j x|≤1) :
    let μ := environmentLaw dfix
    let Z := fun (ω : Environment dfix) k=>lineField dfix (a k) ω
    let P : I→Datum 3 := fun l=>(fun i=>p₀ l i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q₀ l i)
    let u := fun (ω : Environment dfix) l x=>(U.minimisingPotential hU (fun _ _=> (show 0<ν by linarith))
        (multiplierPlaquette m₀ ω) (P l) : Site 3→ℝ) x/R
    let W := fun (x : ↥U.vertices)=>U.vertexWeight x.val/(U.volume:ℝ)
    (∫ ω,∑ x:↥U.vertices,W x*(∑ j,t j*w j x*Z ω (k j))^2*(∑ i,u ω i x.val*eval (Z ω) (p i))^2 ∂μ)≤
      405*(∑ j,|t j|)^2*
        ((∑ i,∫ ω,(eval (Z ω) (p i))^2 ∂μ)+(Fintype.card I:ℝ)*S^(b₀+b₀+19800)*R^(-(1:ℝ)/2))*
        (∫ ω,∑ x:↥U.vertices,W x*(∑ i,(u ω i x.val)^2) ∂μ)+
      ((Fintype.card I:ℝ)*(∑ j,|t j|))^2*(4*S^(b₀+b₀+26400)*R^(-(1:ℝ)/2)) := by
  dsimp only
  obtain ⟨G,hLaw,hmean,hcov,hpoly,hrep⟩ := exists_single_cell_finite_profile_replacement (I:=I) (J:=J×I)
    e m₀ U hU hν hV hm₀ s a hA₂ hη hA hcancel R A S hR hsize hA₀ hηR hS hνS hVS hAS hs
  let μ := environmentLaw dfix
  let ρ := Measure.infinitePi fun _ : ℕ=>gaussianReal 0 1
  let Z := fun (ω : Environment dfix) k=>lineField dfix (a k) ω
  let P : I→Datum 3 := fun l=>(fun i=>p₀ l i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q₀ l i)
  let u := fun (ω : Environment dfix) l x=>(U.minimisingPotential hU (fun _ _=> (show 0<ν by linarith))
        (multiplierPlaquette m₀ ω) (P l) : Site 3→ℝ) x/R
  let W := fun (x : ↥U.vertices)=>U.vertexWeight x.val/(U.volume:ℝ)
  let p' : J×I→MvPolynomial K ℝ := fun j=>X (k j.1)*p j.2
  have hp' (j : J×I) : (p' j).totalDegree≤3 := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    have h := hp j.2
    omega
  have hc' (j : J×I) : coeffAbsSum (p' j)≤S^b₀ := by
    have hX : coeffAbsSum (X (k j.1):MvPolynomial K ℝ)=1 := by rw [X,coeffAbsSum_monomial]; norm_num
    exact (coeffAbsSum_mul_le _ _).trans (by rw [hX,one_mul]; exact hcoeff j.2)
  have h := hrep p₀ q₀ hc p' 3 b₀ (by norm_num) hp' hc' (by norm_num; linarith)
    Prod.snd (fun j=>w j.1) (fun j x=>hw j.1 x) (fun j=>t j.1)
  have he (z : K→ℝ) (v : I→ℝ) (x : ↥U.vertices) :
      (∑ j : J×I,t j.1*w j.1 x*v j.2*eval z (p' j))=
        (∑ j,t j*w j x*z (k j))*(∑ i,v i*eval z (p i)) := by
    rw [Fintype.sum_prod_type,Finset.sum_mul]
    apply sum_congr rfl
    intro j _
    rw [Finset.mul_sum]
    apply sum_congr rfl
    intro i _
    simp [p',map_mul,eval_X]
    ring
  have hcard : (∑ j : J×I,|t j.1|)=(Fintype.card I:ℝ)*(∑ j,|t j|) := by
    rw [Fintype.sum_prod_type,Finset.mul_sum]
    simp [Finset.sum_const,nsmul_eq_mul]
  dsimp only at h
  change |(∫ ω,∑ x:↥U.vertices,W x*(∑ j : J×I,t j.1*w j.1 x*u ω j.2 x.val*eval (Z ω) (p' j))^2 ∂μ)-
    (∫ ω,∫ γ,∑ x:↥U.vertices,W x*(∑ j : J×I,t j.1*w j.1 x*u ω j.2 x.val*eval (G γ) (p' j))^2 ∂ρ ∂μ)|≤_ at h
  have heZ (ω : Environment dfix) (x : ↥U.vertices) :
      (∑ j : J×I,t j.1*w j.1 x*u ω j.2 x.val*eval (Z ω) (p' j))=
        (∑ j,t j*w j x*Z ω (k j))*(∑ i,u ω i x.val*eval (Z ω) (p i)) := he (Z ω) (fun i=>u ω i x.val) x
  have heG (ω : Environment dfix) (γ : ℕ→ℝ) (x : ↥U.vertices) :
      (∑ j : J×I,t j.1*w j.1 x*u ω j.2 x.val*eval (G γ) (p' j))=
        (∑ j,t j*w j x*G γ (k j))*(∑ i,u ω i x.val*eval (G γ) (p i)) := he (G γ) (fun i=>u ω i x.val) x
  simp_rw [heZ,heG,mul_pow,←mul_assoc] at h
  rw [hcard] at h
  norm_num only at h
  have hu (i : I) (x : ↥U.vertices) : Integrable (fun ω=>(u ω i x.val)^2) μ := by
    have h := (memLp_cutoff_normalized_potential_four U hU m₀ hν hR hsize (P i) x).mono_exponent
      (by norm_num : (2:ℝ≥0∞)≤4)
    simpa only [Real.norm_eq_abs,sq_abs,u,μ] using h.integrable_norm_pow (by norm_num : 2≠0)
  have hG := integral_integral_gaussian_profile_potential_le G hLaw a hA₂ hmean hcov k t w hw
    (fun i ω x=>u ω i x.val) hu W (fun x=>by dsimp [W]; positivity [U.vertexWeight_pos x.val]) p hp
  have hpoly' (i : I) : (∫ γ,(eval (G γ) (p i))^2 ∂ρ)≤
      (∫ ω,(eval (Z ω) (p i))^2 ∂μ)+S^(b₀+b₀+19800)*R^(-(1:ℝ)/2) := by
    have hd : ((p i)^2).totalDegree≤4 := (totalDegree_pow _ _).trans (by linarith [hp i])
    have hco : coeffAbsSum ((p i)^2)≤S^(b₀+b₀) := by
      rw [pow_add]
      exact (coeffAbsSum_pow_le _ _).trans (by rw [pow_two]; exact mul_le_mul (hcoeff i) (hcoeff i) (coeffAbsSum_nonneg _) (by positivity))
    have hi := hpoly ((p i)^2) 4 (b₀+b₀) (by norm_num) hd hco (by norm_num; linarith)
    simp_rw [eval_pow] at hi
    norm_num only at hi
    have hh := (abs_le.mp hi).1
    linarith
  have hpoly'' : (∑ i,∫ γ,(eval (G γ) (p i))^2 ∂ρ)≤
      (∑ i,∫ ω,(eval (Z ω) (p i))^2 ∂μ)+(Fintype.card I:ℝ)*S^(b₀+b₀+19800)*R^(-(1:ℝ)/2) := by
    have h := sum_le_sum (s:=univ) (fun i _=>hpoly' i)
    simpa only [Finset.sum_add_distrib,Finset.sum_const,Fintype.card, nsmul_eq_mul,mul_assoc] using h
  have hU' : 0≤∫ ω,∑ x:↥U.vertices,W x*(∑ i,(u ω i x.val)^2) ∂μ :=
    integral_nonneg fun ω=>sum_nonneg fun x _=>mul_nonneg (by dsimp [W]; positivity [U.vertexWeight_pos x.val]) (sum_nonneg fun i _=>sq_nonneg _)
  have hG' := hG.trans (show _ ≤ 405*(∑ j,|t j|)^2*
      ((∑ i,∫ ω,(eval (Z ω) (p i))^2 ∂μ)+(Fintype.card I:ℝ)*S^(b₀+b₀+19800)*R^(-(1:ℝ)/2))*
      (∫ ω,∑ x:↥U.vertices,W x*(∑ i,(u ω i x.val)^2) ∂μ) by
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpoly'' (by positivity)) hU')
  have hfinal := (abs_le.mp h).2
  linarith
end OrientedLines
