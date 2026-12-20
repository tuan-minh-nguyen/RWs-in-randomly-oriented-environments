module

public import OrientedLines.Analysis.DirectSumResponse
public import OrientedLines.Analysis.ResponseConstants
public import OrientedLines.Analysis.GenericVectorMoments
public import OrientedLines.Analysis.ConstantResponse

/-! # Joint quadratic response comparison for bounded independent laws -/

@[expose] public section
namespace OrientedLines.Analysis
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial
open scoped Topology ENNReal NNReal RealInnerProductSpace
variable {K X : Type*} [Fintype K] [DecidableEq K]
variable [TopologicalSpace X] [SecondCountableTopology X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]
set_option maxHeartbeats 2000000
theorem abs_bounded_quadratic_response_rate_of_limits {n : ℕ} (hn : 1≤n)
    (H : Fin n → Type*) [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
    [∀ j, FiniteDimensional ℝ (H j)] [∀ j, CompleteSpace (H j)]
    (ξ : X → ℝ) (hξ : Continuous ξ) (hb : ∀ x, |ξ x|≤1)
    (hmean : ∫ x, ξ x ∂μ=0) (hthird : ∫ x, ξ x^3 ∂μ=0)
    (V : (j : Fin n) → Submodule ℝ (H j)) (x : (j : Fin n) → H j)
    (L : (j : Fin n) → ℕ → H j →L[ℝ] H j) (hL : ∀ j b c z,L j b (L j c z)=0)
    (A : K → ℕ → ℝ) (p : MvPolynomial K ℝ) (m : ℕ) (hm : 1≤m)
    (hp : p.totalDegree≤m) (hcoeff : ∑ d∈p.support,|p.coeff d|≤1)
    {C D P η : ℝ} (hC : 0≤C) (hD : 0≤D) (_hP : 0≤P) (hη : 0≤η)
    (hx : ∀ j, ‖x j‖≤P)
    (hbound : ∀ j b, ‖L j b‖≤C)
    (hsum : ∀ j (S : Finset ℕ) y, ∑ b∈S,(‖L j b y‖^2+‖ContinuousLinearMap.adjoint (L j b) y‖^2)≤D*‖y‖^2)
    (hcancel : ∀ j k,Tendsto (fun N => ∑ b∈range N,A k b • L j b) atTop (𝓝 0))
    (hA : ∀ k b, |A k b|≤η) (hAs : ∀ k,Summable (fun b => (A k b)^2))
    (hA₂ : ∀ k, ∑' b,(A k b)^2≤1)
    (B : (j : Fin n) → H j →L[ℝ] H j) (hB : ∀ j,‖B j‖≤1)
    (hsym : ∀ j x y,⟪B j x,y⟫=⟪x,B j y⟫)
    (R₀ A₀ U : ℝ) (hR₀ : 1≤R₀) (hA₀ : 0≤A₀) (hηR : η≤A₀/R₀)
    (hU : 100000000≤U) (hExp : 2*Real.exp (1/2)≤U)
    (hnU : (n:ℝ)+1≤U) (hmU : (2*m:ℕ)≤U)
    (hCU : C≤U) (hDU : D≤U) (hAU : A₀≤U)
    (hQU : (2+4*(Real.exp 2)^2*(2*n:ℕ)*D)*P^2≤U)
    (S : (ℕ → X) → (j : Fin n) → H j →L[ℝ] H j) (Z : (ℕ → X) → K → ℝ) (G : (ℕ → ℝ) → K → ℝ)
    (hSt : ∀ j, TendstoInMeasure (Measure.infinitePi fun _ : ℕ => μ)
      (fun N e => ∑ b∈range N,ξ (e b) • L j b) atTop (fun e => S e j))
    (hZt : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => μ)
      (fun N e j => ∑ b∈range N,A j b*ξ (e b)) atTop Z)
    (hGt : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
      (fun N e j => ∑ b∈range N,(Real.sqrt (∫ x,ξ x^2 ∂μ)*A j b)*e b) atTop G) :
    let ν := Measure.infinitePi fun _ : ℕ => μ
    let ρ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
    let Y := fun e j => transformedMinimizer (V j) (x j) (1+S e j)
    let F := fun e => ∏ j,⟪Y e j,B j (Y e j)⟫
    |jointMomentDifference ν (fun e => eval (Z e) p) (∫ z,eval (G z) p ∂ρ) F|≤
      U^(300*(n+m+1))*R₀^(-(1:ℝ)/(n+1)) := by
  classical
  dsimp only
  let ν := Measure.infinitePi fun _ : ℕ => μ
  have hsum₁ (j : Fin n) (T : Finset ℕ) (y : H j) : ∑ b∈T,‖L j b y‖^2≤D*‖y‖^2 :=
    (Finset.sum_le_sum fun b _ => le_add_of_nonneg_right (sq_nonneg _)).trans (hsum j T y)
  let Q := U^(2*n)
  let Q' := ((2+4*(Real.exp 2)^2*(4*n:ℕ)*D)*P^2)^(4*n)
  have hpowers (N j : ℕ) (i : Fin n) (hj : 1≤j) :
      ∫ e, (partialStreamEnergy (V i) (x i) (L i) ξ N e)^j ∂ν ≤
      ((2+4*(Real.exp 2)^2*(j:ℝ)*D)*P^2)^j := by
    have h := integral_partialStreamEnergy_pow_le_uniform μ ξ hξ hb hmean (V i) (x i) (L i)
      (hL i) hD (hsum₁ i) N j hj
    exact h.trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hx i) 2) (by positivity)) _)
  have hQ (N : ℕ) (j : Fin n) : ∫ e, (partialStreamEnergy (V j) (x j) (L j) ξ N e)^(2*n) ∂ν≤Q :=
    (hpowers N (2*n) j (by omega)).trans (pow_le_pow_left₀ (by positivity) hQU _)
  have hQ' (N : ℕ) (j : Fin n) : ∫ e, (partialStreamEnergy (V j) (x j) (L j) ξ N e)^(4*n) ∂ν≤Q' :=
    hpowers N (4*n) j (by omega)
  have hQ₀ : 0≤Q := by dsimp [Q]; positivity
  have hQ'₀ : 0≤Q' := by dsimp [Q']; positivity
  have h := abs_countable_quadratic_response_rate_of_limits_dependent μ hn H ξ hξ hb hmean hthird V x L hL
    A p m hm hp hcoeff hC hD hQ₀ hQ'₀ hη hbound hsum hcancel hQ hQ' hA hAs hA₂
    S Z G hSt hZt hGt B hB hsym R₀ A₀ hR₀ hA₀ hηR
  exact h.trans (mul_le_mul_of_nonneg_right
    (countable_response_prefactor_le_power hn hm hU hExp hnU hmU hC hD hQ₀ hA₀ hCU hDU le_rfl hAU)
    (Real.rpow_nonneg (by linarith) _))

/-- Construction of the joint operator and linear-form limits. -/
theorem exists_bounded_response_limits {n : ℕ}
    (H : Fin n → Type*) [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
    [∀ j, FiniteDimensional ℝ (H j)] [∀ j, CompleteSpace (H j)]
    (ξ : X → ℝ) (hξ : Continuous ξ) (hb : ∀ x, |ξ x|≤1)
    (hmean : ∫ x, ξ x ∂μ=0)
    (L : (j : Fin n) → ℕ → H j →L[ℝ] H j)
    (A : K → ℕ → ℝ) (D : ℝ)
    (hsum : ∀ j (S : Finset ℕ) y, ∑ b∈S,(‖L j b y‖^2+‖ContinuousLinearMap.adjoint (L j b) y‖^2)≤D*‖y‖^2)
    (hAs : ∀ k,Summable (fun b => (A k b)^2)) :
    let ν := Measure.infinitePi fun _ : ℕ => μ
    let ρ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
    let v := ∫ x, ξ x^2 ∂μ
    ∃ S : (ℕ → X) → (j : Fin n) → H j →L[ℝ] H j, ∃ Z : (ℕ → X) → K → ℝ, ∃ G : (ℕ → ℝ) → K → ℝ,
      (∀ j, TendstoInMeasure ν (fun N e => ∑ b∈range N,ξ (e b) • L j b) atTop (fun e => S e j)) ∧
      TendstoInMeasure ν (fun N e j => ∑ b∈range N,A j b*ξ (e b)) atTop Z ∧
      TendstoInMeasure ρ (fun N z j => ∑ b∈range N,(Real.sqrt v*A j b)*z b) atTop G ∧
      HasGaussianLaw G ρ ∧
      (∀ j, (∫ e,Z e j ∂ν)=0 ∧ (∫ e,G e j ∂ρ)=0) ∧
      (∀ j k, (∫ e,Z e j*Z e k ∂ν)=v*∑' b,A j b*A k b ∧
        (∫ e,G e j*G e k ∂ρ)=v*∑' b,A j b*A k b) := by
  classical
  dsimp only
  let ν := Measure.infinitePi fun _ : ℕ => μ
  let ρ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
  let v := ∫ x, ξ x^2 ∂μ
  let Aγ := fun k b => Real.sqrt v*A k b
  have hγs (k : K) : Summable (fun b => (Aγ k b)^2) := by
    simpa only [Aγ,mul_pow] using (hAs k).mul_left ((Real.sqrt v)^2)
  let Xf := fun b (e : ℕ → X) => ξ (e b)
  let Xg := fun b (z : ℕ → ℝ) => z b
  have hif : iIndepFun Xf ν :=
    iIndepFun_infinitePi (X:=fun _ => ξ) (fun _ => hξ.measurable)
  have hig : iIndepFun Xg ρ :=
    iIndepFun_infinitePi (X:=fun _ => id) (fun _ => measurable_id)
  have hGf (b : ℕ) : HasSubgaussianMGF (Xf b) 1 ν :=
    hasSubgaussianMGF_infinite_iid_coord μ ξ hξ.measurable (hasSubgaussianMGF_bounded_centered μ ξ hξ.measurable hb hmean) b
  have hGg (b : ℕ) : HasSubgaussianMGF (Xg b) 1 ρ :=
    hasSubgaussianMGF_infinite_iid_coord (gaussianReal 0 1) id measurable_id hasSubgaussianMGF_standard_gaussian b
  have hsum₁ (j : Fin n) (T : Finset ℕ) (y : H j) : ∑ b∈T,‖L j b y‖^2≤D*‖y‖^2 :=
    (Finset.sum_le_sum fun b _ => le_add_of_nonneg_right (sq_nonneg _)).trans (hsum j T y)
  have hS (j : Fin n) : ∃ S : (ℕ → X) → H j →L[ℝ] H j,
      TendstoInMeasure ν (fun N e => ∑ b∈range N,ξ (e b) • L j b) atTop S := by
    let : MeasurableSpace (H j →L[ℝ] H j) := borel _
    let : BorelSpace (H j →L[ℝ] H j) := ⟨rfl⟩
    obtain ⟨S,_,h⟩ := exists_tendstoInMeasure_vector_series Xf hif hGf (L j)
      (summable_norm_sq_operator_of_bound (L j) D (hsum₁ j))
    exact ⟨S,h⟩
  choose S hSt using hS
  obtain ⟨Z,hZt⟩ := exists_countable_coarse_limit Xf hif hGf A hAs
  obtain ⟨G,hGt⟩ := exists_countable_coarse_limit Xg hig hGg Aγ hγs
  obtain ⟨hGlaw,hmeans,hcov⟩ := countable_coarse_gaussian_covariance μ ξ hξ.measurable hb hmean A hAs Z G hZt hGt
  exact ⟨fun e j => S j e,Z,G,hSt,hZt,hGt,hGlaw,hmeans,hcov⟩

/-- Joint comparison for bounded centered innovations, with vanishing third
moment. The finite response spaces can differ, and the limits and moment
bounds are constructed from the coefficient assumptions. -/
theorem exists_bounded_quadratic_response_rate {n : ℕ} (hn : 1≤n)
    (H : Fin n → Type*) [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
    [∀ j, FiniteDimensional ℝ (H j)] [∀ j, CompleteSpace (H j)]
    (ξ : X → ℝ) (hξ : Continuous ξ) (hb : ∀ x, |ξ x|≤1)
    (hmean : ∫ x, ξ x ∂μ=0) (hthird : ∫ x, ξ x^3 ∂μ=0)
    (V : (j : Fin n) → Submodule ℝ (H j)) (x : (j : Fin n) → H j)
    (L : (j : Fin n) → ℕ → H j →L[ℝ] H j) (hL : ∀ j b c z,L j b (L j c z)=0)
    (A : K → ℕ → ℝ) (p : MvPolynomial K ℝ) (m : ℕ) (hm : 1≤m)
    (hp : p.totalDegree≤m) (hcoeff : ∑ d∈p.support,|p.coeff d|≤1)
    {C D P η : ℝ} (hC : 0≤C) (hD : 0≤D) (_hP : 0≤P) (hη : 0≤η)
    (hx : ∀ j, ‖x j‖≤P)
    (hbound : ∀ j b, ‖L j b‖≤C)
    (hsum : ∀ j (S : Finset ℕ) y, ∑ b∈S,(‖L j b y‖^2+‖ContinuousLinearMap.adjoint (L j b) y‖^2)≤D*‖y‖^2)
    (hcancel : ∀ j k,Tendsto (fun N => ∑ b∈range N,A k b • L j b) atTop (𝓝 0))
    (hA : ∀ k b, |A k b|≤η) (hAs : ∀ k,Summable (fun b => (A k b)^2))
    (hA₂ : ∀ k, ∑' b,(A k b)^2≤1)
    (B : (j : Fin n) → H j →L[ℝ] H j) (hB : ∀ j,‖B j‖≤1)
    (hsym : ∀ j x y,⟪B j x,y⟫=⟪x,B j y⟫)
    (R₀ A₀ U : ℝ) (hR₀ : 1≤R₀) (hA₀ : 0≤A₀) (hηR : η≤A₀/R₀)
    (hU : 100000000≤U) (hExp : 2*Real.exp (1/2)≤U)
    (hnU : (n:ℝ)+1≤U) (hmU : (2*m:ℕ)≤U)
    (hCU : C≤U) (hDU : D≤U) (hAU : A₀≤U)
    (hQU : (2+4*(Real.exp 2)^2*(2*n:ℕ)*D)*P^2≤U) :
    let ν := Measure.infinitePi fun _ : ℕ => μ
    let ρ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
    let v := ∫ x, ξ x^2 ∂μ
    ∃ S : (ℕ → X) → (j : Fin n) → H j →L[ℝ] H j, ∃ Z : (ℕ → X) → K → ℝ, ∃ G : (ℕ → ℝ) → K → ℝ,
      (∀ j, TendstoInMeasure ν (fun N e => ∑ b∈range N,ξ (e b) • L j b) atTop (fun e => S e j)) ∧
      TendstoInMeasure ν (fun N e j => ∑ b∈range N,A j b*ξ (e b)) atTop Z ∧
      TendstoInMeasure ρ (fun N z j => ∑ b∈range N,(Real.sqrt v*A j b)*z b) atTop G ∧
      HasGaussianLaw G ρ ∧
      (∀ j, (∫ e,Z e j ∂ν)=0 ∧ (∫ e,G e j ∂ρ)=0) ∧
      (∀ j k, (∫ e,Z e j*Z e k ∂ν)=v*∑' b,A j b*A k b ∧
        (∫ e,G e j*G e k ∂ρ)=v*∑' b,A j b*A k b) ∧
      (let Y := fun e j => transformedMinimizer (V j) (x j) (1+S e j)
       let F := fun e => ∏ j,⟪Y e j,B j (Y e j)⟫
       |jointMomentDifference ν (fun e => eval (Z e) p) (∫ z,eval (G z) p ∂ρ) F|≤
         U^(300*(n+m+1))*R₀^(-(1:ℝ)/(n+1))) := by
  classical
  dsimp only
  obtain ⟨S,Z,G,hSt,hZt,hGt,hGlaw,hmeans,hcov⟩ := exists_bounded_response_limits μ H ξ hξ hb hmean L A D hsum hAs
  refine ⟨S,Z,G,hSt,hZt,hGt,hGlaw,hmeans,hcov,?_⟩
  exact abs_bounded_quadratic_response_rate_of_limits μ hn H ξ hξ hb hmean hthird V x L hL
    A p m hm hp hcoeff hC hD _hP hη hx hbound hsum hcancel hA hAs hA₂ B hB hsym R₀ A₀ U
    hR₀ hA₀ hηR hU hExp hnU hmU hCU hDU hAU hQU S Z G hSt hZt hGt

theorem abs_bounded_polarised_response_rate_of_limits {n : ℕ} (hn : 1≤n)
    (H : Fin n → Type*) [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
    [∀ j, FiniteDimensional ℝ (H j)] [∀ j, CompleteSpace (H j)]
    (ξ : X → ℝ) (hξ : Continuous ξ) (hb : ∀ x, |ξ x|≤1)
    (hmean : ∫ x, ξ x ∂μ=0) (hthird : ∫ x, ξ x^3 ∂μ=0)
    (V : (j : Fin n) → Submodule ℝ (H j)) (x y : (j : Fin n) → H j)
    (L : (j : Fin n) → ℕ → H j →L[ℝ] H j) (hL : ∀ j b c z,L j b (L j c z)=0)
    (A : K → ℕ → ℝ) (p : MvPolynomial K ℝ) (m : ℕ) (hm : 1≤m)
    (hp : p.totalDegree≤m) (hcoeff : ∑ d∈p.support,|p.coeff d|≤1)
    {C D P η : ℝ} (hC : 0≤C) (hD : 0≤D) (_hP : 0≤P) (hη : 0≤η)
    (hx : ∀ j, ‖x j‖≤P) (hy : ∀ j, ‖y j‖≤P)
    (hbound : ∀ j b, ‖L j b‖≤C)
    (hsum : ∀ j (S : Finset ℕ) y, ∑ b∈S,(‖L j b y‖^2+‖ContinuousLinearMap.adjoint (L j b) y‖^2)≤D*‖y‖^2)
    (hcancel : ∀ j k,Tendsto (fun N => ∑ b∈range N,A k b • L j b) atTop (𝓝 0))
    (hA : ∀ k b, |A k b|≤η) (hAs : ∀ k,Summable (fun b => (A k b)^2))
    (hA₂ : ∀ k, ∑' b,(A k b)^2≤1)
    (R₀ A₀ U : ℝ) (hR₀ : 1≤R₀) (hA₀ : 0≤A₀) (hηR : η≤A₀/R₀)
    (hU : 100000000≤U) (hExp : 2*Real.exp (1/2)≤U)
    (hnU : (n:ℝ)+1≤U) (hmU : (2*m:ℕ)≤U)
    (hCU : C≤U) (hDU : D≤U) (hAU : A₀≤U)
    (hQU : (2+4*(Real.exp 2)^2*(2*n:ℕ)*D)*P^2≤U)
    (S : (ℕ → X) → (j : Fin n) → H j →L[ℝ] H j) (Z : (ℕ → X) → K → ℝ) (G : (ℕ → ℝ) → K → ℝ)
    (hSt : ∀ j, TendstoInMeasure (Measure.infinitePi fun _ : ℕ => μ)
      (fun N e => ∑ b∈range N,ξ (e b) • L j b) atTop (fun e => S e j))
    (hZt : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => μ)
      (fun N e j => ∑ b∈range N,A j b*ξ (e b)) atTop Z)
    (hGt : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
      (fun N e j => ∑ b∈range N,(Real.sqrt (∫ x,ξ x^2 ∂μ)*A j b)*e b) atTop G) :
    let ν := Measure.infinitePi fun _ : ℕ => μ
    let ρ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
    let F := fun e => ∏ j,⟪transformedMinimizer (V j) (x j) (1+S e j),
      transformedMinimizer (V j) (y j) (1+S e j)⟫
    |jointMomentDifference ν (fun e => eval (Z e) p) (∫ z,eval (G z) p ∂ρ) F|≤
      U^(300*(n+m+1))/R₀ := by
  classical
  dsimp only
  let ν := Measure.infinitePi fun _ : ℕ => μ
  have hsum₁ (j : Fin n) (T : Finset ℕ) (y : H j) : ∑ b∈T,‖L j b y‖^2≤D*‖y‖^2 :=
    (Finset.sum_le_sum fun b _ => le_add_of_nonneg_right (sq_nonneg _)).trans (hsum j T y)
  let Q := U^(2*n)
  let Q' := ((2+4*(Real.exp 2)^2*(4*n:ℕ)*D)*P^2)^(4*n)
  let z := fun j (b : Bool) => (1/2:ℝ) • (if b then x j+y j else x j-y j)
  have hz (j : Fin n) (b : Bool) : ‖z j b‖≤P := by
    dsimp [z]
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ))]
    cases b
    · simp only [Bool.false_eq_true,if_false]
      have h := norm_sub_le (x j) (y j)
      linarith [hx j,hy j]
    · simp only [if_true]
      have h := norm_add_le (x j) (y j)
      linarith [hx j,hy j]
  have hpowers (N j : ℕ) (i : Fin n) (b : Bool) (hj : 1≤j) :
      ∫ e, (partialStreamEnergy (V i) (z i b) (L i) ξ N e)^j ∂ν ≤
      ((2+4*(Real.exp 2)^2*(j:ℝ)*D)*P^2)^j := by
    have h := integral_partialStreamEnergy_pow_le_uniform μ ξ hξ hb hmean (V i) (z i b) (L i)
      (hL i) hD (hsum₁ i) N j hj
    exact h.trans (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (hz i b) 2) (by positivity)) _)
  have hQ (N : ℕ) (j : Fin n) (b : Bool) : ∫ e, (partialStreamEnergy (V j) (z j b) (L j) ξ N e)^(2*n) ∂ν≤Q :=
    (hpowers N (2*n) j b (by omega)).trans (pow_le_pow_left₀ (by positivity) hQU _)
  have hQ' (N : ℕ) (j : Fin n) (b : Bool) : ∫ e, (partialStreamEnergy (V j) (z j b) (L j) ξ N e)^(4*n) ∂ν≤Q' :=
    hpowers N (4*n) j b (by omega)
  have hQ₀ : 0≤Q := by dsimp [Q]; positivity
  have hQ'₀ : 0≤Q' := by dsimp [Q']; positivity
  have h := abs_countable_polarised_energy_comparison_of_limits_dependent μ hn H ξ hξ hb hmean hthird V x y L hL
    A p m hm hp hcoeff hC hD hQ₀ hQ'₀ hη hbound hsum hcancel hQ hQ' hA hAs hA₂
    S Z G hSt hZt hGt
  dsimp only at h
  refine h.trans ?_
  let J := ((2/3)*((m:ℝ)+3*m^2+3*m^3+m^4)*affineComparisonMoment m 1 m (streamProductMoment C D Q n))
  have hJ : 0≤J := by
    dsimp [J]
    apply mul_nonneg (by positivity)
    apply affineComparisonMoment_nonneg <;> positivity
  calc
    _ ≤ (2:ℝ)^n*(A₀/R₀*J) := by gcongr
    _ = (2^n*A₀*J)/R₀ := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (countable_polarisation_prefactor_le_power hn hm hU hExp hnU hmU hC hD hQ₀ hA₀ hCU hDU le_rfl hAU)
      (by linarith)

theorem exists_bounded_polarised_response_rate {n : ℕ} (hn : 1≤n)
    (H : Fin n → Type*) [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
    [∀ j, FiniteDimensional ℝ (H j)] [∀ j, CompleteSpace (H j)]
    (ξ : X → ℝ) (hξ : Continuous ξ) (hb : ∀ x, |ξ x|≤1)
    (hmean : ∫ x, ξ x ∂μ=0) (hthird : ∫ x, ξ x^3 ∂μ=0)
    (V : (j : Fin n) → Submodule ℝ (H j)) (x y : (j : Fin n) → H j)
    (L : (j : Fin n) → ℕ → H j →L[ℝ] H j) (hL : ∀ j b c z,L j b (L j c z)=0)
    (A : K → ℕ → ℝ) (p : MvPolynomial K ℝ) (m : ℕ) (hm : 1≤m)
    (hp : p.totalDegree≤m) (hcoeff : ∑ d∈p.support,|p.coeff d|≤1)
    {C D P η : ℝ} (hC : 0≤C) (hD : 0≤D) (_hP : 0≤P) (hη : 0≤η)
    (hx : ∀ j, ‖x j‖≤P) (hy : ∀ j, ‖y j‖≤P)
    (hbound : ∀ j b, ‖L j b‖≤C)
    (hsum : ∀ j (S : Finset ℕ) y, ∑ b∈S,(‖L j b y‖^2+‖ContinuousLinearMap.adjoint (L j b) y‖^2)≤D*‖y‖^2)
    (hcancel : ∀ j k,Tendsto (fun N => ∑ b∈range N,A k b • L j b) atTop (𝓝 0))
    (hA : ∀ k b, |A k b|≤η) (hAs : ∀ k,Summable (fun b => (A k b)^2))
    (hA₂ : ∀ k, ∑' b,(A k b)^2≤1)
    (R₀ A₀ U : ℝ) (hR₀ : 1≤R₀) (hA₀ : 0≤A₀) (hηR : η≤A₀/R₀)
    (hU : 100000000≤U) (hExp : 2*Real.exp (1/2)≤U)
    (hnU : (n:ℝ)+1≤U) (hmU : (2*m:ℕ)≤U)
    (hCU : C≤U) (hDU : D≤U) (hAU : A₀≤U)
    (hQU : (2+4*(Real.exp 2)^2*(2*n:ℕ)*D)*P^2≤U) :
    let ν := Measure.infinitePi fun _ : ℕ => μ
    let ρ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
    let v := ∫ x, ξ x^2 ∂μ
    ∃ S : (ℕ → X) → (j : Fin n) → H j →L[ℝ] H j, ∃ Z : (ℕ → X) → K → ℝ, ∃ G : (ℕ → ℝ) → K → ℝ,
      (∀ j, TendstoInMeasure ν (fun N e => ∑ b∈range N,ξ (e b) • L j b) atTop (fun e => S e j)) ∧
      TendstoInMeasure ν (fun N e j => ∑ b∈range N,A j b*ξ (e b)) atTop Z ∧
      TendstoInMeasure ρ (fun N z j => ∑ b∈range N,(Real.sqrt v*A j b)*z b) atTop G ∧
      HasGaussianLaw G ρ ∧
      (∀ j, (∫ e,Z e j ∂ν)=0 ∧ (∫ e,G e j ∂ρ)=0) ∧
      (∀ j k, (∫ e,Z e j*Z e k ∂ν)=v*∑' b,A j b*A k b ∧
        (∫ e,G e j*G e k ∂ρ)=v*∑' b,A j b*A k b) ∧
      (let F := fun e => ∏ j,⟪transformedMinimizer (V j) (x j) (1+S e j),
          transformedMinimizer (V j) (y j) (1+S e j)⟫
       |jointMomentDifference ν (fun e => eval (Z e) p) (∫ z,eval (G z) p ∂ρ) F|≤
         U^(300*(n+m+1))/R₀) := by
  classical
  dsimp only
  obtain ⟨S,Z,G,hSt,hZt,hGt,hGlaw,hmeans,hcov⟩ := exists_bounded_response_limits μ H ξ hξ hb hmean L A D hsum hAs
  refine ⟨S,Z,G,hSt,hZt,hGt,hGlaw,hmeans,hcov,?_⟩
  exact abs_bounded_polarised_response_rate_of_limits μ hn H ξ hξ hb hmean hthird V x y L hL
    A p m hm hp hcoeff hC hD _hP hη hx hy hbound hsum hcancel hA hAs hA₂ R₀ A₀ U
    hR₀ hA₀ hηR hU hExp hnU hmU hCU hDU hAU hQU S Z G hSt hZt hGt
end OrientedLines.Analysis
