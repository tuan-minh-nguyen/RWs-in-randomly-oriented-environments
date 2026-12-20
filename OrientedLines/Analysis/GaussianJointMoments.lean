module

public import OrientedLines.Analysis.GaussianQuadratic
public import OrientedLines.Analysis.CoarseMoments
public import OrientedLines.Analysis.PolynomialCoefficients
public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Probability.Distributions.Gaussian.CharFun
public import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Joint Gaussian moments for quadratic polynomial data -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial
open scoped RealInnerProductSpace ENNReal NNReal Topology MatrixOrder
namespace OrientedLines
variable {Ω K H : Type*} [MeasurableSpace Ω] [Fintype K] [DecidableEq K]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : Measure Ω}

/-- A finite family of jointly Gaussian centered random variables with the
specified Gram covariance has the corresponding multivariate Gaussian law. -/
theorem map_gaussian_family_eq_multivariate (G : Ω→K→ℝ)
    (hG : HasGaussianLaw G μ) (a : K→H)
    (hm : ∀ k,∫ ω,G ω k ∂μ=0) (hc : ∀ k l,∫ ω,G ω k*G ω l ∂μ=⟪a k,a l⟫) :
    μ.map (fun ω=>WithLp.toLp 2 (G ω))=multivariateGaussian (0 : EuclideanSpace ℝ K) (Matrix.gram ℝ a) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : K=>ℝ)).symm
  let Y : Ω→EuclideanSpace ℝ K := fun ω=>L (G ω)
  have hY : HasGaussianLaw Y μ := hG.map_equiv_fun L
  let _ := hY.isProbabilityMeasure
  let _ := hY.isGaussian_map
  change μ.map Y = multivariateGaussian 0 (Matrix.gram ℝ a)
  have hS := Matrix.posSemidef_gram ℝ a
  apply IsGaussian.ext
  · simp only [id_eq,integral_id_multivariateGaussian]
    rw [integral_map hY.aemeasurable (by fun_prop)]
    ext k
    change (EuclideanSpace.proj k) (∫ ω,Y ω ∂μ)=0
    rw [← ContinuousLinearMap.integral_comp_comm _ hY.integrable]
    exact hm k
  · rw [← ContinuousLinearMap.toBilinForm_inj]
    refine LinearMap.BilinForm.ext_basis (EuclideanSpace.basisFun K ℝ).toBasis fun i j=>?_
    rw [ContinuousLinearMap.toBilinForm_apply,ContinuousLinearMap.toBilinForm_apply,
      covarianceBilin_apply_eq_cov,covariance_map]
    · rw [covarianceBilin_multivariateGaussian hS]
      have hi (i : K) : (fun u : EuclideanSpace ℝ K=>⟪(EuclideanSpace.basisFun K ℝ).toBasis i,u⟫) ∘ Y =
          fun ω=>G ω i := by ext ω; simp [PiLp.inner_apply,Y,L]
      rw [hi,hi,covariance_eq_sub (hG.eval i).memLp_two (hG.eval j).memLp_two,hm,hm]
      simp [Pi.mul_apply,hc,Matrix.gram]
    any_goals fun_prop
    · exact IsGaussian.memLp_two_id
end OrientedLines

namespace OrientedLines
open InnerProductSpace
variable {K : Type*} [Fintype K] [DecidableEq K]

private theorem exists_monomial_quad_representation (m : K→₀ℕ) (c : ℝ)
    (hm : (m.sum fun _ n=>n)≤2) :
    ∃ a : ℝ, ∃ b : EuclideanSpace ℝ K→ₗ[ℝ] ℝ,
      ∃ T : EuclideanSpace ℝ K→ₗ[ℝ] EuclideanSpace ℝ K, T.IsSymmetric ∧
        ∀ x : EuclideanSpace ℝ K, eval (fun k=>x k) (monomial m c)=a+b x+⟪x,T x⟫ := by
  have hcard : (Finsupp.toMultiset m).card≤2 := by rw [Finsupp.card_toMultiset]; exact hm
  rcases (show (Finsupp.toMultiset m).card=0 ∨ (Finsupp.toMultiset m).card=1 ∨
      (Finsupp.toMultiset m).card=2 by omega) with h|h|h
  · have h' : m=0 := by
      have h' := Multiset.card_eq_zero.mp h
      simpa using congrArg Multiset.toFinsupp h'
    subst m
    exact ⟨c,0,0,by intro x y; simp,by intro x; simp⟩
  · obtain ⟨i,hi⟩ := Multiset.card_eq_one.mp h
    have h' : m=Finsupp.single i 1 := by simpa using congrArg Multiset.toFinsupp hi
    subst m
    refine ⟨0,c • (EuclideanSpace.proj i).toLinearMap,0,by intro x y; simp,?_⟩
    intro x
    simp [eval_monomial,Finsupp.prod_single_index]
  · obtain ⟨i,j,hij⟩ := Multiset.card_eq_two.mp h
    have h' : m=Finsupp.single i 1+Finsupp.single j 1 := by
      have hpair : ({i,j}:Multiset K)={i}+{j} := by simp
      rw [hpair] at hij
      calc
        m = Multiset.toFinsupp (Finsupp.toMultiset m) := (Finsupp.toMultiset_toFinsupp m).symm
        _ = _ := by rw [hij,Multiset.toFinsupp_add,Multiset.toFinsupp_singleton,Multiset.toFinsupp_singleton]
    subst m
    let ei := EuclideanSpace.basisFun K ℝ i
    let ej := EuclideanSpace.basisFun K ℝ j
    let T := ((c/2) • (rankOne ℝ ei ej+rankOne ℝ ej ei)).toLinearMap
    refine ⟨0,0,T,?_,?_⟩
    · intro x y
      dsimp [T]
      simp only [inner_add_left,inner_add_right,real_inner_smul_left,real_inner_smul_right]
      rw [real_inner_comm x ei,real_inner_comm x ej]
      ring
    · intro x
      have hei (x : EuclideanSpace ℝ K) : ⟪ei,x⟫=x i := by simp [ei,PiLp.inner_apply]
      have hej (x : EuclideanSpace ℝ K) : ⟪ej,x⟫=x j := by simp [ej,PiLp.inner_apply]
      rw [eval_monomial,Finsupp.prod_add_index' (fun _=>pow_zero _) (fun _ _ _=>pow_add _ _ _)]
      simp [Finsupp.prod_single_index,T,rankOne_apply,real_inner_smul_right,inner_add_right,
        show ⟪x,ei⟫=x i from (real_inner_comm ei x).trans (hei x),
        show ⟪x,ej⟫=x j from (real_inner_comm ej x).trans (hej x),hei,hej]
      ring

/-- Every real polynomial of total degree at most two is a constant plus a
linear functional and a quadratic form of a symmetric operator. -/
theorem exists_polynomial_quad_representation (p : MvPolynomial K ℝ) (hp : p.totalDegree≤2) :
    ∃ a : ℝ, ∃ b : EuclideanSpace ℝ K→ₗ[ℝ] ℝ,
      ∃ T : EuclideanSpace ℝ K→ₗ[ℝ] EuclideanSpace ℝ K, T.IsSymmetric ∧
        ∀ x : EuclideanSpace ℝ K, eval (fun k=>x k) p=a+b x+⟪x,T x⟫ := by
  classical
  have h (m : ↥p.support) := exists_monomial_quad_representation m.val (p.coeff m.val)
    ((le_totalDegree m.property).trans hp)
  choose a b T hT he using h
  refine ⟨∑ m,a m,∑ m,b m,∑ m,T m,?_,?_⟩
  · intro x y
    simp only [LinearMap.sum_apply,sum_inner,inner_sum]
    exact Finset.sum_congr rfl fun m _=>hT m x y
  · intro x
    nth_rw 1 [p.as_sum]
    simp only [map_sum,LinearMap.sum_apply,inner_sum]
    rw [←Finset.sum_attach]
    simp only [he,Finset.sum_add_distrib,Finset.attach_eq_univ]
end OrientedLines

namespace OrientedLines
open Analysis
variable {Ω K H : Type*} [MeasurableSpace Ω] [Fintype K] [DecidableEq K]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : Measure Ω}

/-- The mixed Gaussian estimate (gaussquad) applies to any jointly Gaussian
family and to every polynomial of total degree two, without a nonsingularity
hypothesis on the covariance. -/
theorem integral_gaussian_linear_mul_polynomial_sq_le (G : Ω→K→ℝ)
    (hG : HasGaussianLaw G μ) (a : K→H)
    (hm : ∀ k,∫ ω,G ω k ∂μ=0) (hc : ∀ k l,∫ ω,G ω k*G ω l ∂μ=⟪a k,a l⟫)
    (z : EuclideanSpace ℝ K→ₗ[ℝ] ℝ) (p : MvPolynomial K ℝ) (hp : p.totalDegree≤2) :
    (∫ ω,(z (WithLp.toLp 2 (G ω)))^2*(eval (G ω) p)^2 ∂μ)≤
      405*(∫ ω,(z (WithLp.toLp 2 (G ω)))^2 ∂μ)*(∫ ω,(eval (G ω) p)^2 ∂μ) := by
  let Y : Ω→EuclideanSpace ℝ K := fun ω=>WithLp.toLp 2 (G ω)
  have hmap := map_gaussian_family_eq_multivariate G hG a hm hc
  have hY : AEMeasurable Y μ := (show Continuous (WithLp.toLp 2 : (K→ℝ)→EuclideanSpace ℝ K) by fun_prop).measurable.comp_aemeasurable hG.aemeasurable
  obtain ⟨b,l,T,hT,he⟩ := exists_polynomial_quad_representation p hp
  let Q := fun x : EuclideanSpace ℝ K=>b+l x+⟪x,T x⟫
  have hQ : Continuous Q := by
    have hl := l.continuous_of_finiteDimensional
    have hT' := T.continuous_of_finiteDimensional
    dsimp [Q]; fun_prop
  have hz := z.continuous_of_finiteDimensional
  have he' (ω : Ω) : eval (G ω) p=Q (Y ω) := he (Y ω)
  simp_rw [he']
  change (∫ ω,(z (Y ω))^2*(Q (Y ω))^2 ∂μ)≤405*(∫ ω,(z (Y ω))^2 ∂μ)*(∫ ω,(Q (Y ω))^2 ∂μ)
  have h₁ := integral_map hY (show AEStronglyMeasurable (fun y=>(z y)^2*(Q y)^2) (μ.map Y) by fun_prop)
  have h₂ := integral_map hY (show AEStronglyMeasurable (fun y=>(z y)^2) (μ.map Y) by fun_prop)
  have h₃ := integral_map hY (show AEStronglyMeasurable (fun y=>(Q y)^2) (μ.map Y) by fun_prop)
  rw [←h₁,←h₂,←h₃,hmap]
  exact (gaussquad _ (Matrix.posSemidef_gram ℝ a) z b l T hT).2

set_option maxHeartbeats 1000000 in
omit [DecidableEq K] in
/-- Polynomial moments of any finite Gaussian family. -/
theorem integrable_eval_gaussian_family (G : Ω→K→ℝ) (hG : HasGaussianLaw G μ)
    (p : MvPolynomial K ℝ) : Integrable (fun ω=>eval (G ω) p) μ := by
  let _ := hG.isProbabilityMeasure
  let D := fun ω=>1+‖G ω‖
  have hD : ∀ ω,1≤D ω := fun ω=>by dsimp [D]; linarith [norm_nonneg (G ω)]
  have hI : Integrable (fun ω=>D ω^p.totalDegree) μ := by
    by_cases h : p.totalDegree=0
    · simp [h]
    have hn : MemLp (fun ω=>‖G ω‖) (p.totalDegree:ℝ≥0∞) μ := (hG.memLp (by simp)).norm
    have hOne : MemLp (fun _ : Ω=>(1:ℝ)) (p.totalDegree:ℝ≥0∞) μ := memLp_const _
    have hN : MemLp D (p.totalDegree:ℝ≥0∞) μ := hOne.add hn
    have hh := hN.integrable_norm_pow h
    have he : (fun ω=>‖D ω‖^p.totalDegree) = fun ω=>D ω^p.totalDegree := by
      funext ω; rw [Real.norm_eq_abs,abs_of_nonneg (zero_le_one.trans (hD ω))]
    rw [he] at hh
    exact hh
  refine (hI.const_mul (coeffAbsSum p)).mono' ((MvPolynomial.continuous_eval p).comp_aestronglyMeasurable hG.aemeasurable.aestronglyMeasurable)
    (Eventually.of_forall fun ω=>?_ )
  rw [Real.norm_eq_abs]
  exact abs_eval_le_coeffSum_mul_pow p (G ω) (D ω) (hD ω)
    (fun k=> (show |G ω k|≤‖G ω‖ from norm_le_pi_norm (G ω) k).trans (by dsimp [D]; linarith))
end OrientedLines

namespace OrientedLines
variable {Ω K H I J : Type*} [MeasurableSpace Ω] [Fintype K] [DecidableEq K]
    [Fintype I] [Fintype J] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {μ : Measure Ω}

set_option maxHeartbeats 1000000 in
/-- A linear Gaussian factor times a quadratic polynomial datum has a
second-moment bound independent of the number of Gaussian variables. -/
theorem integral_gaussian_profile_product_sq_le (G : Ω→K→ℝ)
    (hG : HasGaussianLaw G μ) (a : K→H) (ha : ∀ k,‖a k‖^2≤1)
    (hm : ∀ k,∫ ω,G ω k ∂μ=0) (hc : ∀ k l,∫ ω,G ω k*G ω l ∂μ=⟪a k,a l⟫)
    (k : J→K) (r : J→ℝ) (v : I→ℝ)
    (p : I→MvPolynomial K ℝ) (hp : ∀ i,(p i).totalDegree≤2) :
    (∫ ω,(∑ j,r j*G ω (k j))^2*(∑ i,v i*eval (G ω) (p i))^2 ∂μ)≤
      405*(∑ j,|r j|)^2*(∑ i,v i^2)*(∑ i,∫ ω,(eval (G ω) (p i))^2 ∂μ) := by
  let P := ∑ i,C (v i)*p i
  have hP : P.totalDegree≤2 := by
    apply totalDegree_finsetSum_le
    intro i _
    exact (totalDegree_mul _ _).trans (by simp [hp i])
  let z : EuclideanSpace ℝ K→ₗ[ℝ] ℝ := ∑ j,r j • (EuclideanSpace.proj (k j)).toLinearMap
  have hz (ω : Ω) : z (WithLp.toLp 2 (G ω))=∑ j,r j*G ω (k j) := by
    simp [z,LinearMap.sum_apply]
  have he (ω : Ω) : eval (G ω) P=∑ i,v i*eval (G ω) (p i) := by simp [P,map_sum,map_mul,eval_C]
  have h := integral_gaussian_linear_mul_polynomial_sq_le G hG a hm hc z P hP
  simp_rw [hz,he] at h
  let _ := hG.isProbabilityMeasure
  have hG₂ (k : K) : Integrable (fun ω=>(G ω k)^2) μ := by
    simpa [Real.norm_eq_abs,sq_abs] using (hG.eval k).memLp_two.integrable_norm_pow (by norm_num : 2≠0)
  have hP₂ (i : I) : Integrable (fun ω=>(eval (G ω) (p i))^2) μ := by
    have hh := integrable_eval_gaussian_family G hG ((p i)^2)
    exact hh.congr (Eventually.of_forall fun ω=>(map_pow (eval (G ω)) (p i) 2))
  have hZ : (∫ ω,(∑ j,r j*G ω (k j))^2 ∂μ)≤(∑ j,|r j|)^2 := by
    have hI : Integrable (fun ω=>(∑ j,|r j|)*(∑ j,|r j| *(G ω (k j))^2)) μ :=
      (integrable_finsetSum _ (fun j _=>(hG₂ (k j)).const_mul |r j|)).const_mul _
    calc
      _ ≤ _ := integral_mono_of_nonneg (Eventually.of_forall fun _=>sq_nonneg _) hI
        (Eventually.of_forall fun ω=>by
          apply sum_sq_le_sum_mul_sum_of_sq_le_mul univ (f:=fun j=>|r j|)
            (g:=fun j=>|r j| *(G ω (k j))^2)
          · exact fun _ _=>abs_nonneg _
          · exact fun _ _=>by positivity
          · intro j _; rw [mul_pow,←mul_assoc,←pow_two,sq_abs])
      _ = (∑ j,|r j|)*(∑ j,|r j| *‖a (k j)‖^2) := by
        rw [integral_const_mul,integral_finsetSum _ (fun j _=>(hG₂ (k j)).const_mul |r j|)]
        simp_rw [integral_const_mul,pow_two,hc,real_inner_self_eq_norm_mul_norm]
      _ ≤ _ := by
        rw [pow_two]
        gcongr with j hj
        exact (mul_le_mul_of_nonneg_left (ha (k j)) (abs_nonneg _)).trans_eq (mul_one _)
  have hQ : (∫ ω,(∑ i,v i*eval (G ω) (p i))^2 ∂μ)≤(∑ i,v i^2)*(∑ i,∫ ω,(eval (G ω) (p i))^2 ∂μ) := by
    have hI : Integrable (fun ω=>(∑ i,v i^2)*(∑ i,(eval (G ω) (p i))^2)) μ :=
      (integrable_finsetSum _ (fun i _=>hP₂ i)).const_mul _
    calc
      _ ≤ _ := integral_mono_of_nonneg (Eventually.of_forall fun _=>sq_nonneg _) hI
        (Eventually.of_forall fun ω=>sum_mul_sq_le_sq_mul_sq univ v (fun i=>eval (G ω) (p i)))
      _ = _ := by rw [integral_const_mul,integral_finsetSum _ (fun i _=>hP₂ i)]
  refine h.trans ?_
  have hZn : 0≤∫ ω,(∑ j,r j*G ω (k j))^2 ∂μ := integral_nonneg fun _=>sq_nonneg _
  have hQn : 0≤∫ ω,(∑ i,v i*eval (G ω) (p i))^2 ∂μ := integral_nonneg fun _=>sq_nonneg _
  calc
    _ ≤ 405*(∑ j,|r j|)^2*((∑ i,v i^2)*(∑ i,∫ ω,(eval (G ω) (p i))^2 ∂μ)) := by gcongr
    _ = _ := by ring

end OrientedLines

namespace OrientedLines
variable {Ω Γ K H I J V : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    [Fintype K] [DecidableEq K] [Fintype I] [Fintype J] [Fintype V]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {μ : Measure Ω} {ρ : Measure Γ}

set_option maxHeartbeats 1000000 in
/-- Independent Gaussian averaging of the weighted potential product, with
the squared fine potential entering only through its integrated mean. -/
theorem integral_integral_gaussian_profile_potential_le (G : Γ→K→ℝ)
    (hG : HasGaussianLaw G ρ) (a : K→H) (ha : ∀ k,‖a k‖^2≤1)
    (hm : ∀ k,∫ γ,G γ k ∂ρ=0) (hc : ∀ k l,∫ γ,G γ k*G γ l ∂ρ=⟪a k,a l⟫)
    (k : J→K) (t : J→ℝ) (w : J→V→ℝ) (hw : ∀ j x,|w j x|≤1)
    (u : I→Ω→V→ℝ) (hu : ∀ i x,Integrable (fun ω=>(u i ω x)^2) μ)
    (W : V→ℝ) (hW : ∀ x,0≤W x)
    (p : I→MvPolynomial K ℝ) (hp : ∀ i,(p i).totalDegree≤2) :
    (∫ ω,∫ γ,∑ x,W x*(∑ j,t j*w j x*G γ (k j))^2*(∑ i,u i ω x*eval (G γ) (p i))^2 ∂ρ ∂μ)≤
      405*(∑ j,|t j|)^2*(∑ i,∫ γ,(eval (G γ) (p i))^2 ∂ρ)*
        (∫ ω,∑ x,W x*(∑ i,(u i ω x)^2) ∂μ) := by
  let C₀ := 405*(∑ j,|t j|)^2*(∑ i,∫ γ,(eval (G γ) (p i))^2 ∂ρ)
  have hC₀ : 0≤C₀ := by
    dsimp [C₀]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun i _=>integral_nonneg fun _=>sq_nonneg _)
  have hI : Integrable (fun ω=>∑ x,W x*(∑ i,(u i ω x)^2)) μ :=
    integrable_finsetSum _ (fun x _=>(integrable_finsetSum _ (fun i _=>hu i x)).const_mul _)
  have hγ (ω : Ω) (x : V) : Integrable (fun γ=>(∑ j,t j*w j x*G γ (k j))^2*(∑ i,u i ω x*eval (G γ) (p i))^2) ρ := by
    let P : MvPolynomial K ℝ := (∑ j,C (t j*w j x)*X (k j))^2*(∑ i,C (u i ω x)*p i)^2
    have h := integrable_eval_gaussian_family G hG P
    refine h.congr (Eventually.of_forall fun γ=>?_ )
    simp [P,map_mul,map_pow,map_sum,eval_C,eval_X]
  rw [←integral_const_mul]
  refine integral_mono_of_nonneg (Eventually.of_forall fun ω=>integral_nonneg fun γ=>
    Finset.sum_nonneg fun x _=>mul_nonneg (mul_nonneg (hW x) (sq_nonneg _)) (sq_nonneg _))
    (hI.const_mul C₀) (Eventually.of_forall fun ω=>?_ )
  change (∫ γ,∑ x,W x*(∑ j,t j*w j x*G γ (k j))^2*(∑ i,u i ω x*eval (G γ) (p i))^2 ∂ρ)≤C₀*(∑ x,W x*(∑ i,(u i ω x)^2))
  rw [integral_finsetSum _ (fun x _=>by
    convert (hγ ω x).const_mul (W x) using 1
    funext γ; ring),Finset.mul_sum]
  simp_rw [←mul_assoc (C₀)]
  apply Finset.sum_le_sum
  intro x _
  have h := integral_gaussian_profile_product_sq_le G hG a ha hm hc k (fun j=>t j*w j x) (fun i=>u i ω x) p hp
  have ht : (∑ j,|t j*w j x|)≤∑ j,|t j| := by
    apply Finset.sum_le_sum
    intro j _
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (hw j x) (abs_nonneg _)).trans_eq (mul_one _)
  have h' : (∫ γ,(∑ j,t j*w j x*G γ (k j))^2*(∑ i,u i ω x*eval (G γ) (p i))^2 ∂ρ)≤C₀*(∑ i,(u i ω x)^2) := by
    refine h.trans ?_
    dsimp [C₀]
    calc
      _ ≤ 405*(∑ j,|t j|)^2*(∑ i,(u i ω x)^2)*(∑ i,∫ γ,(eval (G γ) (p i))^2 ∂ρ) := by
        gcongr
      _ = _ := by ring
  have he : (fun γ=>W x*(∑ j,t j*w j x*G γ (k j))^2*(∑ i,u i ω x*eval (G γ) (p i))^2)=
      fun γ=>W x*((∑ j,t j*w j x*G γ (k j))^2*(∑ i,u i ω x*eval (G γ) (p i))^2) := by funext γ; ring
  rw [he,integral_const_mul]
  exact (mul_le_mul_of_nonneg_left h' (hW x)).trans_eq (by ring)

end OrientedLines
