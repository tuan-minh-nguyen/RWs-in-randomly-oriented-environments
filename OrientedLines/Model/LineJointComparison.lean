module

public import OrientedLines.Model.LineStreamMoments
public import OrientedLines.Analysis.DirectSumResponse

/-! # Joint comparison for the actual finite-cell line responses -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Finset MvPolynomial ContinuousLinearMap
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ} {T : ℝ} [Fact (0 < T)]
variable {K : Type*} [Fintype K] [DecidableEq K]
set_option maxHeartbeats 2000000

theorem hasSum_sq_lineCoeffs_nat (e : ℕ ≃ LineIndex dfix)
    (a : lp (fun _ : LineIndex dfix => ℝ) 2) : HasSum (fun b => (a (e b))^2) (‖a‖^2) := by
  have hs : HasSum (fun b : LineIndex dfix => (a b)^2) (‖a‖^2) := by
    simpa only [ENNReal.toReal_ofNat, Real.rpow_two, Real.norm_eq_abs, sq_abs] using
      (lp.hasSum_norm (p := (2:ℝ≥0∞)) (by norm_num) a)
  exact (Equiv.hasSum_iff e).2 hs

theorem hasSum_line_response_cancel (e : ℕ ≃ LineIndex dfix) (U : Box 3)
    (hU : 0 < U.volume) (ν : ℝ) (m : StreamMultipliers dfix T)
    (a : lp (fun _ : LineIndex dfix => ℝ) 2)
    (ha : ∀ x k l, ⟪a,streamLineCoeffs m x k l⟫=0) :
    HasSum (fun b => a (e b) • U.responseCoefficient ν (fun x k l => streamLineCoeffs m x k l (e b))) 0 := by
  apply U.hasSum_responseCoefficient_of_covariance hU
  intro p
  have h := lp.hasSum_inner (𝕜 := ℝ) a (streamLineCoeffs m p.val.1 p.val.2.1 p.val.2.2)
  rw [ha] at h
  have hs : HasSum (fun b : LineIndex dfix => a b * streamLineCoeffs m p.val.1 p.val.2.1 p.val.2.2 b) 0 :=
    h.congr_fun fun b => by simp [mul_comm]
  exact (Equiv.hasSum_iff e).2 hs

theorem exists_gaussian_line_coarse (e : ℕ ≃ LineIndex dfix)
    (a : K → lp (fun _ : LineIndex dfix => ℝ) 2) :
    ∃ G : (ℕ → ℝ) → K → ℝ,
      TendstoInMeasure (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
        (fun N z k => ∑ b∈range N,a k (e b)*z b) atTop G ∧
      HasGaussianLaw G (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) ∧
      (∀ k, (∫ z,G z k ∂(Measure.infinitePi fun _ : ℕ => gaussianReal 0 1))=0) ∧
      (∀ j k, (∫ z,G z j*G z k ∂(Measure.infinitePi fun _ : ℕ => gaussianReal 0 1))=⟪a j,a k⟫) := by
  let A := fun k b => a k (e b)
  have hAs (k : K) : Summable (fun b => (A k b)^2) := (hasSum_sq_lineCoeffs_nat e (a k)).summable
  obtain ⟨G,hG⟩ := exists_countable_coarse_limit
    (μ:=Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
    (fun b (z : ℕ → ℝ) => z b)
    (iIndepFun_infinitePi (X:=fun _ => id) fun _ => measurable_id)
    (fun b => hasSubgaussianMGF_infinite_iid_coord (gaussianReal 0 1) id measurable_id hasSubgaussianMGF_standard_gaussian b)
    A hAs
  let Z := fun (ω : ℕ → Bool) k => lineField dfix (a k) ((lineOrientationEquiv e).symm ω)
  have hZ : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => fairOrientation)
      (fun N ω k => ∑ b∈range N,A k b*(sgn (ω b):ℝ)) atTop Z :=
    tendstoInMeasure_pi fun k => tendstoInMeasure_lineField_sign e (a k)
  obtain ⟨hLaw,hm,hcov⟩ := countable_coarse_gaussian_covariance fairOrientation (fun b : Bool => (sgn b:ℝ))
    continuous_real_sgn.measurable abs_real_sgn integral_sgn_fairOrientation A hAs Z G hZ
    (by simpa only [integral_sgn_pow_two_fairOrientation,Real.sqrt_one,one_mul] using hG)
  refine ⟨G,hG,hLaw,fun k => (hm k).2,fun j k => ?_⟩
  rw [(hcov j k).2,integral_sgn_pow_two_fairOrientation,one_mul]
  have hs := lp.hasSum_inner (𝕜 := ℝ) (a j) (a k)
  have hs' : HasSum (fun b : ℕ => A j b*A k b) ⟪a j,a k⟫ :=
    (Equiv.hasSum_iff e).2 (show HasSum (fun b : LineIndex dfix => a j b*a k b) ⟪a j,a k⟫ from hs.congr_fun fun b => by simp [mul_comm])
  exact hs'.tsum_eq

theorem jointMomentDifference_lineOrientationEquiv (e : ℕ ≃ LineIndex dfix)
    (q f : Environment dfix → ℝ) (g : ℝ) :
    jointMomentDifference (Measure.infinitePi fun _ : ℕ => fairOrientation)
      (fun ω => q ((lineOrientationEquiv e).symm ω)) g
      (fun ω => f ((lineOrientationEquiv e).symm ω)) =
      jointMomentDifference (environmentLaw dfix) q g f := by
  unfold jointMomentDifference
  rw [← (measurePreserving_lineOrientationEquiv_symm e).integral_comp
      (lineOrientationEquiv e).symm.measurableEmbedding (fun ω => f ω*q ω),
      ← (measurePreserving_lineOrientationEquiv_symm e).integral_comp
      (lineOrientationEquiv e).symm.measurableEmbedding f]

theorem line_response_opNorm_and_sum (e : ℕ ≃ LineIndex dfix)
    (m : StreamMultipliers dfix T) (U : Box 3) (hU : 0 < U.volume) {ν : ℝ} (hν : 1 ≤ ν)
    {V : ℝ} (hV : 0 ≤ V) (h : ∀ i j, ‖m i j‖^2≤V) :
    let L := fun b => U.responseCoefficient ν (fun x k l => streamLineCoeffs m x k l (e b))
    (∀ b, ‖L b‖ ≤ Real.sqrt (2304*V)) ∧
    (∀ (S : Finset ℕ) z, ∑ b ∈ S, (‖L b z‖^2+‖ContinuousLinearMap.adjoint (L b) z‖^2) ≤ 2304*V*‖z‖^2) := by
  dsimp only
  constructor
  · intro b
    have hM (p : ↥U.plaquettes) : (streamLineCoeffs m p.val.1 p.val.2.1 p.val.2.2 (e b))^2≤16*V := by
      have h1 := sum_sq_lineCoeffs_le (streamLineCoeffs m p.val.1 p.val.2.1 p.val.2.2) {e b}
      rw [Finset.sum_singleton] at h1
      exact h1.trans (norm_sq_streamLineCoeffs_le m hV h _ _ _)
    have hh := U.responseCoefficient_opNorm_le hU hν (fun x k l => streamLineCoeffs m x k l (e b)) (show 0≤16*V by positivity) hM
    have he : (16*(3:ℝ)^2*(16*V)) = 2304*V := by ring
    simpa only [Nat.cast_ofNat,he] using hh
  · intro S z
    simpa only [Finset.sum_map,Equiv.toEmbedding_apply] using
      line_stream_operator_bound_of_norm m U hU hν hV h (S.map e.toEmbedding) z


theorem exists_joint_line_response_rate {n : ℕ} (hn : 1≤n)
    (e : ℕ ≃ LineIndex dfix) (m₀ : StreamMultipliers dfix T)
    (U : Fin n → Box 3) (hU : ∀ j, 0 < (U j).volume) {ν : ℝ} (hν : 1≤ν)
    {V M P₀ : ℝ} (hV : 0≤V) (hm₀ : ∀ i j, ‖m₀ i j‖^2≤V) (hM : 1≤M) (hVM : 16*V≤M^2)
    (hP₀ : 0≤P₀) (P : Fin n → Datum 3) (hP : ∀ j i, |(P j).1 i|≤P₀ ∧ |(P j).2 i|≤P₀)
    (a : K → lp (fun _ : LineIndex dfix => ℝ) 2)
    (hA₂ : ∀ k, ‖a k‖^2≤1) {η : ℝ} (hη : 0≤η)
    (hA : ∀ k b, |a k b|≤η) (hcancel : ∀ k x i j, ⟪a k,streamLineCoeffs m₀ x i j⟫=0)
    (p : MvPolynomial K ℝ) (m : ℕ) (hm : 1≤m)
    (hp : p.totalDegree≤m) (hcoeff : ∑ d∈p.support,|p.coeff d|≤1)
    (B : (j : Fin n) → (U j).ResponseSpace →L[ℝ] (U j).ResponseSpace)
    (hB : ∀ j,‖B j‖≤1) (hsym : ∀ j x y,⟪B j x,y⟫=⟪x,B j y⟫)
    (R₀ A₀ : ℝ) (hR₀ : 1≤R₀) (hA₀ : 0≤A₀) (hηR : η≤A₀/R₀) :
    let C := Real.sqrt (2304*V)
    let D := 2304*V
    let Q := (lineTrialMomentBound ν M P₀ (2*n))^(2*n)
    let Z := fun (ω : Environment dfix) k => lineField dfix (a k) ω
    let ρ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
    let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m₀ i j)))
    let Y := fun ω j => transformedMinimizer ((U j).responseVariations ν) ((U j).responseBase ν (P j))
      (1+(U j).responseCoefficient ν (κ ω))
    let F := fun ω => ∏ j,⟪Y ω j,B j (Y ω j)⟫
    let M₀ := (n+1:ℝ)^(2*n-1)*(1+n*Q)
    let W := (m+1:ℝ)^(2*m-1)*(1+m*(2*Real.exp (1/2)*((2*m:ℕ).factorial:ℝ)))
    let J := (2/3)*((m:ℝ)+3*m^2+3*m^3+m^4)*affineComparisonMoment m 1 m
      (streamProductMoment (4*C) (32*D) (4^(2*n)*Q) n)
    ∃ G : (ℕ → ℝ) → K → ℝ, HasGaussianLaw G ρ ∧
      (∀ k, (∫ z,G z k ∂ρ)=0) ∧
      (∀ j k, (∫ z,G z j*G z k ∂ρ)=⟪a j,a k⟫) ∧
      |jointMomentDifference (environmentLaw dfix) (fun ω => eval (Z ω) p) (∫ z,eval (G z) p ∂ρ) F|≤
        (n*2^n*Real.sqrt M₀*Real.sqrt W+2^n*J*A₀*4^n)*R₀^(-(1:ℝ)/(n+1)) := by
  classical
  dsimp only
  let C := Real.sqrt (2304*V)
  let D := 2304*V
  let Q := (lineTrialMomentBound ν M P₀ (2*n))^(2*n)
  let Q' := (lineTrialMomentBound ν M P₀ (4*n))^(4*n)
  have hν₀ : 0<ν := zero_lt_one.trans_le hν
  have hC : 0≤C := Real.sqrt_nonneg _
  have hD : 0≤D := by dsimp [D]; positivity
  have hQ : 0≤Q := pow_nonneg (lineTrialMomentBound_nonneg hν₀) _
  have hQ' : 0≤Q' := pow_nonneg (lineTrialMomentBound_nonneg hν₀) _
  let H := fun j => (U j).ResponseSpace
  let V' := fun j => (U j).responseVariations ν
  let x := fun j => (U j).responseBase ν (P j)
  let L := fun j b => (U j).responseCoefficient ν (fun x k l => streamLineCoeffs m₀ x k l (e b))
  let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m₀ i j)))
  let S := fun ω j => (U j).responseCoefficient ν (κ ((lineOrientationEquiv e).symm ω))
  let A := fun k b => a k (e b)
  let Z := fun (ω : ℕ → Bool) k => lineField dfix (a k) ((lineOrientationEquiv e).symm ω)
  let ξ := fun b : Bool => (sgn b:ℝ)
  have hL : ∀ j b c z,L j b (L j c z)=0 := fun j b c z =>
    (U j).responseCoefficient_mul_zero ν _ _ z
  have hbound : ∀ j b, ‖L j b‖≤C := fun j =>
    (line_response_opNorm_and_sum e m₀ (U j) (hU j) hν hV hm₀).1
  have hsum : ∀ j (s : Finset ℕ) (z : H j), ∑ b∈s,(‖L j b z‖^2+‖ContinuousLinearMap.adjoint (L j b) z‖^2)≤D*‖z‖^2 :=
    fun j => (line_response_opNorm_and_sum e m₀ (U j) (hU j) hν hV hm₀).2
  have hc : ∀ j k,Tendsto (fun N => ∑ b∈range N,A k b • L j b) atTop (𝓝 0) :=
    fun j k => (hasSum_line_response_cancel e (U j) (hU j) ν m₀ (a k) (hcancel k)).tendsto_sum_nat
  have hAs (k : K) : Summable (fun b => (A k b)^2) := (hasSum_sq_lineCoeffs_nat e (a k)).summable
  have hA₂' (k : K) : ∑' b,(A k b)^2≤1 := (hasSum_sq_lineCoeffs_nat e (a k)).tsum_eq.le.trans (hA₂ k)
  have hZt : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => fairOrientation)
      (fun N ω k => ∑ b∈range N,A k b*ξ (ω b)) atTop Z :=
    tendstoInMeasure_pi fun k => tendstoInMeasure_lineField_sign e (a k)
  have hSt : ∀ j,TendstoInMeasure (Measure.infinitePi fun _ : ℕ => fairOrientation)
      (fun N ω => ∑ b∈range N,ξ (ω b) • L j b) atTop (fun ω => S ω j) :=
    fun j => tendstoInMeasure_stream_operator_sign e m₀ (U j) (hU j) ν
  obtain ⟨G,hGt,hLaw,hmean,hcov⟩ := exists_gaussian_line_coarse e a
  refine ⟨G,hLaw,hmean,hcov,?_⟩
  have hGt' : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
      (fun N z k => ∑ b∈range N,(Real.sqrt (∫ x,ξ x^2 ∂fairOrientation)*A k b)*z b) atTop G := by
    simpa only [ξ,integral_sgn_pow_two_fairOrientation,Real.sqrt_one,one_mul] using hGt
  have hmom (N : ℕ) (j : Fin n) :
      (∫ ω, (partialStreamEnergy (V' j) (x j) (L j) ξ N ω)^(2*n) ∂(Measure.infinitePi fun _ : ℕ => fairOrientation))≤Q :=
    integral_partial_lineStreamEnergy_uniform e m₀ (U j) (hU j) hν₀ hV hm₀ hM hVM (P j) hP₀ (hP j) N (2*n) (by omega)
  have hmom' (N : ℕ) (j : Fin n) :
      (∫ ω, (partialStreamEnergy (V' j) (x j) (L j) ξ N ω)^(4*n) ∂(Measure.infinitePi fun _ : ℕ => fairOrientation))≤Q' :=
    integral_partial_lineStreamEnergy_uniform e m₀ (U j) (hU j) hν₀ hV hm₀ hM hVM (P j) hP₀ (hP j) N (4*n) (by omega)
  have hh := abs_countable_quadratic_response_rate_of_limits_dependent fairOrientation hn H ξ
    continuous_real_sgn abs_real_sgn integral_sgn_fairOrientation integral_sgn_pow_three_fairOrientation
    V' x L hL A p m hm hp hcoeff hC hD hQ hQ' hη hbound hsum hc hmom hmom'
    (fun k b => hA k (e b)) hAs hA₂' S Z G hSt hZt hGt' B hB hsym R₀ A₀ hR₀ hA₀ hηR
  dsimp only at hh
  let f := fun ω : Environment dfix => ∏ j,
    ⟪transformedMinimizer (V' j) (x j) (1+(U j).responseCoefficient ν (κ ω)),
        B j (transformedMinimizer (V' j) (x j) (1+(U j).responseCoefficient ν (κ ω)))⟫
  let q := fun ω : Environment dfix => eval (fun k => lineField dfix (a k) ω) p
  have he := jointMomentDifference_lineOrientationEquiv e q f (∫ z,eval (G z) p ∂(Measure.infinitePi fun _ : ℕ => gaussianReal 0 1))
  rw [← he]
  exact hh


theorem exists_joint_line_bilinear_comparison {n : ℕ} (hn : 1≤n)
    (e : ℕ ≃ LineIndex dfix) (m₀ : StreamMultipliers dfix T)
    (U : Fin n → Box 3) (hU : ∀ j, 0 < (U j).volume) {ν : ℝ} (hν : 1≤ν)
    {V M P₀ : ℝ} (hV : 0≤V) (hm₀ : ∀ i j, ‖m₀ i j‖^2≤V) (hM : 1≤M) (hVM : 16*V≤M^2)
    (hP₀ : 0≤P₀) (P : Fin n → Datum 3) (hP : ∀ j i, |(P j).1 i|≤P₀ ∧ |(P j).2 i|≤P₀)
    (P' : Fin n → Datum 3) (hP' : ∀ j i, |(P' j).1 i|≤P₀ ∧ |(P' j).2 i|≤P₀)
    (a : K → lp (fun _ : LineIndex dfix => ℝ) 2)
    (hA₂ : ∀ k, ‖a k‖^2≤1) {η : ℝ} (hη : 0≤η)
    (hA : ∀ k b, |a k b|≤η) (hcancel : ∀ k x i j, ⟪a k,streamLineCoeffs m₀ x i j⟫=0)
    (p : MvPolynomial K ℝ) (m : ℕ) (hm : 1≤m)
    (hp : p.totalDegree≤m) (hcoeff : ∑ d∈p.support,|p.coeff d|≤1)

    : let C := Real.sqrt (2304*V)
      let D := 2304*V
      let Q := (lineTrialMomentBound ν M P₀ (2*n))^(2*n)
      let Z := fun (ω : Environment dfix) k => lineField dfix (a k) ω
      let ρ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
      let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m₀ i j)))
      let F := fun ω => ∏ j,(U j).coarseBil (hU j) (fun _ _ => (show 0<ν from zero_lt_one.trans_le hν)) (κ ω) (P j) (P' j)
      ∃ G : (ℕ → ℝ) → K → ℝ, HasGaussianLaw G ρ ∧
        (∀ k, (∫ z,G z k ∂ρ)=0) ∧
        (∀ j k, (∫ z,G z j*G z k ∂ρ)=⟪a j,a k⟫) ∧
        |jointMomentDifference (environmentLaw dfix) (fun ω => eval (Z ω) p) (∫ z,eval (G z) p ∂ρ) F|≤
        2^n*(η*((2/3)*((m:ℝ)+3*m^2+3*m^3+m^4)*affineComparisonMoment m 1 m (streamProductMoment C D Q n))) := by
  classical
  dsimp only
  let C := Real.sqrt (2304*V)
  let D := 2304*V
  let Q := (lineTrialMomentBound ν M P₀ (2*n))^(2*n)
  let Q' := (lineTrialMomentBound ν M P₀ (4*n))^(4*n)
  have hν₀ : 0<ν := zero_lt_one.trans_le hν
  have hC : 0≤C := Real.sqrt_nonneg _
  have hD : 0≤D := by dsimp [D]; positivity
  have hQ : 0≤Q := pow_nonneg (lineTrialMomentBound_nonneg hν₀) _
  have hQ' : 0≤Q' := pow_nonneg (lineTrialMomentBound_nonneg hν₀) _
  let H := fun j => (U j).ResponseSpace
  let V' := fun j => (U j).responseVariations ν
  let x := fun j => (U j).responseBase ν (P j)
  let y := fun j => (U j).responseBase ν (P' j)
  let L := fun j b => (U j).responseCoefficient ν (fun x k l => streamLineCoeffs m₀ x k l (e b))
  let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m₀ i j)))
  let S := fun ω j => (U j).responseCoefficient ν (κ ((lineOrientationEquiv e).symm ω))
  let A := fun k b => a k (e b)
  let Z := fun (ω : ℕ → Bool) k => lineField dfix (a k) ((lineOrientationEquiv e).symm ω)
  let ξ := fun b : Bool => (sgn b:ℝ)
  have hL : ∀ j b c z,L j b (L j c z)=0 := fun j b c z =>
    (U j).responseCoefficient_mul_zero ν _ _ z
  have hbound : ∀ j b, ‖L j b‖≤C := fun j =>
    (line_response_opNorm_and_sum e m₀ (U j) (hU j) hν hV hm₀).1
  have hsum : ∀ j (s : Finset ℕ) (z : H j), ∑ b∈s,(‖L j b z‖^2+‖ContinuousLinearMap.adjoint (L j b) z‖^2)≤D*‖z‖^2 :=
    fun j => (line_response_opNorm_and_sum e m₀ (U j) (hU j) hν hV hm₀).2
  have hc : ∀ j k,Tendsto (fun N => ∑ b∈range N,A k b • L j b) atTop (𝓝 0) :=
    fun j k => (hasSum_line_response_cancel e (U j) (hU j) ν m₀ (a k) (hcancel k)).tendsto_sum_nat
  have hAs (k : K) : Summable (fun b => (A k b)^2) := (hasSum_sq_lineCoeffs_nat e (a k)).summable
  have hA₂' (k : K) : ∑' b,(A k b)^2≤1 := (hasSum_sq_lineCoeffs_nat e (a k)).tsum_eq.le.trans (hA₂ k)
  have hZt : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => fairOrientation)
      (fun N ω k => ∑ b∈range N,A k b*ξ (ω b)) atTop Z :=
    tendstoInMeasure_pi fun k => tendstoInMeasure_lineField_sign e (a k)
  have hSt : ∀ j,TendstoInMeasure (Measure.infinitePi fun _ : ℕ => fairOrientation)
      (fun N ω => ∑ b∈range N,ξ (ω b) • L j b) atTop (fun ω => S ω j) :=
    fun j => tendstoInMeasure_stream_operator_sign e m₀ (U j) (hU j) ν
  obtain ⟨G,hGt,hLaw,hmean,hcov⟩ := exists_gaussian_line_coarse e a
  refine ⟨G,hLaw,hmean,hcov,?_⟩
  have hGt' : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
      (fun N z k => ∑ b∈range N,(Real.sqrt (∫ x,ξ x^2 ∂fairOrientation)*A k b)*z b) atTop G := by
    simpa only [ξ,integral_sgn_pow_two_fairOrientation,Real.sqrt_one,one_mul] using hGt

  have hmom (N : ℕ) (j : Fin n) (b : Bool) :
      (∫ ω, (partialStreamEnergy (V' j) ((1/2:ℝ) • (if b then x j+y j else x j-y j)) (L j) ξ N ω)^(2*n)
        ∂(Measure.infinitePi fun _ : ℕ => fairOrientation))≤Q := by
    rw [show (1/2:ℝ) • (if b then x j+y j else x j-y j) =
      (U j).responseBase ν ((1/2:ℝ) • (if b then P j+P' j else P j-P' j)) from
        (responseBase_half_add_sub (U j) ν (P j) (P' j) b).symm]
    exact integral_partial_lineStreamEnergy_uniform e m₀ (U j) (hU j) hν₀ hV hm₀ hM hVM _ hP₀
      (abs_half_add_sub_datum_le (P j) (P' j) (hP j) (hP' j) b) N (2*n) (by omega)
  have hmom' (N : ℕ) (j : Fin n) (b : Bool) :
      (∫ ω, (partialStreamEnergy (V' j) ((1/2:ℝ) • (if b then x j+y j else x j-y j)) (L j) ξ N ω)^(4*n)
        ∂(Measure.infinitePi fun _ : ℕ => fairOrientation))≤Q' := by
    rw [show (1/2:ℝ) • (if b then x j+y j else x j-y j) =
      (U j).responseBase ν ((1/2:ℝ) • (if b then P j+P' j else P j-P' j)) from
        (responseBase_half_add_sub (U j) ν (P j) (P' j) b).symm]
    exact integral_partial_lineStreamEnergy_uniform e m₀ (U j) (hU j) hν₀ hV hm₀ hM hVM _ hP₀
      (abs_half_add_sub_datum_le (P j) (P' j) (hP j) (hP' j) b) N (4*n) (by omega)
  have hh := abs_countable_polarised_energy_comparison_of_limits_dependent fairOrientation hn H ξ
    continuous_real_sgn abs_real_sgn integral_sgn_fairOrientation integral_sgn_pow_three_fairOrientation
    V' x y L hL A p m hm hp hcoeff hC hD hQ hQ' hη hbound hsum hc hmom hmom'
    (fun k b => hA k (e b)) hAs hA₂' S Z G hSt hZt hGt'
  dsimp only at hh
  let f := fun ω : Environment dfix => ∏ j,(U j).coarseBil (hU j) (fun _ _ => hν₀) (κ ω) (P j) (P' j)
  let q := fun ω : Environment dfix => eval (fun k => lineField dfix (a k) ω) p
  have he := jointMomentDifference_lineOrientationEquiv e q f (∫ z,eval (G z) p ∂(Measure.infinitePi fun _ : ℕ => gaussianReal 0 1))
  rw [← he]
  simpa only [f,Box.coarseBil_eq_response_inner,V',x,y,S,q,Z] using hh


theorem integral_lineField_mul_eq_inner (a b : lp (fun _ : LineIndex dfix => ℝ) 2) :
    (∫ ω, lineField dfix a ω * lineField dfix b ω ∂environmentLaw dfix) = ⟪a,b⟫ := by
  rw [← inner_lineField,L2.inner_def]
  simp [mul_comm]

theorem covariance_lineField_stream_eq_inner
    (a : lp (fun _ : LineIndex dfix => ℝ) 2) (m : StreamMultipliers dfix T)
    (x : Site 3) (k l : Axis) :
    (∫ ω, lineField dfix a ω * stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m i j))) ω x k l
      ∂environmentLaw dfix) = ⟪a,streamLineCoeffs m x k l⟫ := by
  rw [← integral_lineField_mul_eq_inner]
  apply integral_congr_ae
  filter_upwards [ae_lineField_streamLineCoeffs m x k l] with ω hω
  rw [hω]

end OrientedLines
