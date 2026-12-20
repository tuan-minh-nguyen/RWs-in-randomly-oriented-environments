module

public import OrientedLines.Model.LineStreamMoments
public import OrientedLines.Analysis.DirectSumResponse
public import OrientedLines.Analysis.ResponseConstants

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

open MeasureTheory ProbabilityTheory Set Filter Finset MvPolynomial
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ} {T : ℝ} [Fact (0 < T)]

theorem lineTrialMomentBound_le {ν M P₀ S : ℝ} {n m : ℕ}
    (hS : 1≤S) (hν : 1≤ν) (hνS : ν≤S) (hM : 1≤M) (hMS : M≤S)
    (hP₀ : 0≤P₀) (hPS : P₀≤S) :
    lineTrialMomentBound ν M P₀ (2*n) ≤ 100000000*(n+m+1:ℝ)^2*S^4 := by
  have hS₀ : 0≤S := by linarith
  have hνinv : ν⁻¹≤1 := inv_le_one_of_one_le₀ hν
  have hE : Real.exp (1/2) ≤ 3 := by
    have hh := Real.exp_bound_div_one_sub_of_interval (x:=1/2) (by norm_num) (by norm_num)
    norm_num at hh
    linarith
  let W := (n+m+1:ℝ)
  have hW : 1≤W := by dsimp [W]; linarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) m]
  have hB : 2*Real.exp (1/2)*(2*(2*n:ℕ):ℝ)*M≤24*W*S := by
    calc
      _ = 2*Real.exp (1/2)*(4*(n:ℝ))*M := by push_cast; ring
      _ ≤ 2*3*(4*W)*S := by
        have hnW : (n:ℝ)≤W := by dsimp [W]; linarith [Nat.cast_nonneg (α:=ℝ) m]
        gcongr
      _ = _ := by ring
  have hfirst : ν*(3*P₀^2)≤3*S^3 := by
    calc
      _ ≤ S*(3*S^2) := by gcongr
      _ = _ := by ring
  have hsecond : 2*ν⁻¹*(3*P₀^2)≤6*S^2 := by
    calc
      _ ≤ 2*1*(3*S^2) := by gcongr
      _ = _ := by ring
  have hthird : 6*ν⁻¹*(8*(3*P₀)*(2*Real.exp (1/2)*(2*(2*n:ℕ):ℝ)*M))^2 ≤
      1990656*W^2*S^4 := by
    calc
      _ ≤ 6*1*(8*(3*S)*(24*W*S))^2 := by gcongr
      _ = _ := by ring
  have hA : S^3≤W^2*S^4 := by
    calc
      S^3 ≤ S^4 := pow_le_pow_right₀ hS (by norm_num)
      _ ≤ W^2*S^4 := by
        have hh : 1≤W^2 := one_le_pow₀ hW
        simpa only [one_mul] using mul_le_mul_of_nonneg_right hh (pow_nonneg hS₀ 4)
  have hB' : S^2≤W^2*S^4 := (pow_le_pow_right₀ hS (by norm_num : (2:ℕ)≤3)).trans hA
  unfold lineTrialMomentBound
  change ν*(3*P₀^2)+2*ν⁻¹*(3*P₀^2)+6*ν⁻¹*(8*(3*P₀)*(2*Real.exp (1/2)*(2*(2*n:ℕ):ℝ)*M))^2 ≤ _
  nlinarith [mul_nonneg (sq_nonneg W) (pow_nonneg hS₀ 4)]

theorem line_response_prefactor_bounds {ν M P₀ V A₀ S : ℝ} {n m : ℕ}
    (hn : 1≤n) (hm : 1≤m) (hS : 1≤S) (hν : 1≤ν) (hνS : ν≤S)
    (hM : 1≤M) (hMS : M≤S) (hP₀ : 0≤P₀) (hPS : P₀≤S)
    (hV : 0≤V) (hVS : V≤S) (hA : 0≤A₀) (hAS : A₀≤S) :
    let K := 100000000*(n+m+1:ℝ)^2*S^4
    let C := Real.sqrt (2304*V)
    let D := 2304*V
    let Q := (lineTrialMomentBound ν M P₀ (2*n))^(2*n)
    let M₀ := (n+1:ℝ)^(2*n-1)*(1+n*Q)
    let W := (m+1:ℝ)^(2*m-1)*(1+m*(2*Real.exp (1/2)*((2*m:ℕ).factorial:ℝ)))
    let J := (2/3)*((m:ℝ)+3*m^2+3*m^3+m^4)*affineComparisonMoment m 1 m
      (streamProductMoment (4*C) (32*D) (4^(2*n)*Q) n)
    (n*2^n*Real.sqrt M₀*Real.sqrt W+2^n*J*A₀*4^n≤K^(300*(n+m+1))) ∧
    (2^n*A₀*((2/3)*((m:ℝ)+3*m^2+3*m^3+m^4)*affineComparisonMoment m 1 m
      (streamProductMoment C D Q n))≤K^(300*(n+m+1))) := by
  dsimp only
  let K := 100000000*(n+m+1:ℝ)^2*S^4
  let C := Real.sqrt (2304*V)
  let D := 2304*V
  let Q := (lineTrialMomentBound ν M P₀ (2*n))^(2*n)
  have h1 : (1:ℝ)≤n+m+1 := by linarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) m]
  have hW : 1≤(n+m+1:ℝ)^2 := one_le_pow₀ h1
  have hS4 : 1≤S^4 := one_le_pow₀ hS
  have hK : 100000000≤K := by dsimp [K]; nlinarith [mul_nonneg (sub_nonneg.mpr hW) (sub_nonneg.mpr hS4)]
  have hKS : 100000000*S≤K := by
    have hh : S≤S^4 := by
      simpa only [pow_one] using pow_le_pow_right₀ hS (by norm_num : (1:ℕ)≤4)
    dsimp [K]
    nlinarith [mul_nonneg (sub_nonneg.mpr hW) (show 0≤S^4 by positivity)]
  have hnK : (n:ℝ)+1≤K := by
    have hh : (n:ℝ)+1≤(n+m+1:ℝ)^2 := by
      have h₀ : (n:ℝ)≤n+m := by linarith [Nat.cast_nonneg (α:=ℝ) m]
      nlinarith
    dsimp [K]
    nlinarith [mul_nonneg (show 0≤(n+m+1:ℝ)^2 by positivity) (sub_nonneg.mpr hS4)]
  have hmK : (2*m:ℕ)≤K := by
    push_cast
    have hh : 2*(m:ℝ)≤(n+m+1:ℝ)^2 := by nlinarith
    dsimp [K]
    nlinarith [mul_nonneg (show 0≤(n+m+1:ℝ)^2 by positivity) (sub_nonneg.mpr hS4)]
  have hExp : 2*Real.exp (1/2)≤K := by
    have hh := Real.exp_bound_div_one_sub_of_interval (x:=1/2) (by norm_num) (by norm_num)
    norm_num at hh
    linarith
  have hC : 0≤C := Real.sqrt_nonneg _
  have hD : 0≤D := by dsimp [D]; positivity
  have hQ : 0≤Q := pow_nonneg (lineTrialMomentBound_nonneg (zero_lt_one.trans_le hν)) _
  have hCK : C≤K := by
    have hh : C≤48*S := by
      apply (sq_le_sq₀ hC (by positivity)).mp
      dsimp [C]
      rw [Real.sq_sqrt (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hS) (show 0≤S by positivity)]
    linarith
  have hDK : D≤K := by dsimp [D]; linarith
  have hQK : Q≤K^(2*n) :=
    pow_le_pow_left₀ (lineTrialMomentBound_nonneg (zero_lt_one.trans_le hν))
      (lineTrialMomentBound_le hS hν hνS hM hMS hP₀ hPS) _
  have hAK : A₀≤K := by linarith
  exact ⟨countable_response_prefactor_le_power hn hm hK hExp hnK hmK hC hD hQ hA hCK hDK hQK hAK,
    countable_polarisation_prefactor_le_power hn hm hK hExp hnK hmK hC hD hQ hA hCK hDK hQK hAK⟩

end OrientedLines

open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ} {T : ℝ} [Fact (0 < T)]
variable {J : Type*} [Fintype J] [DecidableEq J]

theorem integral_partial_lineBlockEnergy_uniform (e : ℕ ≃ LineIndex dfix)
    (m : StreamMultipliers dfix T) (U : J → Box 3)
    (hU : ∀ j, 0 < (U j).volume) {ν : ℝ} (hν : 0 < ν)
    {V M P₀ : ℝ} (hV : 0≤V) (h : ∀ i j, ‖m i j‖^2≤V) (hM : 1≤M) (hVM : 16*V≤M^2)
    (P : J → Datum 3) (hP : ∑ j, datumNormSq (P j)≤P₀^2) (N k : ℕ) (hk : 1≤k) :
    ∫ ω, (partialStreamEnergy
      (responseBlockVariations (fun j => (U j).ResponseSpace) (fun j => (U j).responseVariations ν))
      (WithLp.toLp 2 (fun j => (U j).responseBase ν (P j)))
      (fun b => responseBlockOp (fun j => (U j).ResponseSpace)
        (fun j => (U j).responseCoefficient ν (fun x r l => streamLineCoeffs m x r l (e b))))
      (fun b : Bool => (sgn b:ℝ)) N ω)^k ∂(Measure.infinitePi fun _ : ℕ => fairOrientation) ≤
        (lineTrialMomentBound ν M P₀ k)^k := by
  simp_rw [partialStreamEnergy_responseBlock]
  let F := fun ω => ∑ j, partialStreamEnergy ((U j).responseVariations ν) ((U j).responseBase ν (P j))
      (fun b => (U j).responseCoefficient ν (fun x k l => streamLineCoeffs m x k l (e b)))
      (fun b : Bool => (sgn b:ℝ)) N ω
  have hmem (j : J) : MemLp (partialStreamEnergy ((U j).responseVariations ν) ((U j).responseBase ν (P j))
      (fun b => (U j).responseCoefficient ν (fun x k l => streamLineCoeffs m x k l (e b)))
      (fun b : Bool => (sgn b:ℝ)) N) (k:ℝ≥0∞) (Measure.infinitePi fun _ : ℕ => fairOrientation) :=
    memLp_partialStreamEnergy fairOrientation _ _ _
      (fun b c z => (U j).responseCoefficient_mul_zero ν _ _ z) _ continuous_real_sgn N _
  have hmeas : AEStronglyMeasurable F (Measure.infinitePi fun _ : ℕ => fairOrientation) := by
    let f := fun j => partialStreamEnergy ((U j).responseVariations ν) ((U j).responseBase ν (P j))
      (fun b => (U j).responseCoefficient ν (fun x k l => streamLineCoeffs m x k l (e b)))
      (fun b : Bool => (sgn b:ℝ)) N
    have heq : (∑ j,f j) = F := by
      funext ω
      exact Finset.sum_apply ω _ _
    rw [← heq]
    exact Finset.aestronglyMeasurable_sum _ (fun j _ => (hmem j).aestronglyMeasurable)
  have hnon (ω : ℕ → Bool) : 0≤F ω := by
    dsimp [F]
    apply Finset.sum_nonneg
    intro j _
    rw [partialStreamEnergy_eq]
    positivity
  change (∫ ω, F ω^k ∂_) ≤ _
  rw [← lpNorm_pow_eq_integral_nonneg (by omega : k≠0) hmeas hnon]
  apply pow_le_pow_left₀ lpNorm_nonneg _ k
  rw [lineTrialMomentBound_scale]
  exact (lpNorm_sum_partial_lineStreamEnergy_normalized e m U hU hν hV h hM hVM P N k hk).trans
    (mul_le_mul_of_nonneg_right hP (lineTrialMomentBound_nonneg hν))

end OrientedLines

open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial ContinuousLinearMap
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ} {T : ℝ} [Fact (0 < T)]
section
variable {J : Type*} [Fintype J] [DecidableEq J]

set_option maxHeartbeats 500000 in
theorem tendstoInMeasure_lineBlock_operator_sign
    (e : ℕ ≃ LineIndex dfix) (m : StreamMultipliers dfix T) (U : J → Box 3)
    (hU : ∀ j, 0 < (U j).volume) (ν : ℝ) :
    let H := fun j => (U j).ResponseSpace
    let L := fun j b => (U j).responseCoefficient ν (fun x k l => streamLineCoeffs m x k l (e b))
    let S := fun j ω => (U j).responseCoefficient ν
      (stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m i j))) ((lineOrientationEquiv e).symm ω))
    let ξ := fun b : Bool => (sgn b:ℝ)
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ => fairOrientation)
      (fun N ω => ∑ b∈range N,ξ (ω b) • responseBlockOp H (fun j => L j b)) atTop
      (fun ω => responseBlockOp H (fun j => S j ω)) := by
  intro H L S ξ
  have ht0 (j : J) : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => fairOrientation)
      (fun N ω => ∑ b∈range N,ξ (ω b) • L j b) atTop (S j) :=
    tendstoInMeasure_stream_operator_sign e m (U j) (hU j) ν
  have he : (fun (N : ℕ) (ω : ℕ → Bool) => ∑ b∈range N,ξ (ω b) • responseBlockOp H (fun j => L j b)) =
      (fun (N : ℕ) (ω : ℕ → Bool) => responseBlockOp H (fun j => ∑ b∈range N,ξ (ω b) • L j b)) := by
    funext N ω
    exact (responseBlockOp_sum H (range N) L (fun b => ξ (ω b))).symm
  rw [he]
  exact tendstoInMeasure_responseBlock (J:=J) (Ω:=ℕ → Bool) (μ:=Measure.infinitePi fun _ : ℕ => fairOrientation) H
    (fun j N ω => ∑ b∈range N,ξ (ω b) • L j b) S ht0


end
variable {K : Type*} [Fintype K] [DecidableEq K]
set_option maxHeartbeats 2000000 in
theorem exists_joint_line_block_response_rate {n : ℕ} (hn : 1≤n) {J : Fin n → Type*} [∀ j, Fintype (J j)] [∀ j, DecidableEq (J j)]
    (e : ℕ ≃ LineIndex dfix) (m₀ : StreamMultipliers dfix T)
    (U : (j : Fin n) → J j → Box 3) (hU : ∀ j l, 0 < (U j l).volume) {ν : ℝ} (hν : 1≤ν)
    {V M P₀ : ℝ} (hV : 0≤V) (hm₀ : ∀ i j, ‖m₀ i j‖^2≤V) (hM : 1≤M) (hVM : 16*V≤M^2)
    (_hP₀ : 0≤P₀) (P : (j : Fin n) → J j → Datum 3) (hP : ∀ j, ∑ l,datumNormSq (P j l)≤P₀^2)
    (a : K → lp (fun _ : LineIndex dfix => ℝ) 2)
    (hA₂ : ∀ k, ‖a k‖^2≤1) {η : ℝ} (hη : 0≤η)
    (hA : ∀ k b, |a k b|≤η) (hcancel : ∀ k x i j, ⟪a k,streamLineCoeffs m₀ x i j⟫=0)
    (p : MvPolynomial K ℝ) (m : ℕ) (hm : 1≤m)
    (hp : p.totalDegree≤m) (hcoeff : ∑ d∈p.support,|p.coeff d|≤1)
    (B : (j : Fin n) → ResponseDirectSum (fun l => (U j l).ResponseSpace) →L[ℝ] ResponseDirectSum (fun l => (U j l).ResponseSpace))
    (hB : ∀ j,‖B j‖≤1) (hsym : ∀ j x y,⟪B j x,y⟫=⟪x,B j y⟫)
    (R₀ A₀ : ℝ) (hR₀ : 1≤R₀) (hA₀ : 0≤A₀) (hηR : η≤A₀/R₀) :
    let C := Real.sqrt (2304*V)
    let D := 2304*V
    let Q := (lineTrialMomentBound ν M P₀ (2*n))^(2*n)
    let Z := fun (ω : Environment dfix) k => lineField dfix (a k) ω
    let ρ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
    let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m₀ i j)))
    let Y := fun ω j => transformedMinimizer
      (responseBlockVariations (fun l => (U j l).ResponseSpace) (fun l => (U j l).responseVariations ν))
      (WithLp.toLp 2 (fun l => (U j l).responseBase ν (P j l)))
      (1+responseBlockOp (fun l => (U j l).ResponseSpace) (fun l => (U j l).responseCoefficient ν (κ ω)))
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
  let H₀ := fun j l => (U j l).ResponseSpace
  let H := fun j => ResponseDirectSum (H₀ j)
  let V' := fun j => responseBlockVariations (H₀ j) (fun l => (U j l).responseVariations ν)
  let x := fun j => WithLp.toLp 2 (fun l => (U j l).responseBase ν (P j l))
  let L₀ := fun j l b => (U j l).responseCoefficient ν (fun x k l => streamLineCoeffs m₀ x k l (e b))
  let L := fun j b => responseBlockOp (H₀ j) (fun l => L₀ j l b)
  let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m₀ i j)))
  let S₀ := fun ω j l => (U j l).responseCoefficient ν (κ ((lineOrientationEquiv e).symm ω))
  let S := fun ω j => responseBlockOp (H₀ j) (fun l => S₀ ω j l)
  let A := fun k b => a k (e b)
  let Z := fun (ω : ℕ → Bool) k => lineField dfix (a k) ((lineOrientationEquiv e).symm ω)
  let ξ := fun b : Bool => (sgn b:ℝ)
  have hL : ∀ j b c z,L j b (L j c z)=0 := fun j b c z =>
    responseBlockOp_mul_zero (H₀ j) _ _ (fun l z => (U j l).responseCoefficient_mul_zero ν _ _ z) z
  have hbound : ∀ j b, ‖L j b‖≤C := fun j b =>
    norm_responseBlockOp_le (H₀ j) _ hC fun l => (line_response_opNorm_and_sum e m₀ (U j l) (hU j l) hν hV hm₀).1 b
  have hsum : ∀ j (s : Finset ℕ) (z : H j), ∑ b∈s,(‖L j b z‖^2+‖ContinuousLinearMap.adjoint (L j b) z‖^2)≤D*‖z‖^2 :=
    fun j s z => sum_sq_responseBlockOp_le (H₀ j) s (L₀ j) (fun l => (line_response_opNorm_and_sum e m₀ (U j l) (hU j l) hν hV hm₀).2 s) z
  have hc : ∀ j k,Tendsto (fun N => ∑ b∈range N,A k b • L j b) atTop (𝓝 0) :=
    fun j k => tendsto_responseBlockOp_sum_zero (H₀ j) (L₀ j) (A k) (fun l => (hasSum_line_response_cancel e (U j l) (hU j l) ν m₀ (a k) (hcancel k)).tendsto_sum_nat)
  have hAs (k : K) : Summable (fun b => (A k b)^2) := (hasSum_sq_lineCoeffs_nat e (a k)).summable
  have hA₂' (k : K) : ∑' b,(A k b)^2≤1 := (hasSum_sq_lineCoeffs_nat e (a k)).tsum_eq.le.trans (hA₂ k)
  have hZt : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => fairOrientation)
      (fun N ω k => ∑ b∈range N,A k b*ξ (ω b)) atTop Z :=
    tendstoInMeasure_pi fun k => tendstoInMeasure_lineField_sign e (a k)
  have hSt : ∀ j,TendstoInMeasure (Measure.infinitePi fun _ : ℕ => fairOrientation)
      (fun N ω => ∑ b∈range N,ξ (ω b) • L j b) atTop (fun ω => S ω j) :=
    fun j => tendstoInMeasure_lineBlock_operator_sign e m₀ (U j) (hU j) ν
  obtain ⟨G,hGt,hLaw,hmean,hcov⟩ := exists_gaussian_line_coarse e a
  refine ⟨G,hLaw,hmean,hcov,?_⟩
  have hGt' : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
      (fun N z k => ∑ b∈range N,(Real.sqrt (∫ x,ξ x^2 ∂fairOrientation)*A k b)*z b) atTop G := by
    simpa only [ξ,integral_sgn_pow_two_fairOrientation,Real.sqrt_one,one_mul] using hGt
  have hmom (N : ℕ) (j : Fin n) :
      (∫ ω, (partialStreamEnergy (V' j) (x j) (L j) ξ N ω)^(2*n) ∂(Measure.infinitePi fun _ : ℕ => fairOrientation))≤Q :=
    integral_partial_lineBlockEnergy_uniform e m₀ (U j) (hU j) hν₀ hV hm₀ hM hVM (P j) (hP j) N (2*n) (by omega)
  have hmom' (N : ℕ) (j : Fin n) :
      (∫ ω, (partialStreamEnergy (V' j) (x j) (L j) ξ N ω)^(4*n) ∂(Measure.infinitePi fun _ : ℕ => fairOrientation))≤Q' :=
    integral_partial_lineBlockEnergy_uniform e m₀ (U j) (hU j) hν₀ hV hm₀ hM hVM (P j) (hP j) N (4*n) (by omega)
  have hh := abs_countable_quadratic_response_rate_of_limits_dependent fairOrientation hn H ξ
    continuous_real_sgn abs_real_sgn integral_sgn_fairOrientation integral_sgn_pow_three_fairOrientation
    V' x L hL A p m hm hp hcoeff hC hD hQ hQ' hη hbound hsum hc hmom hmom'
    (fun k b => hA k (e b)) hAs hA₂' S Z G hSt hZt hGt' B hB hsym R₀ A₀ hR₀ hA₀ hηR
  dsimp only at hh
  let f := fun ω : Environment dfix => ∏ j,
    ⟪transformedMinimizer (V' j) (x j) (1+responseBlockOp (H₀ j) (fun l => (U j l).responseCoefficient ν (κ ω))),
        B j (transformedMinimizer (V' j) (x j) (1+responseBlockOp (H₀ j) (fun l => (U j l).responseCoefficient ν (κ ω))))⟫
  let q := fun ω : Environment dfix => eval (fun k => lineField dfix (a k) ω) p
  have he := jointMomentDifference_lineOrientationEquiv e q f (∫ z,eval (G z) p ∂(Measure.infinitePi fun _ : ℕ => gaussianReal 0 1))
  rw [← he]
  exact hh



end OrientedLines

open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial ContinuousLinearMap
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ} {T : ℝ} [Fact (0 < T)]
variable {K : Type*} [Fintype K] [DecidableEq K]
set_option maxHeartbeats 1000000 in
theorem exists_joint_line_block_response_rate_power {n : ℕ} (hn : 1≤n) {J : Fin n → Type*} [∀ j, Fintype (J j)] [∀ j, DecidableEq (J j)]
    (e : ℕ ≃ LineIndex dfix) (m₀ : StreamMultipliers dfix T)
    (U : (j : Fin n) → J j → Box 3) (hU : ∀ j l, 0 < (U j l).volume) {ν : ℝ} (hν : 1≤ν)
    {V M P₀ : ℝ} (hV : 0≤V) (hm₀ : ∀ i j, ‖m₀ i j‖^2≤V) (hM : 1≤M) (hVM : 16*V≤M^2)
    (hP₀ : 0≤P₀) (P : (j : Fin n) → J j → Datum 3) (hP : ∀ j, ∑ l,datumNormSq (P j l)≤P₀^2)
    (a : K → lp (fun _ : LineIndex dfix => ℝ) 2)
    (hA₂ : ∀ k, ‖a k‖^2≤1) {η : ℝ} (hη : 0≤η)
    (hA : ∀ k b, |a k b|≤η) (hcancel : ∀ k x i j, ⟪a k,streamLineCoeffs m₀ x i j⟫=0)
    (p : MvPolynomial K ℝ) (m : ℕ) (hm : 1≤m)
    (hp : p.totalDegree≤m) (hcoeff : ∑ d∈p.support,|p.coeff d|≤1)
    (B : (j : Fin n) → ResponseDirectSum (fun l => (U j l).ResponseSpace) →L[ℝ] ResponseDirectSum (fun l => (U j l).ResponseSpace))
    (hB : ∀ j,‖B j‖≤1) (hsym : ∀ j x y,⟪B j x,y⟫=⟪x,B j y⟫)
    (R₀ A₀ S : ℝ) (hR₀ : 1≤R₀) (hA₀ : 0≤A₀) (hηR : η≤A₀/R₀)
    (hS : 1≤S) (hνS : ν≤S) (hMS : M≤S) (hPS : P₀≤S) (hVS : V≤S) (hAS : A₀≤S) :
    let Z := fun (ω : Environment dfix) k => lineField dfix (a k) ω
    let ρ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
    let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m₀ i j)))
    let Y := fun ω j => transformedMinimizer
      (responseBlockVariations (fun l => (U j l).ResponseSpace) (fun l => (U j l).responseVariations ν))
      (WithLp.toLp 2 (fun l => (U j l).responseBase ν (P j l)))
      (1+responseBlockOp (fun l => (U j l).ResponseSpace) (fun l => (U j l).responseCoefficient ν (κ ω)))
    let F := fun ω => ∏ j,⟪Y ω j,B j (Y ω j)⟫
    ∃ G : (ℕ → ℝ) → K → ℝ, HasGaussianLaw G ρ ∧
      (∀ k, (∫ z,G z k ∂ρ)=0) ∧
      (∀ j k, (∫ z,G z j*G z k ∂ρ)=⟪a j,a k⟫) ∧
      |jointMomentDifference (environmentLaw dfix) (fun ω => eval (Z ω) p) (∫ z,eval (G z) p ∂ρ) F|≤
        (100000000*(n+m+1:ℝ)^2*S^4)^(300*(n+m+1))*R₀^(-(1:ℝ)/(n+1)) := by
  obtain ⟨G,hLaw,hmean,hcov,hcomp⟩ := exists_joint_line_block_response_rate hn e m₀ U hU hν hV hm₀ hM hVM hP₀ P hP a hA₂ hη hA hcancel p m hm hp hcoeff B hB hsym R₀ A₀ hR₀ hA₀ hηR
  refine ⟨G,hLaw,hmean,hcov,?_⟩
  exact hcomp.trans (mul_le_mul_of_nonneg_right
    (line_response_prefactor_bounds hn hm hS hν hνS hM hMS hP₀ hPS hV hVS hA₀ hAS).1
    (Real.rpow_nonneg (by linarith) _))

end OrientedLines

namespace OrientedLines
open Finset Discrete
/-- The normalized data of a finite direct sum have total squared norm at most
the largest diagonal coefficient. -/
theorem sum_datumNormSq_normalized_le {J : Type*} [Fintype J]
    (a : Axis → ℝ) {S : ℝ} (ha : ∀ i, 1≤a i ∧ a i≤S)
    (p q : J → Axis → ℝ) (hc : ∑ j, ((∑ i,p j i^2)+(∑ i,q j i^2))≤1) :
    ∑ j,datumNormSq (fun i => p j i/Real.sqrt (a i),fun i => Real.sqrt (a i)*q j i)≤S := by
  have hS : 1≤S := (ha (0:Axis)).1.trans (ha (0:Axis)).2
  have hp (j : J) (i : Axis) : (p j i/Real.sqrt (a i))^2≤S*p j i^2 := by
    rw [div_pow,Real.sq_sqrt (by linarith [(ha i).1])]
    have h := (div_le_self (sq_nonneg (p j i)) (ha i).1)
    exact h.trans (by nlinarith only [hS,sq_nonneg (p j i)])
  have hq (j : J) (i : Axis) : (Real.sqrt (a i)*q j i)^2≤S*q j i^2 := by
    rw [mul_pow,Real.sq_sqrt (by linarith [(ha i).1])]
    exact mul_le_mul_of_nonneg_right (ha i).2 (sq_nonneg _)
  calc
    _ ≤ ∑ j,S*((∑ i,p j i^2)+(∑ i,q j i^2)) := by
      apply Finset.sum_le_sum
      intro j _
      rw [datumNormSq,mul_add,Finset.mul_sum,Finset.mul_sum]
      exact add_le_add (Finset.sum_le_sum fun i _ => hp j i) (Finset.sum_le_sum fun i _ => hq j i)
    _ = S*(∑ j,((∑ i,p j i^2)+(∑ i,q j i^2))) := by rw [Finset.mul_sum]
    _ ≤ S := by simpa using mul_le_mul_of_nonneg_left hc (show 0≤S by linarith)
end OrientedLines

open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial ContinuousLinearMap
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ} {T : ℝ} [Fact (0 < T)]
variable {K : Type*} [Fintype K] [DecidableEq K]
set_option maxHeartbeats 1000000 in
theorem exists_joint_line_block_normalized_response_rate_power {n : ℕ} (hn : 1≤n) {J : Fin n → Type*} [∀ j, Fintype (J j)] [∀ j, DecidableEq (J j)]
    (e : ℕ ≃ LineIndex dfix) (m₀ : StreamMultipliers dfix T)
    (U : (j : Fin n) → J j → Box 3) (hU : ∀ j l, 0 < (U j l).volume) {ν : ℝ} (hν : 1≤ν)
    {V M : ℝ} (hV : 0≤V) (hm₀ : ∀ i j, ‖m₀ i j‖^2≤V) (hM : 1≤M) (hVM : 16*V≤M^2)
    (a₀ : Axis → ℝ) (p₀ q₀ : (j : Fin n) → J j → Axis → ℝ)
    (hc : ∀ j, ∑ l, ((∑ i,p₀ j l i^2)+(∑ i,q₀ j l i^2))≤1)
    (a : K → lp (fun _ : LineIndex dfix => ℝ) 2)
    (hA₂ : ∀ k, ‖a k‖^2≤1) {η : ℝ} (hη : 0≤η)
    (hA : ∀ k b, |a k b|≤η) (hcancel : ∀ k x i j, ⟪a k,streamLineCoeffs m₀ x i j⟫=0)
    (p : MvPolynomial K ℝ) (m : ℕ) (hm : 1≤m)
    (hp : p.totalDegree≤m) (hcoeff : ∑ d∈p.support,|p.coeff d|≤1)
    (B : (j : Fin n) → ResponseDirectSum (fun l => (U j l).ResponseSpace) →L[ℝ] ResponseDirectSum (fun l => (U j l).ResponseSpace))
    (hB : ∀ j,‖B j‖≤1) (hsym : ∀ j x y,⟪B j x,y⟫=⟪x,B j y⟫)
    (R₀ A₀ S : ℝ) (hR₀ : 1≤R₀) (hA₀ : 0≤A₀) (hηR : η≤A₀/R₀)
    (hS : 1≤S) (hνS : ν≤S) (hMS : M≤S) (hVS : V≤S) (hAS : A₀≤S)
    (ha₀ : ∀ i, 1≤a₀ i ∧ a₀ i≤S) :
    let P : (j : Fin n) → J j → Datum 3 := fun j l => (fun i => p₀ j l i/Real.sqrt (a₀ i),fun i => Real.sqrt (a₀ i)*q₀ j l i)
    let Z := fun (ω : Environment dfix) k => lineField dfix (a k) ω
    let ρ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
    let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m₀ i j)))
    let Y := fun ω j => transformedMinimizer
      (responseBlockVariations (fun l => (U j l).ResponseSpace) (fun l => (U j l).responseVariations ν))
      (WithLp.toLp 2 (fun l => (U j l).responseBase ν (P j l)))
      (1+responseBlockOp (fun l => (U j l).ResponseSpace) (fun l => (U j l).responseCoefficient ν (κ ω)))
    let F := fun ω => ∏ j,⟪Y ω j,B j (Y ω j)⟫
    ∃ G : (ℕ → ℝ) → K → ℝ, HasGaussianLaw G ρ ∧
      (∀ k, (∫ z,G z k ∂ρ)=0) ∧
      (∀ j k, (∫ z,G z j*G z k ∂ρ)=⟪a j,a k⟫) ∧
      |jointMomentDifference (environmentLaw dfix) (fun ω => eval (Z ω) p) (∫ z,eval (G z) p ∂ρ) F|≤
        (100000000*(n+m+1:ℝ)^2*S^4)^(300*(n+m+1))*R₀^(-(1:ℝ)/(n+1)) := by
  dsimp only
  let P : (j : Fin n) → J j → Datum 3 := fun j l =>
    (fun i => p₀ j l i/Real.sqrt (a₀ i),fun i => Real.sqrt (a₀ i)*q₀ j l i)
  have hP : ∀ j, ∑ l,datumNormSq (P j l)≤(Real.sqrt S)^2 := by
    intro j
    rw [Real.sq_sqrt (by linarith)]
    exact sum_datumNormSq_normalized_le a₀ ha₀ (p₀ j) (q₀ j) (hc j)
  have hPS : Real.sqrt S≤S := Real.sqrt_le_iff.mpr ⟨by linarith,by nlinarith only [hS]⟩
  exact exists_joint_line_block_response_rate_power hn e m₀ U hU hν hV hm₀ hM hVM
    (Real.sqrt_nonneg S) P hP a hA₂ hη hA hcancel p m hm hp hcoeff B hB hsym
    R₀ A₀ S hR₀ hA₀ hηR hS hνS hMS hPS hVS hAS

end OrientedLines
