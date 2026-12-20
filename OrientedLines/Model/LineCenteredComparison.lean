module

public import OrientedLines.Model.LineJointComparison
public import OrientedLines.Analysis.BoundedResponseComparison

/-! # Joint comparison for centered line-environment responses -/

@[expose] public section
namespace OrientedLines.Discrete.Box
open Finset
variable {d : ℕ} (U : Box d)
theorem norm_sq_responseBase (hU : 0<U.volume) {ν : ℝ} (hν : 0<ν) (P : Datum d) :
    ‖U.responseBase ν P‖^2 = ν*(∑ i,P.1 i^2)+ν⁻¹*(∑ i,P.2 i^2) := by
  rw [responseBase,responseRestrict_apply,WithLp.prod_norm_sq_eq_of_L2]
  change ‖Real.sqrt ν • U.weightedEdgeRestrict (constField P.1)‖^2 +
    ‖(Real.sqrt ν)⁻¹ • U.weightedEdgeRestrict (constField P.2)‖^2=_
  rw [norm_smul,norm_smul,mul_pow,mul_pow,Real.norm_eq_abs,Real.norm_eq_abs,sq_abs,sq_abs,
    Real.sq_sqrt hν.le,inv_pow,Real.sq_sqrt hν.le,norm_sq_weightedEdgeRestrict,norm_sq_weightedEdgeRestrict,
    edgeInner_constField_self _ (U.volume_pos_iff.mp hU),edgeInner_constField_self _ (U.volume_pos_iff.mp hU)]
theorem norm_sq_responseBase_le (hU : 0<U.volume) {ν : ℝ} (hν : 1≤ν) (P : Datum d) :
    ‖U.responseBase ν P‖^2 ≤ ν*((∑ i,P.1 i^2)+(∑ i,P.2 i^2)) := by
  have hv : 0<ν := by linarith
  rw [norm_sq_responseBase U hU hv,mul_add]
  gcongr
  exact (inv_le_one₀ hv).2 hν |>.trans hν
end OrientedLines.Discrete.Box

open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial ContinuousLinearMap
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ} {T : ℝ} [Fact (0 < T)]
variable {K : Type*} [Fintype K] [DecidableEq K]
set_option maxHeartbeats 2000000
theorem abs_joint_line_block_normalized_centered_response_rate_power {n : ℕ} (hn : 1≤n) {J : Fin n → Type} [∀ j, Fintype (J j)] [∀ j, DecidableEq (J j)]
    (e : ℕ ≃ LineIndex dfix) (m₀ : StreamMultipliers dfix T)
    (U : (j : Fin n) → J j → Box 3) (hU : ∀ j l, 0 < (U j l).volume) {ν : ℝ} (hν : 1≤ν)
    {V : ℝ} (hV : 0≤V) (hm₀ : ∀ i j, ‖m₀ i j‖^2≤V)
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
    (hS : 1≤S) (hνS : ν≤S) (hVS : V≤S) (hAS : A₀≤S)
    (ha₀ : ∀ i, 1≤a₀ i ∧ a₀ i≤S)
    (c : Fin n → ℝ) (G : (ℕ→ℝ)→K→ℝ)
    (hGt : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
      (fun N z k => ∑ b∈range N,a k (e b)*z b) atTop G) :
    let P : (j : Fin n) → J j → Datum 3 := fun j l => (fun i => p₀ j l i/Real.sqrt (a₀ i),fun i => Real.sqrt (a₀ i)*q₀ j l i)
    let Z := fun (ω : Environment dfix) k => lineField dfix (a k) ω
    let ρ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
    let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m₀ i j)))
    let Y := fun ω j => transformedMinimizer
      (responseBlockVariations (fun l => (U j l).ResponseSpace) (fun l => (U j l).responseVariations ν))
      (WithLp.toLp 2 (fun l => (U j l).responseBase ν (P j l)))
      (1+responseBlockOp (fun l => (U j l).ResponseSpace) (fun l => (U j l).responseCoefficient ν (κ ω)))
    let F := fun ω => ∏ j,(⟪Y ω j,B j (Y ω j)⟫-c j)/(1+|c j|)
    |jointMomentDifference (environmentLaw dfix) (fun ω => eval (Z ω) p) (∫ z,eval (G z) p ∂ρ) F|≤
        (100000000*(n+m+1:ℝ)^2*S^4)^(300*(n+m+1))*R₀^(-(1:ℝ)/(n+1)) := by
  classical
  dsimp only
  let P : (j : Fin n) → J j → Datum 3 := fun j l =>
    (fun i => p₀ j l i/Real.sqrt (a₀ i),fun i => Real.sqrt (a₀ i)*q₀ j l i)
  have hP (j : Fin n) : ∑ l,datumNormSq (P j l)≤S :=
    sum_datumNormSq_normalized_le a₀ ha₀ (p₀ j) (q₀ j) (hc j)
  let C := Real.sqrt (2304*V)
  let D := 2304*V
  have hC : 0≤C := Real.sqrt_nonneg _
  have hD : 0≤D := by dsimp [D]; positivity
  let H₀ := fun j l => (U j l).ResponseSpace
  let H := fun j => ResponseDirectSum (H₀ j)
  let V' := fun j => responseBlockVariations (H₀ j) (fun l => (U j l).responseVariations ν)
  let x := fun j => WithLp.toLp 2 (fun l => (U j l).responseBase ν (P j l))
  let L₀ := fun j l b => (U j l).responseCoefficient ν (fun x k l => streamLineCoeffs m₀ x k l (e b))
  let L := fun j b => responseBlockOp (H₀ j) (fun l => L₀ j l b)
  let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m₀ i j)))
  let S₀ := fun ω j l => (U j l).responseCoefficient ν (κ ((lineOrientationEquiv e).symm ω))
  let Sop := fun ω j => responseBlockOp (H₀ j) (fun l => S₀ ω j l)
  let A := fun k b => a k (e b)
  let Z := fun (ω : ℕ → Bool) k => lineField dfix (a k) ((lineOrientationEquiv e).symm ω)
  let ξ := fun b : Bool => (sgn b:ℝ)
  have hL : ∀ j b c z,L j b (L j c z)=0 := fun j b c z =>
    responseBlockOp_mul_zero (H₀ j) _ _ (fun l z => (U j l).responseCoefficient_mul_zero ν _ _ z) z
  have hbound : ∀ j b, ‖L j b‖≤C := fun j b =>
    norm_responseBlockOp_le (H₀ j) _ hC fun l => (line_response_opNorm_and_sum e m₀ (U j l) (hU j l) hν hV hm₀).1 b
  have hsum : ∀ j (s : Finset ℕ) (z : H j), ∑ b∈s,(‖L j b z‖^2+‖ContinuousLinearMap.adjoint (L j b) z‖^2)≤D*‖z‖^2 :=
    fun j s z => sum_sq_responseBlockOp_le (H₀ j) s (L₀ j) (fun l => (line_response_opNorm_and_sum e m₀ (U j l) (hU j l) hν hV hm₀).2 s) z
  have hc₀ : ∀ j k,Tendsto (fun N => ∑ b∈range N,A k b • L j b) atTop (𝓝 0) :=
    fun j k => tendsto_responseBlockOp_sum_zero (H₀ j) (L₀ j) (A k) (fun l => (hasSum_line_response_cancel e (U j l) (hU j l) ν m₀ (a k) (hcancel k)).tendsto_sum_nat)
  have hAs (k : K) : Summable (fun b => (A k b)^2) := (hasSum_sq_lineCoeffs_nat e (a k)).summable
  have hA₂' (k : K) : ∑' b,(A k b)^2≤1 := (hasSum_sq_lineCoeffs_nat e (a k)).tsum_eq.le.trans (hA₂ k)
  have hZt : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => fairOrientation)
      (fun N ω k => ∑ b∈range N,A k b*ξ (ω b)) atTop Z :=
    tendstoInMeasure_pi fun k => tendstoInMeasure_lineField_sign e (a k)
  have hSt : ∀ j,TendstoInMeasure (Measure.infinitePi fun _ : ℕ => fairOrientation)
      (fun N ω => ∑ b∈range N,ξ (ω b) • L j b) atTop (fun ω => Sop ω j) :=
    fun j => tendstoInMeasure_lineBlock_operator_sign e m₀ (U j) (hU j) ν
  let H' := fun j => ConstantResponseSpace (H j)
  let V'' := fun j => constantResponseVariations (V' j)
  let x' := fun j => constantResponseDatum (x j)
  let L' := fun j b => constantResponseOp (L j b)
  let B' := fun j => centeredResponseOp (B j) (c j)
  let S' := fun ω j => constantResponseOp (Sop ω j)
  let μ' := Measure.infinitePi fun _ : ℕ => fairOrientation
  have hL' : ∀ j b c z,L' j b (L' j c z)=0 :=
    fun j b c z => constantResponseOp_mul_zero (L j b) (L j c) (hL j b c) z
  have hb' : ∀ j b,‖L' j b‖≤C :=
    fun j b => (constantResponseOp_norm_le (L j b)).trans (hbound j b)
  have hs' : ∀ j (s : Finset ℕ) (z : H' j),
      ∑ b∈s,(‖L' j b z‖^2+‖ContinuousLinearMap.adjoint (L' j b) z‖^2)≤D*‖z‖^2 :=
    fun j s z => constantResponseOp_summability_bound (L j) s hD (hsum j s) z
  have hc' : ∀ j k,Tendsto (fun N => ∑ b∈range N,A k b • L' j b) atTop (𝓝 0) :=
    fun j k => tendsto_constantResponseOp_sum_zero (L j) (A k) (hc₀ j k)
  have hB' : ∀ j,‖B' j‖≤1 := fun j => norm_centeredResponseOp_le (B j) (c j) (hB j)
  have hsym' : ∀ j (x y : H' j),⟪B' j x,y⟫=⟪x,B' j y⟫ :=
    fun j => centeredResponseOp_symm (B j) (c j) (hsym j)
  have hSt' (j : Fin n) : TendstoInMeasure μ'
      (fun N ω => ∑ b∈range N,ξ (ω b) • L' j b) atTop (fun ω => S' ω j) := by
    let : MeasurableSpace (H j →L[ℝ] H j) := borel _
    let : BorelSpace (H j →L[ℝ] H j) := ⟨rfl⟩
    let : MeasurableSpace (H' j →L[ℝ] H' j) := borel _
    let : BorelSpace (H' j →L[ℝ] H' j) := ⟨rfl⟩
    have hf (N : ℕ) : AEStronglyMeasurable (fun e : ℕ → Bool => ∑ b∈range N,ξ (e b) • L j b) μ' :=
      (Finset.measurable_sum _ fun b _ => (continuous_real_sgn.measurable.comp (measurable_pi_apply b)).smul measurable_const).aestronglyMeasurable
    have hh := tendstoInMeasure_continuous_comp hf (hSt j) (constantResponseOpCLM (H:=H j))
      (constantResponseOpCLM (H:=H j)).continuous
    apply hh.congr
    · intro N
      filter_upwards [] with e
      exact constantResponseOp_sum (range N) (L j) (fun b => ξ (e b))
    · rfl
  have hGt' : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
      (fun N z k => ∑ b∈range N,(Real.sqrt (∫ x,ξ x^2 ∂fairOrientation)*A k b)*z b) atTop G := by
    simpa only [ξ,integral_sgn_pow_two_fairOrientation,Real.sqrt_one,one_mul] using hGt
  have hx (j : Fin n) : ‖x j‖^2≤ν*S := by
    rw [norm_sq_responseDirectSum]
    calc
      _ ≤ ∑ l,ν*datumNormSq (P j l) := by
        apply Finset.sum_le_sum
        intro l _
        exact (U j l).norm_sq_responseBase_le (hU j l) hν (P j l)
      _ = ν*(∑ l,datumNormSq (P j l)) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hP j) (by linarith)
  let P' := Real.sqrt (1+ν*S)
  have hP' : 0≤P' := Real.sqrt_nonneg _
  have hx' (j : Fin n) : ‖x' j‖≤P' := by
    apply (sq_le_sq₀ (norm_nonneg _) hP').mp
    rw [show ‖x' j‖^2=1+‖x j‖^2 from norm_sq_constantResponseDatum (x j)]
    dsimp [P']
    rw [Real.sq_sqrt (by positivity)]
    linarith [hx j]
  let W := (n+m+1:ℝ)
  let U' := 100000000*W^2*S^4
  have hW : 1≤W := by dsimp [W]; linarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) m]
  have hU' : 100000000≤U' := by
    dsimp [U']
    have hh := one_le_pow₀ hW (n:=2)
    have hs := one_le_pow₀ hS (n:=4)
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hs)]
  have hExpHalf : Real.exp (1/2)≤2 := by
    have hh := Real.exp_bound_div_one_sub_of_interval (x:=1/2) (by norm_num) (by norm_num)
    norm_num at hh
    exact hh
  have hExp : 2*Real.exp (1/2)≤U' := by linarith
  have hExp2 : Real.exp 2≤16 := by
    rw [show (2:ℝ)=(4:ℕ)*(1/2) by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_nonneg _) hExpHalf 4).trans_eq (by norm_num)
  have hWU : W^2≤U' := by
    dsimp [U']
    nlinarith [mul_nonneg (sq_nonneg W) (sub_nonneg.mpr (one_le_pow₀ hS (n:=4)))]
  have hnU : (n:ℝ)+1≤U' := by
    apply le_trans _ hWU
    dsimp [W]
    nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  have hmU : (2*m:ℕ)≤U' := by
    apply le_trans _ hWU
    dsimp [W]
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) m]
  have hSU : 100000000*S≤U' := by
    have hS4 : S≤S^4 := by simpa only [pow_one] using pow_le_pow_right₀ hS (by norm_num : (1:ℕ)≤4)
    dsimp [U']
    nlinarith [mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hW (n:=2))) (show 0≤S^4 by positivity)]
  have hCU : C≤U' := by
    have hh : C≤48*S := by
      apply (sq_le_sq₀ hC (by positivity)).mp
      dsimp [C]
      rw [Real.sq_sqrt (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hS) (show 0≤S by positivity)]
    linarith
  have hDU : D≤U' := by dsimp [D]; linarith
  have hAU : A₀≤U' := by linarith
  have hP'₂ : P'^2≤2*S^2 := by
    dsimp [P']
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hνS (show 0≤S by positivity),one_le_pow₀ hS (n:=2)]
  have hQU : (2+4*(Real.exp 2)^2*(2*n:ℕ)*D)*P'^2≤U' := by
    have hnW : (n:ℝ)≤W := by dsimp [W]; linarith [Nat.cast_nonneg (α:=ℝ) m]
    have hD' : D≤2304*S := by dsimp [D]; linarith
    calc
      _ ≤ (2+4*16^2*(2*W)*(2304*S))*(2*S^2) := by
        push_cast
        gcongr
      _ ≤ (2*W*S+4*16^2*(2*W)*(2304*S))*(2*S^2) := by
        gcongr
        nlinarith [mul_nonneg (sub_nonneg.mpr hW) (sub_nonneg.mpr hS)]
      _ = 9437188*W*S^3 := by ring
      _ ≤ U' := by
        have hW' : W≤W^2 := by nlinarith
        have hS' : S^3≤S^4 := pow_le_pow_right₀ hS (by norm_num)
        have h := mul_le_mul hW' hS' (by positivity) (by positivity)
        dsimp [U']
        nlinarith [show 0≤W^2*S^4 by positivity]
  have hh := abs_bounded_quadratic_response_rate_of_limits fairOrientation hn H' ξ
    continuous_real_sgn abs_real_sgn integral_sgn_fairOrientation integral_sgn_pow_three_fairOrientation
    V'' x' L' hL' A p m hm hp hcoeff hC hD hP' hη hx' hb' hs' hc'
    (fun k b => hA k (e b)) hAs hA₂' B' hB' hsym' R₀ A₀ U'
    hR₀ hA₀ hηR hU' hExp hnU hmU hCU hDU hAU hQU S' Z G hSt' hZt hGt'
  dsimp only at hh
  let f := fun ω : Environment dfix => ∏ j,
    (⟪transformedMinimizer (V' j) (x j) (1+responseBlockOp (H₀ j) (fun l => (U j l).responseCoefficient ν (κ ω))),
        B j (transformedMinimizer (V' j) (x j) (1+responseBlockOp (H₀ j) (fun l => (U j l).responseCoefficient ν (κ ω))))⟫-c j)/(1+|c j|)
  let q := fun ω : Environment dfix => eval (fun k => lineField dfix (a k) ω) p
  have he := jointMomentDifference_lineOrientationEquiv e q f (∫ z,eval (G z) p ∂(Measure.infinitePi fun _ : ℕ => gaussianReal 0 1))
  rw [← he]
  have hprod : (fun ω : ℕ→Bool => ∏ j,
      ⟪transformedMinimizer (V'' j) (x' j) (1+S' ω j),
        B' j (transformedMinimizer (V'' j) (x' j) (1+S' ω j))⟫) =
      (fun ω => f ((lineOrientationEquiv e).symm ω)) := by
    funext ω
    apply Finset.prod_congr rfl
    intro j _
    exact centeredResponseOp_quadratic (V' j) (x j) (Sop ω j) (B j) (c j)
  rw [hprod] at hh
  exact hh

end OrientedLines

open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial ContinuousLinearMap
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ} {T : ℝ} [Fact (0 < T)]
variable {K : Type*} [Fintype K] [DecidableEq K]
set_option maxHeartbeats 2000000
theorem hasSum_line_response_cancel_on_plaquettes (e : ℕ ≃ LineIndex dfix) (U : Box 3)
    (hU : 0 < U.volume) (ν : ℝ) (m : StreamMultipliers dfix T)
    (a : lp (fun _ : LineIndex dfix => ℝ) 2)
    (ha : ∀ p : ↥U.plaquettes, ⟪a,streamLineCoeffs m p.val.1 p.val.2.1 p.val.2.2⟫=0) :
    HasSum (fun b => a (e b) • U.responseCoefficient ν (fun x k l => streamLineCoeffs m x k l (e b))) 0 := by
  apply U.hasSum_responseCoefficient_of_covariance hU
  intro p
  have h := lp.hasSum_inner (𝕜 := ℝ) a (streamLineCoeffs m p.val.1 p.val.2.1 p.val.2.2)
  rw [ha p] at h
  have hs : HasSum (fun b : LineIndex dfix => a b * streamLineCoeffs m p.val.1 p.val.2.1 p.val.2.2 b) 0 :=
    h.congr_fun fun b => by simp [mul_comm]
  exact (Equiv.hasSum_iff e).2 hs

theorem abs_joint_line_block_normalized_augmented_response_rate_power {n : ℕ} (hn : 1≤n) {J : Fin n → Type} [∀ j, Fintype (J j)] [∀ j, DecidableEq (J j)]
    (e : ℕ ≃ LineIndex dfix) (m₀ : StreamMultipliers dfix T)
    (U : (j : Fin n) → J j → Box 3) (hU : ∀ j l, 0 < (U j l).volume) {ν : ℝ} (hν : 1≤ν)
    {V : ℝ} (hV : 0≤V) (hm₀ : ∀ i j, ‖m₀ i j‖^2≤V)
    (a₀ : Axis → ℝ) (p₀ q₀ : (j : Fin n) → J j → Axis → ℝ)
    (hc : ∀ j, ∑ l, ((∑ i,p₀ j l i^2)+(∑ i,q₀ j l i^2))≤1)
    (a : K → lp (fun _ : LineIndex dfix => ℝ) 2)
    (hA₂ : ∀ k, ‖a k‖^2≤1) {η : ℝ} (hη : 0≤η)
    (hA : ∀ k b, |a k b|≤η) (hcancel : ∀ j l k (p : ↥(U j l).plaquettes), ⟪a k,streamLineCoeffs m₀ p.val.1 p.val.2.1 p.val.2.2⟫=0)
    (p : MvPolynomial K ℝ) (m : ℕ) (hm : 1≤m)
    (hp : p.totalDegree≤m) (hcoeff : ∑ d∈p.support,|p.coeff d|≤1)
    (B : (j : Fin n) → ConstantResponseSpace (ResponseDirectSum (fun l => (U j l).ResponseSpace)) →L[ℝ] ConstantResponseSpace (ResponseDirectSum (fun l => (U j l).ResponseSpace)))
    (hB : ∀ j,‖B j‖≤1) (hsym : ∀ j x y,⟪B j x,y⟫=⟪x,B j y⟫)
    (R₀ A₀ S : ℝ) (hR₀ : 1≤R₀) (hA₀ : 0≤A₀) (hηR : η≤A₀/R₀)
    (hS : 1≤S) (hνS : ν≤S) (hVS : V≤S) (hAS : A₀≤S)
    (ha₀ : ∀ i, 1≤a₀ i ∧ a₀ i≤S)
    (c : Fin n → ℝ) (G : (ℕ→ℝ)→K→ℝ)
    (hGt : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
      (fun N z k => ∑ b∈range N,a k (e b)*z b) atTop G) :
    let P : (j : Fin n) → J j → Datum 3 := fun j l => (fun i => p₀ j l i/Real.sqrt (a₀ i),fun i => Real.sqrt (a₀ i)*q₀ j l i)
    let Z := fun (ω : Environment dfix) k => lineField dfix (a k) ω
    let ρ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
    let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m₀ i j)))
    let Y := fun ω j => transformedMinimizer
      (responseBlockVariations (fun l => (U j l).ResponseSpace) (fun l => (U j l).responseVariations ν))
      (WithLp.toLp 2 (fun l => (U j l).responseBase ν (P j l)))
      (1+responseBlockOp (fun l => (U j l).ResponseSpace) (fun l => (U j l).responseCoefficient ν (κ ω)))
    let F := fun ω => ∏ j,(⟪constantResponseDatum (Y ω j),B j (constantResponseDatum (Y ω j))⟫-c j)/(1+|c j|)
    |jointMomentDifference (environmentLaw dfix) (fun ω => eval (Z ω) p) (∫ z,eval (G z) p ∂ρ) F|≤
        (100000000*(n+m+1:ℝ)^2*S^4)^(300*(n+m+1))*R₀^(-(1:ℝ)/(n+1)) := by
  classical
  dsimp only
  let P : (j : Fin n) → J j → Datum 3 := fun j l =>
    (fun i => p₀ j l i/Real.sqrt (a₀ i),fun i => Real.sqrt (a₀ i)*q₀ j l i)
  have hP (j : Fin n) : ∑ l,datumNormSq (P j l)≤S :=
    sum_datumNormSq_normalized_le a₀ ha₀ (p₀ j) (q₀ j) (hc j)
  let C := Real.sqrt (2304*V)
  let D := 2304*V
  have hC : 0≤C := Real.sqrt_nonneg _
  have hD : 0≤D := by dsimp [D]; positivity
  let H₀ := fun j l => (U j l).ResponseSpace
  let H := fun j => ResponseDirectSum (H₀ j)
  let V' := fun j => responseBlockVariations (H₀ j) (fun l => (U j l).responseVariations ν)
  let x := fun j => WithLp.toLp 2 (fun l => (U j l).responseBase ν (P j l))
  let L₀ := fun j l b => (U j l).responseCoefficient ν (fun x k l => streamLineCoeffs m₀ x k l (e b))
  let L := fun j b => responseBlockOp (H₀ j) (fun l => L₀ j l b)
  let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m₀ i j)))
  let S₀ := fun ω j l => (U j l).responseCoefficient ν (κ ((lineOrientationEquiv e).symm ω))
  let Sop := fun ω j => responseBlockOp (H₀ j) (fun l => S₀ ω j l)
  let A := fun k b => a k (e b)
  let Z := fun (ω : ℕ → Bool) k => lineField dfix (a k) ((lineOrientationEquiv e).symm ω)
  let ξ := fun b : Bool => (sgn b:ℝ)
  have hL : ∀ j b c z,L j b (L j c z)=0 := fun j b c z =>
    responseBlockOp_mul_zero (H₀ j) _ _ (fun l z => (U j l).responseCoefficient_mul_zero ν _ _ z) z
  have hbound : ∀ j b, ‖L j b‖≤C := fun j b =>
    norm_responseBlockOp_le (H₀ j) _ hC fun l => (line_response_opNorm_and_sum e m₀ (U j l) (hU j l) hν hV hm₀).1 b
  have hsum : ∀ j (s : Finset ℕ) (z : H j), ∑ b∈s,(‖L j b z‖^2+‖ContinuousLinearMap.adjoint (L j b) z‖^2)≤D*‖z‖^2 :=
    fun j s z => sum_sq_responseBlockOp_le (H₀ j) s (L₀ j) (fun l => (line_response_opNorm_and_sum e m₀ (U j l) (hU j l) hν hV hm₀).2 s) z
  have hc₀ : ∀ j k,Tendsto (fun N => ∑ b∈range N,A k b • L j b) atTop (𝓝 0) :=
    fun j k => tendsto_responseBlockOp_sum_zero (H₀ j) (L₀ j) (A k) (fun l => (hasSum_line_response_cancel_on_plaquettes e (U j l) (hU j l) ν m₀ (a k) (hcancel j l k)).tendsto_sum_nat)
  have hAs (k : K) : Summable (fun b => (A k b)^2) := (hasSum_sq_lineCoeffs_nat e (a k)).summable
  have hA₂' (k : K) : ∑' b,(A k b)^2≤1 := (hasSum_sq_lineCoeffs_nat e (a k)).tsum_eq.le.trans (hA₂ k)
  have hZt : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => fairOrientation)
      (fun N ω k => ∑ b∈range N,A k b*ξ (ω b)) atTop Z :=
    tendstoInMeasure_pi fun k => tendstoInMeasure_lineField_sign e (a k)
  have hSt : ∀ j,TendstoInMeasure (Measure.infinitePi fun _ : ℕ => fairOrientation)
      (fun N ω => ∑ b∈range N,ξ (ω b) • L j b) atTop (fun ω => Sop ω j) :=
    fun j => tendstoInMeasure_lineBlock_operator_sign e m₀ (U j) (hU j) ν
  let H' := fun j => ConstantResponseSpace (H j)
  let V'' := fun j => constantResponseVariations (V' j)
  let x' := fun j => constantResponseDatum (x j)
  let L' := fun j b => constantResponseOp (L j b)
  let B' := fun j => centeredAugmentedResponseOp (B j) (c j)
  let S' := fun ω j => constantResponseOp (Sop ω j)
  let μ' := Measure.infinitePi fun _ : ℕ => fairOrientation
  have hL' : ∀ j b c z,L' j b (L' j c z)=0 :=
    fun j b c z => constantResponseOp_mul_zero (L j b) (L j c) (hL j b c) z
  have hb' : ∀ j b,‖L' j b‖≤C :=
    fun j b => (constantResponseOp_norm_le (L j b)).trans (hbound j b)
  have hs' : ∀ j (s : Finset ℕ) (z : H' j),
      ∑ b∈s,(‖L' j b z‖^2+‖ContinuousLinearMap.adjoint (L' j b) z‖^2)≤D*‖z‖^2 :=
    fun j s z => constantResponseOp_summability_bound (L j) s hD (hsum j s) z
  have hc' : ∀ j k,Tendsto (fun N => ∑ b∈range N,A k b • L' j b) atTop (𝓝 0) :=
    fun j k => tendsto_constantResponseOp_sum_zero (L j) (A k) (hc₀ j k)
  have hB' : ∀ j,‖B' j‖≤1 := fun j => norm_centeredAugmentedResponseOp_le (B j) (c j) (hB j)
  have hsym' : ∀ j (x y : H' j),⟪B' j x,y⟫=⟪x,B' j y⟫ :=
    fun j => centeredAugmentedResponseOp_symm (B j) (c j) (hsym j)
  have hSt' (j : Fin n) : TendstoInMeasure μ'
      (fun N ω => ∑ b∈range N,ξ (ω b) • L' j b) atTop (fun ω => S' ω j) := by
    let : MeasurableSpace (H j →L[ℝ] H j) := borel _
    let : BorelSpace (H j →L[ℝ] H j) := ⟨rfl⟩
    let : MeasurableSpace (H' j →L[ℝ] H' j) := borel _
    let : BorelSpace (H' j →L[ℝ] H' j) := ⟨rfl⟩
    have hf (N : ℕ) : AEStronglyMeasurable (fun e : ℕ → Bool => ∑ b∈range N,ξ (e b) • L j b) μ' :=
      (Finset.measurable_sum _ fun b _ => (continuous_real_sgn.measurable.comp (measurable_pi_apply b)).smul measurable_const).aestronglyMeasurable
    have hh := tendstoInMeasure_continuous_comp hf (hSt j) (constantResponseOpCLM (H:=H j))
      (constantResponseOpCLM (H:=H j)).continuous
    apply hh.congr
    · intro N
      filter_upwards [] with e
      exact constantResponseOp_sum (range N) (L j) (fun b => ξ (e b))
    · rfl
  have hGt' : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
      (fun N z k => ∑ b∈range N,(Real.sqrt (∫ x,ξ x^2 ∂fairOrientation)*A k b)*z b) atTop G := by
    simpa only [ξ,integral_sgn_pow_two_fairOrientation,Real.sqrt_one,one_mul] using hGt
  have hx (j : Fin n) : ‖x j‖^2≤ν*S := by
    rw [norm_sq_responseDirectSum]
    calc
      _ ≤ ∑ l,ν*datumNormSq (P j l) := by
        apply Finset.sum_le_sum
        intro l _
        exact (U j l).norm_sq_responseBase_le (hU j l) hν (P j l)
      _ = ν*(∑ l,datumNormSq (P j l)) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (hP j) (by linarith)
  let P' := Real.sqrt (1+ν*S)
  have hP' : 0≤P' := Real.sqrt_nonneg _
  have hx' (j : Fin n) : ‖x' j‖≤P' := by
    apply (sq_le_sq₀ (norm_nonneg _) hP').mp
    rw [show ‖x' j‖^2=1+‖x j‖^2 from norm_sq_constantResponseDatum (x j)]
    dsimp [P']
    rw [Real.sq_sqrt (by positivity)]
    linarith [hx j]
  let W := (n+m+1:ℝ)
  let U' := 100000000*W^2*S^4
  have hW : 1≤W := by dsimp [W]; linarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) m]
  have hU' : 100000000≤U' := by
    dsimp [U']
    have hh := one_le_pow₀ hW (n:=2)
    have hs := one_le_pow₀ hS (n:=4)
    nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hs)]
  have hExpHalf : Real.exp (1/2)≤2 := by
    have hh := Real.exp_bound_div_one_sub_of_interval (x:=1/2) (by norm_num) (by norm_num)
    norm_num at hh
    exact hh
  have hExp : 2*Real.exp (1/2)≤U' := by linarith
  have hExp2 : Real.exp 2≤16 := by
    rw [show (2:ℝ)=(4:ℕ)*(1/2) by norm_num,Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (Real.exp_nonneg _) hExpHalf 4).trans_eq (by norm_num)
  have hWU : W^2≤U' := by
    dsimp [U']
    nlinarith [mul_nonneg (sq_nonneg W) (sub_nonneg.mpr (one_le_pow₀ hS (n:=4)))]
  have hnU : (n:ℝ)+1≤U' := by
    apply le_trans _ hWU
    dsimp [W]
    nlinarith [Nat.cast_nonneg (α:=ℝ) m]
  have hmU : (2*m:ℕ)≤U' := by
    apply le_trans _ hWU
    dsimp [W]
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) n,Nat.cast_nonneg (α:=ℝ) m]
  have hSU : 100000000*S≤U' := by
    have hS4 : S≤S^4 := by simpa only [pow_one] using pow_le_pow_right₀ hS (by norm_num : (1:ℕ)≤4)
    dsimp [U']
    nlinarith [mul_nonneg (sub_nonneg.mpr (one_le_pow₀ hW (n:=2))) (show 0≤S^4 by positivity)]
  have hCU : C≤U' := by
    have hh : C≤48*S := by
      apply (sq_le_sq₀ hC (by positivity)).mp
      dsimp [C]
      rw [Real.sq_sqrt (by positivity)]
      nlinarith [mul_nonneg (sub_nonneg.mpr hS) (show 0≤S by positivity)]
    linarith
  have hDU : D≤U' := by dsimp [D]; linarith
  have hAU : A₀≤U' := by linarith
  have hP'₂ : P'^2≤2*S^2 := by
    dsimp [P']
    rw [Real.sq_sqrt (by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_right hνS (show 0≤S by positivity),one_le_pow₀ hS (n:=2)]
  have hQU : (2+4*(Real.exp 2)^2*(2*n:ℕ)*D)*P'^2≤U' := by
    have hnW : (n:ℝ)≤W := by dsimp [W]; linarith [Nat.cast_nonneg (α:=ℝ) m]
    have hD' : D≤2304*S := by dsimp [D]; linarith
    calc
      _ ≤ (2+4*16^2*(2*W)*(2304*S))*(2*S^2) := by
        push_cast
        gcongr
      _ ≤ (2*W*S+4*16^2*(2*W)*(2304*S))*(2*S^2) := by
        gcongr
        nlinarith [mul_nonneg (sub_nonneg.mpr hW) (sub_nonneg.mpr hS)]
      _ = 9437188*W*S^3 := by ring
      _ ≤ U' := by
        have hW' : W≤W^2 := by nlinarith
        have hS' : S^3≤S^4 := pow_le_pow_right₀ hS (by norm_num)
        have h := mul_le_mul hW' hS' (by positivity) (by positivity)
        dsimp [U']
        nlinarith [show 0≤W^2*S^4 by positivity]
  have hh := abs_bounded_quadratic_response_rate_of_limits fairOrientation hn H' ξ
    continuous_real_sgn abs_real_sgn integral_sgn_fairOrientation integral_sgn_pow_three_fairOrientation
    V'' x' L' hL' A p m hm hp hcoeff hC hD hP' hη hx' hb' hs' hc'
    (fun k b => hA k (e b)) hAs hA₂' B' hB' hsym' R₀ A₀ U'
    hR₀ hA₀ hηR hU' hExp hnU hmU hCU hDU hAU hQU S' Z G hSt' hZt hGt'
  dsimp only at hh
  let f := fun ω : Environment dfix => ∏ j,
    (⟪constantResponseDatum (transformedMinimizer (V' j) (x j) (1+responseBlockOp (H₀ j) (fun l => (U j l).responseCoefficient ν (κ ω)))),
        B j (constantResponseDatum (transformedMinimizer (V' j) (x j) (1+responseBlockOp (H₀ j) (fun l => (U j l).responseCoefficient ν (κ ω)))))⟫-c j)/(1+|c j|)
  let q := fun ω : Environment dfix => eval (fun k => lineField dfix (a k) ω) p
  have he := jointMomentDifference_lineOrientationEquiv e q f (∫ z,eval (G z) p ∂(Measure.infinitePi fun _ : ℕ => gaussianReal 0 1))
  rw [← he]
  have hprod : (fun ω : ℕ→Bool => ∏ j,
      ⟪transformedMinimizer (V'' j) (x' j) (1+S' ω j),
        B' j (transformedMinimizer (V'' j) (x' j) (1+S' ω j))⟫) =
      (fun ω => f ((lineOrientationEquiv e).symm ω)) := by
    funext ω
    apply Finset.prod_congr rfl
    intro j _
    change ⟪transformedMinimizer (constantResponseVariations (V' j)) (constantResponseDatum (x j)) (1+constantResponseOp (Sop ω j)),
      centeredAugmentedResponseOp (B j) (c j) (transformedMinimizer (constantResponseVariations (V' j)) (constantResponseDatum (x j)) (1+constantResponseOp (Sop ω j)))⟫ = _
    rw [transformedMinimizer_constantResponse_eq]
    exact centeredAugmentedResponseOp_quadratic (B j) (c j) _
  rw [hprod] at hh
  exact hh

end OrientedLines
