module

public import OrientedLines.Model.LowDriftProfiles
public import OrientedLines.Model.StationaryLocalBounds
public import OrientedLines.Model.LineJointComparison

/-! # Joint moments of the low-frequency drift and paired defect -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}


open scoped Topology
open MvPolynomial ProbabilityTheory

/-- The degree-two comparison, retaining its linear coefficient-error rate. -/
theorem abs_joint_line_coarse_square (e : ℕ ≃ LineIndex dfix)
    (m₀ : StreamMultipliers dfix (2*Real.pi))
    (U : Box 3) (hU : 0<U.volume) {ν : ℝ} (hν : 1≤ν)
    {V M P₀ : ℝ} (hV : 0≤V) (hm₀ : ∀ i j, ‖m₀ i j‖^2≤V)
    (hM : 1≤M) (hVM : 16*V≤M^2)
    (hP₀ : 0≤P₀) (P : Datum 3) (hP : ∀ i, |P.1 i|≤P₀ ∧ |P.2 i|≤P₀)
    (a : lp (fun _ : LineIndex dfix => ℝ) 2) (ha : ‖a‖^2≤1) {η : ℝ} (hη : 0≤η)
    (hb : ∀ b, |a b|≤η) (hc : ∀ x i j, ⟪a,streamLineCoeffs m₀ x i j⟫=0)
    {S : ℝ} (hS : 1≤S) (hνS : ν≤S) (hMS : M≤S) (hPS : P₀≤S) (hVS : V≤S) :
    let f := fun ω => U.coarseForm (fun _ _=>ν) (multiplierPlaquette m₀ ω) P.1 P.2
    let K := 100000000*(4:ℝ)^2*S^4
    |jointMomentDifference (environmentLaw dfix) (fun ω=>lineField dfix a ω ^ 2) (‖a‖^2) f|
      ≤η*K^1200 := by
  classical
  dsimp only
  let p : MvPolynomial Unit ℝ := (X ())^2
  have hp : p.totalDegree≤2 := by simp [p,totalDegree_X_pow]
  have hcoeff : ∑ d∈p.support,|p.coeff d|≤1 := by
    rw [show p=(X () : MvPolynomial Unit ℝ)^2 from rfl,support_X_pow,Finset.sum_singleton,coeff_X_pow]
    simp
  obtain ⟨G,_,_,hG,hcomp⟩ := exists_joint_line_bilinear_comparison
    (n:=1) (by decide) e m₀ (fun _=>U) (fun _=>hU) hν hV hm₀ hM hVM hP₀
    (fun _=>P) (fun _=>hP) (fun _=>P) (fun _=>hP)
    (fun _ : Unit=>a) (fun _=>ha) hη (fun _=>hb) (fun _=>hc) p 2 (by decide) hp hcoeff
  dsimp only at hcomp
  have hmean : (∫ z, eval (G z) p ∂(Measure.infinitePi fun _ : ℕ=>gaussianReal 0 1))=‖a‖^2 := by
    simp only [p,eval_pow,eval_X]
    simpa only [pow_two,real_inner_self_eq_norm_sq] using hG () ()
  rw [hmean] at hcomp
  simp only [p,eval_pow,eval_X,Fintype.prod_unique] at hcomp
  rw [show (fun ω=>U.coarseBil hU (fun _ _=>zero_lt_one.trans_le hν)
      (stationaryPlaquette (streamCoeff (fun i j=>multiplierField i (m₀ i j))) ω) P P)=
    (fun ω=>U.coarseForm (fun _ _=>ν) (multiplierPlaquette m₀ ω) P.1 P.2) from
    funext fun ω=>(U.coarseForm_eq_coarseBil hU (fun _ _=>zero_lt_one.trans_le hν)
      (multiplierPlaquette m₀ ω) P).symm] at hcomp
  refine hcomp.trans ?_
  have hK := (line_response_prefactor_bounds (n:=1) (m:=2) (A₀:=1)
    (by decide) (by decide) hS hν hνS hM hMS hP₀ hPS hV hVS zero_le_one hS).2
  have hK' := mul_le_mul_of_nonneg_left hK hη
  convert hK' using 1 <;> norm_num <;> ring

/-- Each normalized low-frequency form has the required joint moment with the
actual paired defect, not merely with its separate upper bounds. -/
theorem abs_joint_line_defect_square (e : ℕ ≃ LineIndex dfix)
    (m₀ : StreamMultipliers dfix (2*Real.pi))
    (U : Box 3) (hsize : ∀ i,0<U.size i) (hU : 0<U.volume)
    {V M P₀ : ℝ} (hV : 0≤V) (hm₀ : ∀ i j,‖m₀ i j‖^2≤V)
    (hM : 1≤M) (hVM : 16*V≤M^2)
    (hP₀ : 0≤P₀) (s : Axis→ℝ) (hs : ∀ i,0<s i)
    (hP : ∀ i, (Real.sqrt (s i))⁻¹≤P₀ ∧ Real.sqrt (s i)≤P₀)
    (hcan : U.CanonicalMean hU zero_lt_one m₀ s)
    (a : lp (fun _ : LineIndex dfix=>ℝ) 2) (ha : ‖a‖^2≤1) {η : ℝ} (hη : 0≤η)
    (hb : ∀ b, |a b|≤η) (hc : ∀ x i j,⟪a,streamLineCoeffs m₀ x i j⟫=0)
    {S : ℝ} (hS : 1≤S) (hMS : M≤S) (hPS : P₀≤S) (hVS : V≤S) :
    let Δ := fun ω=>U.edgeInner (fun _ _=>1) (U.localDefectDensity hU (multiplierPlaquette m₀ ω) s)
    let δ := U.meanGradientDefect hU zero_lt_one m₀ s
    let K := 100000000*(4:ℝ)^2*S^4
    MemLp Δ 2 (environmentLaw dfix) ∧
      |(∫ ω, Δ ω * lineField dfix a ω ^ 2 ∂environmentLaw dfix)-δ*‖a‖^2|≤6*η*K^1200 := by
  classical
  dsimp only
  let μ := environmentLaw dfix
  let Δ := fun ω=>U.edgeInner (fun _ _=>1) (U.localDefectDensity hU (multiplierPlaquette m₀ ω) s)
  let δ := U.meanGradientDefect hU zero_lt_one m₀ s
  let K := 100000000*(4:ℝ)^2*S^4
  let P : Axis⊕Axis→Datum 3 := Sum.elim
    (fun i=>(Pi.single i (Real.sqrt (s i))⁻¹,0))
    (fun i=>(0,Pi.single i (Real.sqrt (s i))))
  let F := fun (i : Axis⊕Axis) ω=>U.coarseForm (fun _ _=>1) (multiplierPlaquette m₀ ω) (P i).1 (P i).2
  let q := fun ω=>lineField dfix a ω ^ 2
  have hq := memLp_lineField_sq a
  have hqI : Integrable q μ := hq.integrable (by norm_num)
  have hqmean : (∫ ω,q ω ∂μ)=‖a‖^2 := integral_lineField_sq_eq a
  have hF (i : Axis⊕Axis) : MemLp (F i) 2 μ :=
    U.memLp_coarseForm_two (fun _ _=>zero_le_one) (measurable_multiplierPlaquette m₀)
      (memLp_multiplierPlaquette_four m₀) (P i)
  have hF' (i : Axis⊕Axis) : ∀ j,|(P i).1 j|≤P₀ ∧ |(P i).2 j|≤P₀ := by
    intro j
    rcases i with i|i <;> by_cases h : j=i
    all_goals simp [P,Pi.single_apply,h,abs_of_nonneg (Real.sqrt_nonneg (s i)),
      abs_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg (s i))),hP₀,(hP i).1,(hP i).2]
  have hΔ : Δ=fun ω=>(∑ i,F i ω)-6 := by
    funext ω
    rw [show Δ ω=∑ i : Axis,
      (F (Sum.inl i) ω+F (Sum.inr i) ω-2) from
        U.localDefectDensity_avg hsize hU (multiplierPlaquette m₀ ω) s hs]
    rw [Fintype.sum_sum_type,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    norm_num [Axis]
  have hΔmem : MemLp Δ 2 μ := by
    rw [hΔ]
    exact (memLp_finsetSum _ fun i _=>hF i).sub (memLp_const _)
  refine ⟨hΔmem,?_⟩
  have hδ : (∫ ω,Δ ω ∂μ)=δ := integral_localDefectDensity U hsize hU m₀ s hs hcan
  change |(∫ ω,Δ ω*q ω ∂μ)-δ*‖a‖^2|≤6*η*K^1200
  rw [← hδ]
  change |jointMomentDifference μ q (‖a‖^2) Δ|≤_
  rw [hΔ]
  have hsum : jointMomentDifference μ q (‖a‖^2) (fun ω=>(∑ i,F i ω)-6)=
      jointMomentDifference μ q (‖a‖^2) (fun ω=>∑ i,F i ω) := by
    unfold jointMomentDifference
    simp_rw [sub_mul]
    have hi : Integrable (fun ω=>(∑ i,F i ω)*q ω) μ :=
      (memLp_finsetSum _ fun i _=>hF i).integrable_mul hq
    rw [integral_sub hi (hqI.const_mul _),
      integral_sub ((memLp_finsetSum _ fun i _=>hF i).integrable (by norm_num)) (integrable_const _),
      integral_const_mul,hqmean,integral_const,probReal_univ,one_smul]
    ring
  rw [hsum,jointMomentDifference_finset_sum _ _ _ _
    (fun i _=>(hF i).integrable (by norm_num)) (fun i _=>(hF i).integrable_mul hq)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ i : Axis⊕Axis, η*K^1200 := Finset.sum_le_sum fun i _=>
      abs_joint_line_coarse_square e m₀ U hU (ν:=1) le_rfl hV hm₀ hM hVM hP₀ (P i)
        (hF' i) a ha hη hb hc hS hS hMS hPS hVS
    _ = _ := by norm_num [Axis]; ring

end OrientedLines

