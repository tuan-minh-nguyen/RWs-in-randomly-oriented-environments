module

public import OrientedLines.Model.BandProjection

/-! # Centered Fourier pairings with the minimizing response -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial
open scoped RealInnerProductSpace ENNReal NNReal Topology
namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {I E : Type} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

set_option maxHeartbeats 2000000 in
/-- A centered line form has small expected pairing with any deterministic
quadratic function of the augmented fine response. -/
theorem abs_integral_lineField_response_pair_le (e : ℕ≃LineIndex dfix)
    (m₀ : StreamMultipliers dfix (2*Real.pi)) (U : Box 3) (hU : 0<U.volume)
    {ν V : ℝ} (hν : 1≤ν) (hV : 0≤V) (hm₀ : ∀ i j,‖m₀ i j‖^2≤V)
    (s : Axis→ℝ) (a : lp (fun _ : LineIndex dfix=>ℝ) 2)
    (hA₂ : ‖a‖^2≤1) {η : ℝ} (hη : 0≤η) (hA : ∀ b,|a b|≤η)
    (hcancel : ∀ (q : ↥U.plaquettes),⟪a,streamLineCoeffs m₀ q.val.1 q.val.2.1 q.val.2.2⟫=0)
    (R A S : ℝ) (hR : 1≤R) (hA₀ : 0≤A) (hηR : η≤A/R)
    (hS : 100000000≤S) (hνS : ν≤S) (hVS : V≤S) (hAS : A≤S)
    (hs : ∀ i,1≤s i ∧ s i≤S)
    (p₀ q₀ : I→Axis→ℝ) (hc : ∑ l,((∑ i,p₀ l i^2)+(∑ i,q₀ l i^2))≤1)
    (L M : ConstantResponseSpace (ResponseDirectSum (fun _ : I=>U.ResponseSpace)) →L[ℝ] E)
    (hL : ‖L‖≤1) (hM : ‖M‖≤1) :
    let μ := environmentLaw dfix
    let P : I→Datum 3 := fun l=>(fun i=>p₀ l i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q₀ l i)
    let Y := fun (ω : Environment dfix)=>WithLp.toLp 2 (fun l=>transformedMinimizer
      (U.responseVariations ν) (U.responseBase ν (P l)) (1+U.responseCoefficient ν (multiplierPlaquette m₀ ω)))
    let X := fun ω=>⟪L (constantResponseDatum (Y ω)),M (constantResponseDatum (Y ω))⟫
    |(∫ ω,X ω*lineField dfix a ω ∂μ)|≤S^9900*R^(-(1:ℝ)/2) := by
  dsimp only
  obtain ⟨G,hLaw,hmean,hcov,hpoly,hrep⟩ := exists_single_cell_map_pair_replacement (I:=I) (E:=E) (K:=Unit)
    e m₀ U hU hν hV hm₀ s (fun _=>a) (fun _=>hA₂) hη (fun _=>hA) (fun _=>hcancel)
    R A S hR hA₀ hηR hS hνS hVS hAS hs
  have hh := hrep p₀ q₀ hc (MvPolynomial.X () : MvPolynomial Unit ℝ) 1 0 (by norm_num)
    (by simp) (by rw [MvPolynomial.X,coeffAbsSum_monomial]; norm_num) (by norm_num; linarith) L M hL hM
  simpa only [eval_X,hmean,mul_zero,sub_zero,show 0+3300*(1+2)=9900 by norm_num] using hh

set_option maxHeartbeats 500000 in
/-- Summable signed response pairings, with a common uniform estimate for
each line form. -/
theorem abs_integral_series_lineField_response_pair_le (e : ℕ≃LineIndex dfix)
    (m₀ : StreamMultipliers dfix (2*Real.pi)) (U : Box 3) (hU : 0<U.volume)
    {ν V : ℝ} (hν : 1≤ν) (hV : 0≤V) (hm₀ : ∀ i j,‖m₀ i j‖^2≤V)
    (s : Axis→ℝ) (a : ℕ→lp (fun _ : LineIndex dfix=>ℝ) 2)
    (hA₂ : ∀ j,‖a j‖^2≤1) {η : ℝ} (hη : 0≤η) (hA : ∀ j b,|a j b|≤η)
    (hcancel : ∀ j (q : ↥U.plaquettes),⟪a j,streamLineCoeffs m₀ q.val.1 q.val.2.1 q.val.2.2⟫=0)
    (R A S : ℝ) (hR : 1≤R) (hA₀ : 0≤A) (hηR : η≤A/R)
    (hS : 100000000≤S) (hνS : ν≤S) (hVS : V≤S) (hAS : A≤S)
    (hs : ∀ i,1≤s i ∧ s i≤S)
    (p₀ q₀ : I→Axis→ℝ) (hc : ∑ l,((∑ i,p₀ l i^2)+(∑ i,q₀ l i^2))≤1)
    (L M : ℕ→ConstantResponseSpace (ResponseDirectSum (fun _ : I=>U.ResponseSpace)) →L[ℝ] E)
    (hL : ∀ j,‖L j‖≤1) (hM : ∀ j,‖M j‖≤1)
    (t : ℕ→ℝ) (ht : Summable (fun j=>|t j|)) :
    let μ := environmentLaw dfix
    let P : I→Datum 3 := fun l=>(fun i=>p₀ l i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q₀ l i)
    let Y := fun (ω : Environment dfix)=>WithLp.toLp 2 (fun l=>transformedMinimizer
      (U.responseVariations ν) (U.responseBase ν (P l)) (1+U.responseCoefficient ν (multiplierPlaquette m₀ ω)))
    let X := fun j ω=>⟪L j (constantResponseDatum (Y ω)),M j (constantResponseDatum (Y ω))⟫
    let F := fun j ω=>t j*(X j ω*lineField dfix (a j) ω)
    (∀ j,Integrable (F j) μ) ∧
    Summable (fun j=>∫ ω,‖F j ω‖ ∂μ) ∧
    |(∫ ω,∑' j,F j ω ∂μ)|≤(∑' j,|t j|)*S^9900*R^(-(1:ℝ)/2) := by
  dsimp only
  let μ := environmentLaw dfix
  let P : I→Datum 3 := fun l=>(fun i=>p₀ l i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q₀ l i)
  let Y := fun (ω : Environment dfix)=>WithLp.toLp 2 (fun l=>transformedMinimizer
    (U.responseVariations ν) (U.responseBase ν (P l)) (1+U.responseCoefficient ν (multiplierPlaquette m₀ ω)))
  let Y' := fun ω=>constantResponseDatum (Y ω)
  let X := fun j ω=>⟪L j (Y' ω),M j (Y' ω)⟫
  let F := fun j ω=>t j*(X j ω*lineField dfix (a j) ω)
  change (∀ j,Integrable (F j) μ) ∧ Summable (fun j=>∫ ω,‖F j ω‖ ∂μ) ∧
    |(∫ ω,∑' j,F j ω ∂μ)|≤(∑' j,|t j|)*S^9900*R^(-(1:ℝ)/2)
  have hν₀ : 0<ν := by linarith
  have hY : AEStronglyMeasurable Y' μ :=
    continuous_constantResponseDatum.comp_aestronglyMeasurable
      (aestronglyMeasurable_responseDirectSum U hU ν P (fun x i j=>(measurable_multiplierPlaquette m₀ x i j).aestronglyMeasurable))
  have hN (ω : Environment dfix) : ‖Y' ω‖^2=1+∑ l,U.coarseForm (fun _ _=>ν) (multiplierPlaquette m₀ ω) (P l).1 (P l).2 := by
    rw [norm_sq_constantResponseDatum,show Y ω=WithLp.toLp 2 (fun l=>transformedMinimizer
      (U.responseVariations ν) (U.responseBase ν (P l)) (1+U.responseCoefficient ν (multiplierPlaquette m₀ ω))) by rfl,
      norm_sq_responseDirectSum]
    simp_rw [←U.coarseForm_eq_response_norm_sq hU hν₀]
  have hY₂ : MemLp (fun ω=>‖Y' ω‖^2) 2 μ := by
    simp_rw [hN]
    have hE (l : I) : MemLp (fun ω=>U.coarseForm (fun _ _=>ν) (multiplierPlaquette m₀ ω) (P l).1 (P l).2) 2 μ :=
      U.memLp_coarseForm_two (fun _ _=>hν₀.le) (measurable_multiplierPlaquette m₀) (memLp_multiplierPlaquette_four m₀) (P l)
    have hsum : MemLp (fun ω=>∑ l,U.coarseForm (fun _ _=>ν) (multiplierPlaquette m₀ ω) (P l).1 (P l).2) 2 μ :=
      memLp_finsetSum _ (fun l _=>hE l)
    exact (memLp_const (1:ℝ)).add hsum
  have hY₄ : Integrable (fun ω=>‖Y' ω‖^4) μ := by
    have h := hY₂.integrable_norm_pow (by norm_num : 2≠0)
    simpa only [Real.norm_eq_abs,sq_abs,←pow_mul,show 2*2=4 by norm_num] using h
  let C := (∫ ω,‖Y' ω‖^4 ∂μ)+1
  have hC : 0≤C := by dsimp [C]; exact add_nonneg (integral_nonneg fun _=>by positivity) zero_le_one
  have hA_sq (j : ℕ) : Integrable (fun ω=>(lineField dfix (a j) ω)^2) μ := by
    simpa only [Real.norm_eq_abs,sq_abs] using (Lp.memLp (lineField dfix (a j))).integrable_norm_pow (by norm_num : 2≠0)
  have hA_int (j : ℕ) : (∫ ω,(lineField dfix (a j) ω)^2 ∂μ)≤1 := by
    have h := l2_norm_sq_eq_integral (lineField dfix (a j))
    rw [(lineField dfix).norm_map] at h
    simpa only [Real.norm_eq_abs,sq_abs] using h.symm.trans_le (hA₂ j)
  have hm (j : ℕ) : AEStronglyMeasurable (F j) μ :=
    (((L j).continuous.comp_aestronglyMeasurable hY).inner ((M j).continuous.comp_aestronglyMeasurable hY)).mul
      (Lp.memLp (lineField dfix (a j))).1 |>.const_mul _
  have hbound (j : ℕ) (ω : Environment dfix) :
      ‖F j ω‖≤|t j| * (‖Y' ω‖^4+(lineField dfix (a j) ω)^2) := by
    have hL' : ‖L j (Y' ω)‖≤‖Y' ω‖ := ((L j).le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right (hL j) (norm_nonneg _))
    have hM' : ‖M j (Y' ω)‖≤‖Y' ω‖ := ((M j).le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right (hM j) (norm_nonneg _))
    have hX : |X j ω|≤‖Y' ω‖^2 := (abs_real_inner_le_norm _ _).trans
      (by rw [pow_two]; exact mul_le_mul hL' hM' (norm_nonneg _) (norm_nonneg _))
    change |t j*(X j ω*lineField dfix (a j) ω)|≤_
    rw [abs_mul,abs_mul]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    refine (mul_le_mul_of_nonneg_right hX (abs_nonneg _)).trans ?_
    nlinarith only [sq_nonneg (‖Y' ω‖^2 - |lineField dfix (a j) ω|),sq_abs (lineField dfix (a j) ω),
      mul_nonneg (sq_nonneg ‖Y' ω‖) (abs_nonneg (lineField dfix (a j) ω))]
  have hI (j : ℕ) : Integrable (F j) μ := ((hY₄.add (hA_sq j)).const_mul |t j|).mono' (hm j) (Eventually.of_forall (hbound j))
  have hInt (j : ℕ) : (∫ ω,‖F j ω‖ ∂μ)≤|t j| * C := by
    have h := integral_mono (hI j).norm ((hY₄.add (hA_sq j)).const_mul |t j|) (hbound j)
    rw [integral_const_mul] at h
    simp only [Pi.add_apply] at h
    rw [integral_add hY₄ (hA_sq j)] at h
    exact h.trans (mul_le_mul_of_nonneg_left (add_le_add (le_refl _) (hA_int j)) (abs_nonneg _))
  have hsum : Summable (fun j=>∫ ω,‖F j ω‖ ∂μ) := by
    apply (ht.mul_right C).of_nonneg_of_le
    · exact fun _=>integral_nonneg fun _=>norm_nonneg _
    · exact hInt
  refine ⟨hI,hsum,?_⟩
  rw [←integral_tsum_of_summable_integral_norm hI hsum]
  have hb (j : ℕ) : |∫ ω,F j ω ∂μ|≤|t j| * (S^9900*R^(-(1:ℝ)/2)) := by
    have hh := abs_integral_lineField_response_pair_le e m₀ U hU hν hV hm₀ s (a j)
      (hA₂ j) hη (hA j) (hcancel j) R A S hR hA₀ hηR hS hνS hVS hAS hs p₀ q₀ hc (L j) (M j) (hL j) (hM j)
    change |∫ ω,X j ω*lineField dfix (a j) ω ∂μ|≤_ at hh
    dsimp [F]
    rw [integral_const_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left hh (abs_nonneg _)
  have ht' := ht.mul_right (S^9900*R^(-(1:ℝ)/2))
  have hs' : Summable (fun j=>|∫ ω,F j ω ∂μ|) := ht'.of_nonneg_of_le (fun _=>abs_nonneg _) hb
  have hh := hs'.tsum_le_tsum hb ht'
  rw [tsum_mul_right] at hh
  rw [mul_assoc]
  exact (show |∑' j,∫ ω,F j ω ∂μ|≤∑' j,|∫ ω,F j ω ∂μ| by
    simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm (show Summable (fun j=>‖∫ ω,F j ω ∂μ‖) from hs')).trans hh
end OrientedLines

namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]

set_option maxHeartbeats 1000000 in
/-- The centered Fourier multiplier paired with two bounded deterministic
linear functions of the augmented response, at any collection of vertices
of the cell. This includes both vertex and plaquette pairings. -/
theorem abs_integral_lowFreq_response_pair_le (e : ℕ≃LineIndex dfix)
    (m₀ : StreamMultipliers dfix (2*Real.pi)) (U : Box 3) (hU : 0<U.volume)
    {ν V : ℝ} (hν : 1≤ν) (hV : 0≤V) (hm₀ : ∀ i j,‖m₀ i j‖^2≤V)
    (s : Axis→ℝ) (R S : ℝ) (hR : 1≤R) (hsize : ∀ j,(U.size j:ℝ)≤R)
    (hS : 100000000≤S) (hνS : ν≤S) (hVS : V≤S) (hs : ∀ i,1≤s i ∧ s i≤S)
    (p₀ q₀ : I→Axis→ℝ) (hc : ∑ l,((∑ i,p₀ l i^2)+(∑ i,q₀ l i^2))≤1)
    (i : OrientedAxis dfix) (e' : Fin 2≃{j : Axis // j≠i.1})
    (m : Lp ℂ 2 (torusMeasure {j : Axis // j≠i.1} (2*Real.pi))) (hm : ‖m‖≤1)
    (hms : ∀ᵐ θ ∂torusMeasure {j : Axis // j≠i.1} (2*Real.pi), (R⁻¹)^2≤∑ j,‖θ j‖^2 → m θ=0)
    (hreal : ∀ j k,(torusCoeff (m₀ i j) k).im=0)
    (hhigh : ∀ j,∀ᵐ θ ∂torusMeasure {j : Axis // j≠i.1} (2*Real.pi), ∑ j,‖θ j‖^2<(R⁻¹)^2 → m₀ i j θ=0)
    (x : J→↥U.vertices)
    (L M : ConstantResponseSpace (ResponseDirectSum (fun _ : I=>U.ResponseSpace)) →L[ℝ] EuclideanSpace ℝ J)
    (hL : ‖L‖≤1) (hM : ‖M‖≤1) :
    let μ := environmentLaw dfix
    let P : I→Datum 3 := fun l=>(fun i=>p₀ l i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q₀ l i)
    let Y := fun (ω : Environment dfix)=>WithLp.toLp 2 (fun l=>transformedMinimizer
      (U.responseVariations ν) (U.responseBase ν (P l)) (1+U.responseCoefficient ν (multiplierPlaquette m₀ ω)))
    let f := fun q=>realPartLp (translateLpC (x q).val (multiplierField i m))
    let X := fun ω=>∑ q,(f q ω)*(L (constantResponseDatum (Y ω))) q*(M (constantResponseDatum (Y ω))) q
    Integrable X μ ∧ |(∫ ω,X ω ∂μ)|≤Real.exp 3*S^9900*R^(-(1:ℝ)/2) := by
  dsimp only
  let μ := environmentLaw dfix
  let P : I→Datum 3 := fun l=>(fun i=>p₀ l i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q₀ l i)
  let Y := fun (ω : Environment dfix)=>WithLp.toLp 2 (fun l=>transformedMinimizer
    (U.responseVariations ν) (U.responseBase ν (P l)) (1+U.responseCoefficient ν (multiplierPlaquette m₀ ω)))
  let Y' := fun ω=>constantResponseDatum (Y ω)
  let f := fun q=>realPartLp (translateLpC (x q).val (multiplierField i m))
  let X := fun ω=>∑ q,(f q ω)*(L (Y' ω)) q*(M (Y' ω)) q
  change Integrable X μ ∧ |∫ ω,X ω ∂μ|≤_
  obtain ⟨a,t,w,hA₂,hA,hcancel,ht,ht',hw,hf⟩ :=
    exists_normalized_line_profile_expansion_on_box m₀ U R hR hsize i e' m hm hms hreal hhigh
  let L' := fun j=>(responseMultiplier (fun q=>w j (x q))).comp L
  have hL' (j : ℕ) : ‖L' j‖≤1 := (ContinuousLinearMap.opNorm_comp_le _ _).trans (by
    simpa using mul_le_mul (norm_responseMultiplier_le _ zero_le_one (fun q=>hw j (x q))) hL (norm_nonneg L) zero_le_one)
  let F := fun j ω=>t j*(⟪L' j (Y' ω),M (Y' ω)⟫*lineField dfix (a j) ω)
  have h := abs_integral_series_lineField_response_pair_le e m₀ U hU hν hV hm₀ s a hA₂
    (show 0≤1/R by positivity) hA hcancel R 1 S hR zero_le_one (le_refl _) hS hνS hVS (by linarith)
    hs p₀ q₀ hc L' (fun _=>M) hL' (fun _=>hM) t ht
  have hb := h.2.2
  change |∫ ω,∑' j,F j ω ∂μ|≤_ at hb
  rw [ht'] at hb
  have ha (q : J) : ∀ᵐ ω ∂μ,HasSum (fun j=>t j*w j (x q)*lineField dfix (a j) ω) (f q ω) := by
    let g := fun j=>(t j*w j (x q)) • lineField dfix (a j)
    have hgn (j : ℕ) : ‖g j‖≤|t j| := by
      rw [show g j=(t j*w j (x q)) • lineField dfix (a j) from rfl,norm_smul,
        Real.norm_eq_abs,abs_mul,(lineField dfix).norm_map]
      have h₁ : ‖a j‖≤1 := by nlinarith [hA₂ j,norm_nonneg (a j)]
      calc
        _ ≤ |t j| * 1*1 := by gcongr; exact hw j (x q)
        _ = _ := by ring
    have hg : Summable (fun j=>‖g j‖) := ht.of_nonneg_of_le (fun _=>norm_nonneg _) hgn
    have hsum := Lp.hasSum_coeFn_tsum (f:=g) (tsum_enorm_ne_top_iff_summable_norm.mpr hg)
    have he : (∑' j,g j)=f q := (hf (x q)).tsum_eq
    rw [he] at hsum
    have hcoe := ae_all_iff.2 (fun j=>Lp.coeFn_smul (t j*w j (x q)) (lineField dfix (a j)))
    filter_upwards [hsum,hcoe] with ω hω hω'
    exact hω.congr_fun fun j=>(hω' j).symm
  have hX : X=ᵐ[μ] fun ω=>∑' j,F j ω := by
    filter_upwards [ae_all_iff.2 ha] with ω hω
    have hh := hasSum_sum (s:=(Finset.univ : Finset J)) (fun q _=>
      (((hω q).mul_right ((L (Y' ω)) q)).mul_right ((M (Y' ω)) q)))
    have hsum : HasSum (fun j=>F j ω) (X ω) := by
      apply hh.congr_fun
      intro j
      dsimp [F,L']
      rw [PiLp.inner_apply]
      simp only [responseMultiplier_apply,RCLike.inner_apply,conj_trivial]
      simp only [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro q _
      ring
    exact hsum.tsum_eq.symm
  have hI : Integrable (fun ω=>∑' j,F j ω) μ := by
    refine ⟨(AEMeasurable.tsum (fun j=>(h.1 j).aemeasurable)).aestronglyMeasurable,?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    calc
      _ ≤ ∫⁻ ω,∑' j,‖F j ω‖ₑ ∂μ := lintegral_mono fun _=>enorm_tsum_le_tsum_enorm
      _ = ∑' j,∫⁻ ω,‖F j ω‖ₑ ∂μ := lintegral_tsum fun j=>(h.1 j).aemeasurable.enorm
      _ < ∞ := by
        have he (j : ℕ) : ∫⁻ ω,‖F j ω‖ₑ ∂μ=‖∫ ω,‖F j ω‖ ∂μ‖ₑ := by
          simp only [←ofReal_norm]
          rw [←ofReal_integral_eq_lintegral_ofReal (h.1 j).norm (Eventually.of_forall fun ω=>norm_nonneg (F j ω)),
            Real.norm_of_nonneg (integral_nonneg (fun ω=>norm_nonneg (F j ω)))]
        simp_rw [he]
        exact lt_top_iff_ne_top.mpr (ENNReal.tsum_coe_ne_top_iff_summable.2 (NNReal.summable_coe.1 h.2.1.abs))
  refine ⟨hI.congr hX.symm,?_⟩
  rw [integral_congr_ae hX]
  exact hb
end OrientedLines

namespace OrientedLines.Discrete.Box
open Analysis
variable {d : ℕ} (U : Box d)

/-- The centered difference of the potential, represented by the two adjacent
edges. Its value is zero outside the interior vertices. -/
noncomputable def centeredDifference (i : Fin d) : U.EdgeSpace →L[ℝ] U.VertexSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z=>U.weightedVertexRestrict (fun x=>if x∈U.interior then
        U.weightedEdgeExtend z x i+U.weightedEdgeExtend z (x-unit i) i else 0)
      map_add' := by
        intro z w
        rw [←map_add]
        congr 1
        funext x
        by_cases hx : x∈U.interior <;> simp [hx,map_add,Pi.add_apply] <;> ring
      map_smul' := by
        intro c z
        rw [←map_smul]
        congr 1
        funext x
        by_cases hx : x∈U.interior <;> simp [hx,map_smul,Pi.smul_apply,smul_eq_mul,mul_add] }

theorem centeredDifference_apply (i : Fin d) (z : U.EdgeSpace) :
    U.centeredDifference i z=U.weightedVertexRestrict (fun x=>if x∈U.interior then
      U.weightedEdgeExtend z x i+U.weightedEdgeExtend z (x-unit i) i else 0) := rfl

theorem norm_centeredDifference_le (hU : 0<U.volume) (i : Fin d) : ‖U.centeredDifference i‖≤2 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  let F := U.weightedEdgeExtend z
  have hs : ‖z‖^2=U.edgeInner F F := by rw [←U.norm_sq_weightedEdgeRestrict,U.weightedEdgeRestrict_weightedEdgeExtend hU]
  let E := ∑ e∈U.edges,U.edgeWeight e.1 e.2*F e.1 e.2*F e.1 e.2
  have he : (∑ x∈U.edgeSet i,U.edgeWeight x i*F x i*F x i)≤E := by
    dsimp [E]
    rw [U.sum_edges (fun x j=>U.edgeWeight x j*F x j*F x j)]
    exact Finset.single_le_sum (f:=fun j=>∑ x∈U.edgeSet j,U.edgeWeight x j*F x j*F x j)
      (fun j _=>Finset.sum_nonneg fun x _=>by rw [mul_assoc,←pow_two]; exact mul_nonneg (U.edgeWeight_pos x j).le (sq_nonneg _))
      (Finset.mem_univ i)
  have hfwd : (∑ x∈U.interior,(F x i)^2)≤E := by
    calc
      _ = ∑ x∈U.interior,U.edgeWeight x i*F x i*F x i := by
        exact Finset.sum_congr rfl fun x hx=>by rw [U.edgeWeight_interior hx]; ring
      _ ≤ ∑ x∈U.edgeSet i,U.edgeWeight x i*F x i*F x i :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun x hx=>U.mem_edgeSet_iff.2 ⟨U.interior_subset_vertices hx,U.add_unit_mem_vertices hx i⟩)
          (fun x _ _=>by rw [mul_assoc,←pow_two]; exact mul_nonneg (U.edgeWeight_pos x i).le (sq_nonneg _))
      _ ≤ E := he
  have hbwd : (∑ x∈U.interior,(F (x-unit i) i)^2)≤E := by
    calc
      _ = ∑ x∈U.interior,U.edgeWeight (x-unit i) i*F (x-unit i) i*F (x-unit i) i := by
        exact Finset.sum_congr rfl fun x hx=>by rw [U.edgeWeight_sub_unit hx]; ring
      _ = ∑ x∈U.interior.image (·-unit i),U.edgeWeight x i*F x i*F x i := by
        rw [Finset.sum_image]; exact fun x _ y _ h=>sub_left_injective h
      _ ≤ ∑ x∈U.edgeSet i,U.edgeWeight x i*F x i*F x i :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun x hx=>by obtain ⟨y,hy,rfl⟩ := Finset.mem_image.1 hx
                        exact U.mem_edgeSet_iff.2 ⟨U.sub_unit_mem_vertices hy i,by simpa using U.interior_subset_vertices hy⟩)
          (fun x _ _=>by rw [mul_assoc,←pow_two]; exact mul_nonneg (U.edgeWeight_pos x i).le (sq_nonneg _))
      _ ≤ E := he
  have hterm : (∑ x∈U.interior,(F x i+F (x-unit i) i)^2)≤4*E := by
    have h : (∑ x∈U.interior,(F x i+F (x-unit i) i)^2)≤
        2*(∑ x∈U.interior,(F x i)^2)+2*(∑ x∈U.interior,(F (x-unit i) i)^2) := by
      rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
      exact Finset.sum_le_sum fun x _=>by nlinarith [sq_nonneg (F x i-F (x-unit i) i)]
    linarith
  have hnorm : ‖U.centeredDifference i z‖^2=(∑ x∈U.interior,(F x i+F (x-unit i) i)^2)/(U.volume:ℝ) := by
    rw [U.centeredDifference_apply,U.norm_sq_weightedVertexRestrict,Box.inner]
    congr 1
    have h : U.vertices.filter (fun x=>x∈U.interior)=U.interior := Finset.filter_mem_eq_inter.trans (Finset.inter_eq_right.mpr U.interior_subset_vertices)
    rw [←h,Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x hxv
    by_cases hx : x∈U.interior
    · simp [hx,hxv,U.vertexWeight_interior hx,F]; ring
    · simp [hx]
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [hnorm,mul_pow,hs]
  change _≤2^2*(E/(U.volume:ℝ))
  rw [show (2:ℝ)^2=4 by norm_num,←mul_div_assoc]
  exact div_le_div_of_nonneg_right hterm (Nat.cast_nonneg _)
end OrientedLines.Discrete.Box
