module

public import OrientedLines.Model.ResidualPairing

/-! # Constant-datum pairing with the centered stream correction -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped RealInnerProductSpace ENNReal NNReal Topology
namespace OrientedLines.Discrete.Box
open Analysis
variable {d : ℕ} (U : Box d)

/-- Center a weighted edge field by subtracting its mean in each direction. -/
noncomputable def centeredEdge : U.EdgeSpace →L[ℝ] U.EdgeSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z=>U.weightedEdgeRestrict (U.weightedEdgeExtend z-constField (U.edgeMean (U.weightedEdgeExtend z)))
      map_add' := by
        intro z w
        rw [←map_add,map_add]
        congr 1
        funext x i
        simp only [Pi.sub_apply,Pi.add_apply,constField,U.edgeMean_add]
        ring
      map_smul' := by
        intro c z
        rw [←map_smul,map_smul]
        congr 1
        funext x i
        simp only [Pi.sub_apply,Pi.smul_apply,constField,smul_eq_mul,RingHom.id_apply]
        rw [show (c • U.weightedEdgeExtend z)=(fun x i=>c*U.weightedEdgeExtend z x i) from rfl,U.edgeMean_const_mul]
        ring }

theorem centeredEdge_apply (z : U.EdgeSpace) :
    U.centeredEdge z=U.weightedEdgeRestrict (U.weightedEdgeExtend z-constField (U.edgeMean (U.weightedEdgeExtend z))) := rfl

theorem norm_centeredEdge_le (hU : 0<U.volume) (hsize : ∀ j,0<U.size j) : ‖U.centeredEdge‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [one_mul]
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [U.centeredEdge_apply,U.norm_sq_weightedEdgeRestrict]
  conv_rhs => rw [←U.weightedEdgeRestrict_weightedEdgeExtend hU z,U.norm_sq_weightedEdgeRestrict]
  have h := U.weightedEdgeSq_center_le hsize (fun _=>1) (fun _=>zero_le_one) (U.weightedEdgeExtend z) 0
  simpa only [weightedEdgeSq,show (constField (0 : Fin d→ℝ))=0 from rfl,sub_zero,
    show ∀ F : Site d→Fin d→ℝ,mulHom (fun _ _=>1) F=F from fun F=>by funext x i; rw [mulHom_apply,one_mul]] using h

theorem centeredEdge_weightedEdgeRestrict (hU : 0<U.volume) (F : Site d→Fin d→ℝ) :
    U.centeredEdge (U.weightedEdgeRestrict F)=U.weightedEdgeRestrict (F-constField (U.edgeMean F)) := by
  rw [U.centeredEdge_apply]
  have h (i : Fin d) : U.edgeMean (U.weightedEdgeExtend (U.weightedEdgeRestrict F)) i=U.edgeMean F i := by
    apply U.edgeMean_congr
    intro x hx
    exact U.weightedEdgeExtend_weightedEdgeRestrict hU F x hx
  ext e
  rw [U.weightedEdgeRestrict_apply,U.weightedEdgeRestrict_apply]
  change U.edgeScale e*(U.weightedEdgeExtend (U.weightedEdgeRestrict F) e.val.1 e.val.2-U.edgeMean (U.weightedEdgeExtend (U.weightedEdgeRestrict F)) e.val.2)=_
  rw [h,U.weightedEdgeExtend_weightedEdgeRestrict hU F e.val e.property]
  rfl

theorem inner_centeredEdge_eq (hU : 0<U.volume) (z w : U.EdgeSpace) :
    ⟪U.centeredEdge z,w⟫=⟪z,U.centeredEdge w⟫ := by
  let F := U.weightedEdgeExtend z
  let G := U.weightedEdgeExtend w
  have hz : U.weightedEdgeRestrict F=z := U.weightedEdgeRestrict_weightedEdgeExtend hU z
  have hw : U.weightedEdgeRestrict G=w := U.weightedEdgeRestrict_weightedEdgeExtend hU w
  rw [←hz,←hw,U.centeredEdge_weightedEdgeRestrict hU,U.centeredEdge_weightedEdgeRestrict hU,
    U.inner_weightedEdgeRestrict,U.inner_weightedEdgeRestrict,U.edgeInner_sub_left,U.edgeInner_sub_right,
    U.edgeInner_comm (constField _),U.edgeInner_constField,U.edgeInner_constField]
  congr 1
  exact Finset.sum_congr rfl fun i _=>mul_comm _ _

theorem norm_faceAOp_le_three (U : Box 3) (hU : 0<U.volume) : ‖U.faceAOp‖≤3 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have h := U.norm_sq_faceAOp_le hU z
  norm_num at h
  rw [mul_pow]
  nlinarith [sq_nonneg ‖z‖]

theorem norm_faceBOp_le_three (U : Box 3) (hU : 0<U.volume) : ‖U.faceBOp‖≤3 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
  intro z
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  have h := U.norm_sq_faceBOp_le hU z
  norm_num at h
  rw [mul_pow]
  nlinarith [sq_nonneg ‖z‖]

theorem norm_weightedEdgeRestrict_const_le_one (hsize : ∀ j,0<U.size j) (F : Fin d→ℝ)
    (hF : ∑ j,F j^2≤1) : ‖U.weightedEdgeRestrict (constField F)‖≤1 := by
  apply (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [U.norm_sq_weightedEdgeRestrict,U.edgeInner_constField_self hsize]
  simpa [pow_two] using hF
end OrientedLines.Discrete.Box

namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

set_option maxHeartbeats 1000000 in
/-- A centered band multiplier paired with a plaquette average of the
centered fine residual and a deterministic plaquette average. -/
theorem abs_integral_lowFreq_face_pair_le (e : ℕ≃LineIndex dfix)
    (m₀ : StreamMultipliers dfix (2*Real.pi)) (U : Box 3) (hU : 0<U.volume)
    (hsize₀ : ∀ j,0<U.size j)
    {ν V : ℝ} (hν : 1≤ν) (hV : 0≤V) (hm₀ : ∀ i j,‖m₀ i j‖^2≤V)
    (s : Axis→ℝ) (R S : ℝ) (hR : 1≤R) (hsize : ∀ j,(U.size j:ℝ)≤R)
    (hS : 100000000≤S) (hνS : ν≤S) (hVS : V≤S) (hs : ∀ i,1≤s i ∧ s i≤S)
    (p q : Axis→ℝ) (hc : (∑ i,p i^2)+(∑ i,q i^2)≤1)
    (i : OrientedAxis dfix) (e' : Fin 2≃{j : Axis // j≠i.1})
    (m : Lp ℂ 2 (torusMeasure {j : Axis // j≠i.1} (2*Real.pi))) (hm : ‖m‖≤1)
    (hms : ∀ᵐ θ ∂torusMeasure {j : Axis // j≠i.1} (2*Real.pi), (R⁻¹)^2≤∑ j,‖θ j‖^2 → m θ=0)
    (hreal : ∀ j k,(torusCoeff (m₀ i j) k).im=0)
    (hhigh : ∀ j,∀ᵐ θ ∂torusMeasure {j : Axis // j≠i.1} (2*Real.pi), ∑ j,‖θ j‖^2<(R⁻¹)^2 → m₀ i j θ=0)
    (A B : U.EdgeSpace →L[ℝ] U.PlaquetteSpace) (hA : ‖A‖≤3) (hB : ‖B‖≤3)
    (z : U.EdgeSpace) (hz : ‖z‖≤1) (w : ↥U.plaquettes→ℝ) (hw : ∀ f,|w f|≤1) :
    let μ := environmentLaw dfix
    let P : Datum 3 := (fun i=>p i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q i)
    let Y := fun ω=>transformedMinimizer (U.responseVariations ν) (U.responseBase ν P)
      (1+U.responseCoefficient ν (multiplierPlaquette m₀ ω))
    let X := fun ω=>∑ f : ↥U.plaquettes,
      realPartLp (translateLpC f.val.1 (multiplierField i m)) ω*
        (A (U.centeredEdge (U.responseSnd (Y ω)))) f*(w f*(B z) f)
    Integrable X μ ∧ |∫ ω,X ω ∂μ|≤9*Real.exp 3*S^9900*R^(-(1:ℝ)/2) := by
  dsimp only
  let μ := environmentLaw dfix
  let P : Datum 3 := (fun i=>p i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q i)
  let Y := fun ω=>transformedMinimizer (U.responseVariations ν) (U.responseBase ν P)
    (1+U.responseCoefficient ν (multiplierPlaquette m₀ ω))
  let Y' := fun (ω : Environment dfix)=>constantResponseDatum (WithLp.toLp 2 (fun _ : Unit=>Y ω))
  let J := ↥U.plaquettes
  let H := ResponseDirectSum (fun _ : Unit=>U.ResponseSpace)
  let L₀ : ConstantResponseSpace H →L[ℝ] U.PlaquetteSpace :=
    (1/3:ℝ) • (A.comp (U.centeredEdge.comp (U.responseSnd.comp
      ((PiLp.proj 2 (fun _ : Unit=>U.ResponseSpace) ()).comp
        (PiLp.proj 2 (ConstantResponseFamily H) true)))))
  let M₀ : ConstantResponseSpace H →L[ℝ] U.PlaquetteSpace :=
    (1/3:ℝ) • (PiLp.proj 2 (ConstantResponseFamily H) false).smulRight
      (responseMultiplier w (B z))
  have hL₀ : ‖L₀‖≤1 := by
    apply L₀.opNorm_le_bound zero_le_one
    intro y
    change ‖(1/3:ℝ) • A (U.centeredEdge (U.responseSnd (y true ())))‖≤_
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(1/3:ℝ)),one_mul]
    have ha := (A.le_opNorm _).trans (mul_le_mul_of_nonneg_right hA (norm_nonneg (U.centeredEdge (U.responseSnd (y true ())))))
    have hb := (U.centeredEdge.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right (U.norm_centeredEdge_le hU hsize₀) (norm_nonneg (U.responseSnd (y true ()))))
    have hc' := (U.responseSnd.le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right U.norm_responseSnd_le (norm_nonneg (y true ())))
    have hd := norm_proj_responseDirectSum_le (fun _ : Unit=>U.ResponseSpace) () (y true)
    have he := norm_proj_responseDirectSum_le (ConstantResponseFamily H) true y
    linarith
  have hM₀ : ‖M₀‖≤1 := by
    apply M₀.opNorm_le_bound zero_le_one
    intro y
    change ‖(1/3:ℝ) • (y false • responseMultiplier w (B z))‖≤_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(1/3:ℝ)),one_mul]
    have ha := ((responseMultiplier w).le_opNorm _).trans (by simpa using mul_le_mul_of_nonneg_right (norm_responseMultiplier_le _ zero_le_one hw) (norm_nonneg (B z)))
    have hb := (B.le_opNorm z).trans (mul_le_mul hB hz (norm_nonneg _) (by norm_num))
    have hh := norm_proj_responseDirectSum_le (ConstantResponseFamily H) false y
    change |y false|≤‖y‖ at hh
    rw [Real.norm_eq_abs]
    calc
      _ ≤ (1/3:ℝ)*(‖y‖*3) := by gcongr; linarith
      _ = _ := by ring
  let x : J→↥U.vertices := fun f=>⟨f.val.1,(U.mem_plaquettes.1 f.property).1⟩
  have h := abs_integral_lowFreq_response_pair_le (I:=Unit) (J:=J) e m₀ U hU hν hV hm₀ s R S hR hsize
    hS hνS hVS hs (fun _=>p) (fun _=>q) (by simpa using hc) i e' m hm hms hreal hhigh x L₀ M₀ hL₀ hM₀
  let X := fun ω=>∑ f : J,realPartLp (translateLpC f.val.1 (multiplierField i m)) ω*
    (A (U.centeredEdge (U.responseSnd (Y ω)))) f*(w f*(B z) f)
  let X' := fun ω=>∑ f : J,realPartLp (translateLpC f.val.1 (multiplierField i m)) ω*
    (L₀ (Y' ω)) f*(M₀ (Y' ω)) f
  change Integrable X' μ ∧ |∫ ω,X' ω ∂μ|≤_ at h
  have he (ω : Environment dfix) : X ω=9*X' ω := by
    dsimp [X,X']
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    change _=9*(realPartLp (translateLpC f.val.1 (multiplierField i m)) ω*
      ((1/3:ℝ)*(A (U.centeredEdge (U.responseSnd (Y ω)))) f)*
      ((1/3:ℝ)*(1*(w f*(B z) f))))
    ring
  change Integrable X μ ∧ |∫ ω,X ω ∂μ|≤_
  refine ⟨(h.1.const_mul 9).congr (Eventually.of_forall fun ω=>(he ω).symm),?_⟩
  simp_rw [he,integral_const_mul,abs_mul,abs_of_nonneg (by norm_num : 0≤(9:ℝ))]
  exact (mul_le_mul_of_nonneg_left h.2 (by norm_num)).trans_eq (by ac_rfl)
end OrientedLines

namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem ae_cutLp_band_support {ι : Type} [Fintype ι] [DecidableEq ι]
    {σ : ι→ℝ} (hσ : ∀ j,0<σ j) {R L : ℝ} (hR : 0<R) (hL : 0<L) (hRL : R≤L) (j : ι) :
    ∀ᵐ θ ∂torusMeasure ι (2*Real.pi), (R⁻¹)^2≤∑ k,‖θ k‖^2 →
      (cutLp (ballComplCutoff (T:=2*Real.pi) hσ (inv_pos.mpr hL)) j-
       cutLp (ballComplCutoff (T:=2*Real.pi) hσ (inv_pos.mpr hR)) j) θ=0 := by
  let KR := ballComplCutoff (T:=2*Real.pi) hσ (inv_pos.mpr hR)
  let KL := ballComplCutoff (T:=2*Real.pi) hσ (inv_pos.mpr hL)
  have hle : (L⁻¹)^2≤(R⁻¹)^2 := pow_le_pow_left₀ (by positivity) (inv_le_inv₀ hL hR |>.2 hRL) 2
  filter_upwards [Lp.coeFn_sub (cutLp KL j) (cutLp KR j),
    (memLp_cutMul σ KR.measurableSet' KR.bound_pos KR.le_denom j 2).coeFn_toLp,
    (memLp_cutMul σ KL.measurableSet' KL.bound_pos KL.le_denom j 2).coeFn_toLp] with θ h₁ h₂ h₃ hθ
  change cutLp KR j θ=cutMul σ KR.set j θ at h₂
  change cutLp KL j θ=cutMul σ KL.set j θ at h₃
  rw [show (cutLp KL j-cutLp KR j) θ=_ from h₁,Pi.sub_apply,h₂,h₃,cutMul,cutMul,
    Set.indicator_of_mem,Set.indicator_of_mem,sub_self]
  · simpa [KR] using hθ
  · simpa [KL] using hle.trans hθ

theorem ae_realPartLp_scaled_multiplier (i : OrientedAxis dfix) (x : Site 3)
    (m : Lp ℂ 2 (torusMeasure {j : Axis // j≠i.1} (2*Real.pi))) (a : ℝ) :
    (fun ω=>realPartLp (translateLpC x (multiplierField i ((a:ℂ) • m))) ω)=ᵐ[environmentLaw dfix]
      fun ω=>a*realPartLp (translateLpC x (multiplierField i m)) ω := by
  rw [multiplierField_smul,map_smul,realPartLp_real_smul]
  filter_upwards [Lp.coeFn_smul a (realPartLp (translateLpC x (multiplierField i m)))] with ω hω
  exact hω

set_option maxHeartbeats 1000000 in
/-- Signed plaquette pairings for an actual sharp band of the stream. -/
theorem abs_integral_band_face_pair_le (e : ℕ≃LineIndex dfix)
    (U : Box 3) (hU : 0<U.volume) (hsize₀ : ∀ j,0<U.size j)
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ) (hσ : ∀ i j,0<σ i j)
    {ν V : ℝ} (hν : 1≤ν) (hV : 0≤V) (s : Axis→ℝ)
    (R L S : ℝ) (hR : 1≤R) (hRL : R≤L) (hsize : ∀ j,(U.size j:ℝ)≤R)
    (hS : 100000000≤S) (hνS : ν≤S) (hVS : V≤S) (hs : ∀ i,1≤s i ∧ s i≤S)
    (p q : Axis→ℝ) (hc : (∑ i,p i^2)+(∑ i,q i^2)≤1)
    (i : OrientedAxis dfix) (j : {j : Axis // j≠i.1})
    (A B : U.EdgeSpace →L[ℝ] U.PlaquetteSpace) (hA : ‖A‖≤3) (hB : ‖B‖≤3)
    (z : U.EdgeSpace) (hz : ‖z‖≤1) (w : ↥U.plaquettes→ℝ) (hw : ∀ f,|w f|≤1) :
    let μ := environmentLaw dfix
    let KR := fun i=>ballComplCutoff (T:=2*Real.pi) (hσ i) (inv_pos.mpr (show 0<R by linarith))
    let KL := fun i=>ballComplCutoff (T:=2*Real.pi) (hσ i) (inv_pos.mpr (show 0<L by linarith))
    let m₀ : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (KR i) j
    let m₁ : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (KL i) j
    let P : Datum 3 := (fun i=>p i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q i)
    let Y := fun ω=>transformedMinimizer (U.responseVariations ν) (U.responseBase ν P)
      (1+U.responseCoefficient ν (multiplierPlaquette m₀ ω))
    let X := fun ω=>∑ f : ↥U.plaquettes,
      realPartLp (translateLpC f.val.1 (multiplierField i (m₁ i j-m₀ i j))) ω*
        (A (U.centeredEdge (U.responseSnd (Y ω)))) f*(w f*(B z) f)
    (∀ i j,‖m₀ i j‖^2≤V) → (∀ i j,‖m₁ i j‖^2≤V) →
    Integrable X μ ∧ |∫ ω,X ω ∂μ|≤ (2*Real.sqrt V+1)*9*Real.exp 3*S^9900*R^(-(1:ℝ)/2) := by
  dsimp only
  intro hm₀ hm₁
  let μ := environmentLaw dfix
  have hR₀ : 0<R := by linarith
  have hL₀ : 0<L := by linarith
  let KR := fun i=>ballComplCutoff (T:=2*Real.pi) (hσ i) (inv_pos.mpr hR₀)
  let KL := fun i=>ballComplCutoff (T:=2*Real.pi) (hσ i) (inv_pos.mpr hL₀)
  let m₀ : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (KR i) j
  let m₁ : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (KL i) j
  let m := m₁ i j-m₀ i j
  let K := 2*Real.sqrt V+1
  have hK : 0<K := by dsimp [K]; positivity
  have hm : ‖m‖≤K := by
    have h₀ := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg V)).1 ((hm₀ i j).trans_eq (Real.sq_sqrt hV).symm)
    have h₁ := (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg V)).1 ((hm₁ i j).trans_eq (Real.sq_sqrt hV).symm)
    exact (norm_sub_le _ _).trans (by dsimp [K]; linarith)
  let m' := ((K⁻¹:ℝ):ℂ) • m
  have hm' : ‖m'‖≤1 := by
    rw [show m'=((K⁻¹:ℝ):ℂ) • m from rfl,norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hK)]
    rw [←div_eq_inv_mul]
    exact (div_le_one hK).2 hm
  have hms : ∀ᵐ θ ∂torusMeasure {j : Axis // j≠i.1} (2*Real.pi), (R⁻¹)^2≤∑ k,‖θ k‖^2 → m' θ=0 := by
    filter_upwards [ae_cutLp_band_support (hσ i) hR₀ hL₀ hRL j,Lp.coeFn_smul ((K⁻¹:ℝ):ℂ) m] with θ hθ hθ' hθ''
    rw [show m' θ=_ from hθ',Pi.smul_apply,show m θ=0 from hθ hθ'',smul_zero]
  have hreal (j) k : (torusCoeff (m₀ i j) k).im=0 :=
    cutLp_coeff_real _ (ballComplCutoff_neg_mem (hσ i) (inv_pos.mpr hR₀)) j k
  have hhigh (j : {j : Axis // j≠i.1}) :
      ∀ᵐ θ ∂torusMeasure {j : Axis // j≠i.1} (2*Real.pi),
        ∑ k,‖θ k‖^2<(R⁻¹)^2 → m₀ i j θ=0 := by
    filter_upwards [(memLp_cutMul (σ i) (KR i).measurableSet' (KR i).bound_pos (KR i).le_denom j 2).coeFn_toLp] with θ hθ hθ'
    rw [show m₀ i j θ = _ from hθ,cutMul,Set.indicator_of_notMem]
    simpa [KR,ballComplCutoff_set] using not_le_of_gt hθ'
  have hcard : Fintype.card {j : Axis // j≠i.1}=2 := by
    rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]; decide
  let e' : Fin 2 ≃ {j : Axis // j≠i.1} := Fintype.equivOfCardEq (by simp [hcard])
  let P : Datum 3 := (fun i=>p i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q i)
  let Y := fun ω=>transformedMinimizer (U.responseVariations ν) (U.responseBase ν P)
    (1+U.responseCoefficient ν (multiplierPlaquette m₀ ω))
  let X := fun ω=>∑ f : ↥U.plaquettes,realPartLp (translateLpC f.val.1 (multiplierField i m)) ω*
    (A (U.centeredEdge (U.responseSnd (Y ω)))) f*(w f*(B z) f)
  let X' := fun ω=>∑ f : ↥U.plaquettes,realPartLp (translateLpC f.val.1 (multiplierField i m')) ω*
    (A (U.centeredEdge (U.responseSnd (Y ω)))) f*(w f*(B z) f)
  have h := abs_integral_lowFreq_face_pair_le e m₀ U hU hsize₀ hν hV hm₀ s R S hR hsize hS hνS hVS
    hs p q hc i e' m' hm' hms hreal hhigh A B hA hB z hz w hw
  change Integrable X' μ ∧ |∫ ω,X' ω ∂μ|≤_ at h
  have he : X=ᵐ[μ] fun ω=>K*X' ω := by
    filter_upwards [ae_all_iff.2 (fun f : ↥U.plaquettes=>ae_realPartLp_scaled_multiplier i f.val.1 m K⁻¹)] with ω hω
    dsimp [X,X']
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro f _
    rw [show realPartLp (translateLpC f.val.1 (multiplierField i m')) ω=_ from hω f]
    field_simp [hK.ne']
  change Integrable X μ ∧ |∫ ω,X ω ∂μ|≤_
  refine ⟨(h.1.const_mul K).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_const_mul,abs_mul,abs_of_pos hK]
  exact (mul_le_mul_of_nonneg_left h.2 hK.le).trans_eq (by dsimp [K]; ac_rfl)
end OrientedLines

namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem ae_realPartLp_translated_multiplier (i : OrientedAxis dfix) (x : Site 3)
    (m : Lp ℂ 2 (torusMeasure {j : Axis // j≠i.1} (2*Real.pi))) :
    (fun ω=>realPartLp (translateLpC x (multiplierField i m)) ω)=ᵐ[environmentLaw dfix]
      fun ω=>(multiplierField i m (translate x ω)).re := by
  filter_upwards [coeFn_realPartLp (translateLpC x (multiplierField i m)),
    Lp.coeFn_compMeasurePreserving (multiplierField i m) (measurePreserving_translate x)] with ω h₁ h₂
  rw [h₁,show translateLpC x (multiplierField i m) ω=_ from h₂]
  rfl

set_option maxHeartbeats 1500000 in
/-- The actual antisymmetric plaquette coefficients paired with the two
weighted plaquette averages. -/
theorem abs_integral_band_plaquette_pair_le (e : ℕ≃LineIndex dfix)
    (U : Box 3) (hU : 0<U.volume) (hsize₀ : ∀ j,0<U.size j)
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ) (hσ : ∀ i j,0<σ i j)
    {ν V : ℝ} (hν : 1≤ν) (hV : 0≤V) (s : Axis→ℝ)
    (R L S : ℝ) (hR : 1≤R) (hRL : R≤L) (hsize : ∀ j,(U.size j:ℝ)≤R)
    (hS : 100000000≤S) (hνS : ν≤S) (hVS : V≤S) (hs : ∀ i,1≤s i ∧ s i≤S)
    (p q : Axis→ℝ) (hc : (∑ i,p i^2)+(∑ i,q i^2)≤1)
    (A B : U.EdgeSpace →L[ℝ] U.PlaquetteSpace) (hA : ‖A‖≤3) (hB : ‖B‖≤3)
    (z : U.EdgeSpace) (hz : ‖z‖≤1) :
    let μ := environmentLaw dfix
    let KR := fun i=>ballComplCutoff (T:=2*Real.pi) (hσ i) (inv_pos.mpr (show 0<R by linarith))
    let KL := fun i=>ballComplCutoff (T:=2*Real.pi) (hσ i) (inv_pos.mpr (show 0<L by linarith))
    let m₀ : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (KR i) j
    let m₁ : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (KL i) j
    let P : Datum 3 := (fun i=>p i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q i)
    let Y := fun ω=>transformedMinimizer (U.responseVariations ν) (U.responseBase ν P)
      (1+U.responseCoefficient ν (multiplierPlaquette m₀ ω))
    let X := fun ω=>∑ f : ↥U.plaquettes,multiplierPlaquette (m₁-m₀) ω f.val.1 f.val.2.1 f.val.2.2*
      (A (U.centeredEdge (U.responseSnd (Y ω)))) f*(B z) f
    (∀ i j,‖m₀ i j‖^2≤V) → (∀ i j,‖m₁ i j‖^2≤V) →
    Integrable X μ ∧ |∫ ω,X ω ∂μ|≤ (2*Real.sqrt V+1)*162*Real.exp 3*S^9900*R^(-(1:ℝ)/2) := by
  dsimp only
  intro hm₀ hm₁
  let μ := environmentLaw dfix
  have hR₀ : 0<R := by linarith
  have hL₀ : 0<L := by linarith
  let KR := fun i=>ballComplCutoff (T:=2*Real.pi) (hσ i) (inv_pos.mpr hR₀)
  let KL := fun i=>ballComplCutoff (T:=2*Real.pi) (hσ i) (inv_pos.mpr hL₀)
  let m₀ : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (KR i) j
  let m₁ : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (KL i) j
  let m := m₁-m₀
  let P : Datum 3 := (fun i=>p i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q i)
  let Y := fun ω=>transformedMinimizer (U.responseVariations ν) (U.responseBase ν P)
    (1+U.responseCoefficient ν (multiplierPlaquette m₀ ω))
  let X := fun ω=>∑ f : ↥U.plaquettes,multiplierPlaquette m ω f.val.1 f.val.2.1 f.val.2.2*
    (A (U.centeredEdge (U.responseSnd (Y ω)))) f*(B z) f
  let w (k l : Axis) (f : ↥U.plaquettes) : ℝ :=
    if k=f.val.2.2 ∧ l=f.val.2.1 then 1 else if k=f.val.2.1 ∧ l=f.val.2.2 then -1 else 0
  let V' := fun (k l : Axis) (f : ↥U.plaquettes) ω=>
    streamEntry' (fun i j=>multiplierField i (m i j)) k l (translate f.val.1 ω)
  let G := fun (k l : Axis) ω=>∑ f : ↥U.plaquettes,V' k l f ω*
    (A (U.centeredEdge (U.responseSnd (Y ω)))) f*(w k l f*(B z) f)
  let C := (2*Real.sqrt V+1)*9*Real.exp 3*S^9900*R^(-(1:ℝ)/2)
  have hC : 0≤C := by dsimp [C]; positivity
  have hG (k l : Axis) : Integrable (G k l) μ ∧ |∫ ω,G k l ω ∂μ|≤C := by
    by_cases hk : (k:ℕ)<dfix
    · by_cases hl : l≠k
      · let i : OrientedAxis dfix := ⟨k,hk⟩
        let j : {j : Axis // j≠i.val} := ⟨l,hl⟩
        have hw (f : ↥U.plaquettes) : |w k l f|≤1 := by dsimp [w]; split_ifs <;> norm_num
        have h := abs_integral_band_face_pair_le e U hU hsize₀ σ hσ hν hV s R L S hR hRL hsize
          hS hνS hVS hs p q hc i j A B hA hB z hz (w k l) hw hm₀ hm₁
        let G' := fun ω=>∑ f : ↥U.plaquettes,realPartLp (translateLpC f.val.1 (multiplierField i (m i j))) ω*
          (A (U.centeredEdge (U.responseSnd (Y ω)))) f*(w k l f*(B z) f)
        change Integrable G' μ ∧ |∫ ω,G' ω ∂μ|≤C at h
        have he : G k l=ᵐ[μ] G' := by
          filter_upwards [ae_all_iff.2 (fun f : ↥U.plaquettes=>ae_realPartLp_translated_multiplier i f.val.1 (m i j))] with ω hω
          dsimp [G,G']
          apply Finset.sum_congr rfl
          intro f _
          rw [hω f]
          dsimp [V',streamEntry']
          rw [dif_pos hk,dif_pos hl]
        exact ⟨h.1.congr he.symm,by rw [integral_congr_ae he]; exact h.2⟩
      · have he : G k l=0 := by funext ω; simp [G,V',streamEntry',hk,hl]
        rw [he]; simp [hC]
    · have he : G k l=0 := by funext ω; simp [G,V',streamEntry',hk]
      rw [he]; simp [hC]
  have he (ω : Environment dfix) : X ω=2*(∑ k : Axis,∑ l : Axis,G k l ω) := by
    let a := fun f : ↥U.plaquettes=>(A (U.centeredEdge (U.responseSnd (Y ω)))) f
    let b := fun f : ↥U.plaquettes=>(B z) f
    let T := fun (k l : Axis) (f : ↥U.plaquettes)=>V' k l f ω*a f*(w k l f*b f)
    have hterm (f : ↥U.plaquettes) :
        ∑ k : Axis,∑ l : Axis,T k l f =
          (V' f.val.2.2 f.val.2.1 f ω-V' f.val.2.1 f.val.2.2 f ω)*a f*b f := by
      have hne := ne_of_lt (U.mem_plaquettes.1 f.property).2.1
      have hw' (k l : Axis) : T k l f =
          (if k=f.val.2.2 ∧ l=f.val.2.1 then V' k l f ω*a f*b f else 0)-
          (if k=f.val.2.1 ∧ l=f.val.2.2 then V' k l f ω*a f*b f else 0) := by
        dsimp [T,w]
        split_ifs with h₁ h₂ <;> try ring
        exact False.elim (hne (h₂.1.symm.trans h₁.1))
      simp_rw [hw',Finset.sum_sub_distrib]
      have hsingle (k₀ l₀ : Axis) :
          (∑ k : Axis,∑ l : Axis,if k=k₀ ∧ l=l₀ then V' k l f ω*a f*b f else 0)=V' k₀ l₀ f ω*a f*b f := by
        rw [Finset.sum_eq_single k₀]
        · simp only [true_and]
          rw [Finset.sum_eq_single l₀]
          · simp
          · intro l _ hl; simp [hl]
          · simp
        · intro k _ hk; simp [hk]
        · simp
      rw [hsingle,hsingle]
      ring
    calc
      X ω = ∑ f : ↥U.plaquettes,2*((∑ k : Axis,∑ l : Axis,T k l f)) := by
        dsimp [X]
        apply Finset.sum_congr rfl
        intro f _
        rw [hterm]
        change 2*(V' f.val.2.2 f.val.2.1 f ω-V' f.val.2.1 f.val.2.2 f ω)*a f*b f=_
        ring
      _ = 2*(∑ k : Axis,∑ l : Axis,G k l ω) := by
        rw [←Finset.mul_sum]
        congr 1
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro k _
        rw [Finset.sum_comm]
  have hI : Integrable (fun ω=>∑ k : Axis,∑ l : Axis,G k l ω) μ :=
    integrable_finsetSum _ fun k _=>integrable_finsetSum _ fun l _=>(hG k l).1
  change Integrable X μ ∧ |∫ ω,X ω ∂μ|≤_
  refine ⟨(hI.const_mul 2).congr (Eventually.of_forall fun ω=>(he ω).symm),?_⟩
  simp_rw [he,integral_const_mul,abs_mul,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
  rw [integral_finsetSum _ (fun k _=>integrable_finsetSum _ fun l _=>(hG k l).1)]
  simp_rw [integral_finsetSum _ (fun l _=>(hG _ l).1)]
  have hb : |∑ k : Axis,∑ l : Axis,∫ ω,G k l ω ∂μ|≤9*C := by
    calc
      _ ≤ ∑ k : Axis,|∑ l : Axis,∫ ω,G k l ω ∂μ| := abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Axis,∑ l : Axis,C := Finset.sum_le_sum fun k _=>
        (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun l _=>(hG k l).2)
      _ = _ := by simp [Finset.sum_const]; ring
  refine (mul_le_mul_of_nonneg_left hb (by norm_num)).trans_eq ?_
  dsimp [C]
  rw [show (162:ℝ)=2*9*9 by norm_num]
  ac_rfl
end OrientedLines

namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

set_option maxHeartbeats 1200000 in
/-- The first constant-datum pairing in (constant.pairings). The stream
acts on the actual constant field of the normalized datum, and its weighted
mean is subtracted before pairing with the second component of the response. -/
theorem abs_integral_band_constant_residual_pair_le (e : ℕ≃LineIndex dfix)
    (U : Box 3) (hU : 0<U.volume) (hsize₀ : ∀ j,0<U.size j)
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ) (hσ : ∀ i j,0<σ i j)
    {ν V : ℝ} (hν : 1≤ν) (hV : 0≤V) (s : Axis→ℝ)
    (R L S : ℝ) (hR : 1≤R) (hRL : R≤L) (hsize : ∀ j,(U.size j:ℝ)≤R)
    (hS : 100000000≤S) (hνS : ν≤S) (hVS : V≤S) (hs : ∀ i,1≤s i ∧ s i≤S)
    (p q : Axis→ℝ) (hc : (∑ i,p i^2)+(∑ i,q i^2)≤1) :
    let μ := environmentLaw dfix
    let KR := fun i=>ballComplCutoff (T:=2*Real.pi) (hσ i) (inv_pos.mpr (show 0<R by linarith))
    let KL := fun i=>ballComplCutoff (T:=2*Real.pi) (hσ i) (inv_pos.mpr (show 0<L by linarith))
    let m₀ : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (KR i) j
    let m₁ : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (KL i) j
    let P : Datum 3 := (fun i=>p i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q i)
    let Y := fun ω=>transformedMinimizer (U.responseVariations ν) (U.responseBase ν P)
      (1+U.responseCoefficient ν (multiplierPlaquette m₀ ω))
    let F := fun ω=>U.streamOp (multiplierPlaquette (m₁-m₀) ω) (constField P.1)
    let E := fun ω=>-(Real.sqrt ν)⁻¹ • U.weightedEdgeRestrict (F ω-constField (U.edgeMean (F ω)))
    (∀ i j,‖m₀ i j‖^2≤V) → (∀ i j,‖m₁ i j‖^2≤V) →
    Integrable (fun ω=>⟪U.responseSnd (Y ω),E ω⟫) μ ∧
    |∫ ω,⟪U.responseSnd (Y ω),E ω⟫ ∂μ|≤ (2*Real.sqrt V+1)*324/Real.sqrt ν*Real.exp 3*S^9900*R^(-(1:ℝ)/2) := by
  dsimp only
  intro hm₀ hm₁
  let μ := environmentLaw dfix
  have hν₀ : 0<ν := by linarith
  have hR₀ : 0<R := by linarith
  have hL₀ : 0<L := by linarith
  let KR := fun i=>ballComplCutoff (T:=2*Real.pi) (hσ i) (inv_pos.mpr hR₀)
  let KL := fun i=>ballComplCutoff (T:=2*Real.pi) (hσ i) (inv_pos.mpr hL₀)
  let m₀ : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (KR i) j
  let m₁ : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (KL i) j
  let κ := fun ω=>multiplierPlaquette (m₁-m₀) ω
  let P : Datum 3 := (fun i=>p i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q i)
  let Y := fun ω=>transformedMinimizer (U.responseVariations ν) (U.responseBase ν P)
    (1+U.responseCoefficient ν (multiplierPlaquette m₀ ω))
  let z := U.weightedEdgeRestrict (constField P.1)
  let F := fun ω=>U.streamOp (κ ω) (constField P.1)
  let E := fun ω=>-(Real.sqrt ν)⁻¹ • U.weightedEdgeRestrict (F ω-constField (U.edgeMean (F ω)))
  have hz : ‖z‖≤1 := by
    apply U.norm_weightedEdgeRestrict_const_le_one hsize₀
    have hp : ∑ i,p i^2≤1 := by linarith [(Finset.sum_nonneg (s:=(Finset.univ : Finset Axis)) (f:=fun i=>q i^2) (fun _ _=>sq_nonneg _))]
    refine (Finset.sum_le_sum (g:=fun i=>p i^2) fun i _=>?_).trans hp
    change (p i/Real.sqrt (s i))^2≤p i^2
    rw [div_pow,Real.sq_sqrt (by linarith [(hs i).1])]
    exact div_le_self (sq_nonneg _) (hs i).1
  let G := fun (A B : U.EdgeSpace →L[ℝ] U.PlaquetteSpace) ω=>
    ∑ f : ↥U.plaquettes,κ ω f.val.1 f.val.2.1 f.val.2.2*
      (A (U.centeredEdge (U.responseSnd (Y ω)))) f*(B z) f
  let C := (2*Real.sqrt V+1)*162*Real.exp 3*S^9900*R^(-(1:ℝ)/2)
  have hA := U.norm_faceAOp_le_three hU
  have hB := U.norm_faceBOp_le_three hU
  have h₁ : Integrable (G U.faceAOp U.faceBOp) μ ∧ |∫ ω,G U.faceAOp U.faceBOp ω ∂μ|≤C :=
    abs_integral_band_plaquette_pair_le e U hU hsize₀ σ hσ hν hV s R L S hR hRL hsize
      hS hνS hVS hs p q hc _ _ hA hB z hz hm₀ hm₁
  have h₂ : Integrable (G U.faceBOp U.faceAOp) μ ∧ |∫ ω,G U.faceBOp U.faceAOp ω ∂μ|≤C :=
    abs_integral_band_plaquette_pair_le e U hU hsize₀ σ hσ hν hV s R L S hR hRL hsize
      hS hνS hVS hs p q hc _ _ hB hA z hz hm₀ hm₁
  have he (ω : Environment dfix) : ⟪U.responseSnd (Y ω),E ω⟫=
      -(Real.sqrt ν)⁻¹*(G U.faceAOp U.faceBOp ω-G U.faceBOp U.faceAOp ω) := by
    dsimp [E]
    rw [real_inner_smul_right,←U.centeredEdge_weightedEdgeRestrict hU,
      ←U.inner_centeredEdge_eq hU,show U.weightedEdgeRestrict (F ω)=U.finiteStreamCLM (κ ω) z from
        (U.finiteStream_weightedEdgeRestrict hU (κ ω) (constField P.1)).symm,
      U.finiteStreamCLM_eq hU]
    simp only [sub_apply,ContinuousLinearMap.comp_apply,inner_sub_right,ContinuousLinearMap.adjoint_inner_right]
    dsimp [G]
    congr 1
    congr 1
    · rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro f _
      rw [U.plaquetteMul_apply]
      simp only [RCLike.inner_apply,RCLike.conj_to_real]
      ring
    · rw [PiLp.inner_apply]
      apply Finset.sum_congr rfl
      intro f _
      rw [U.plaquetteMul_apply]
      simp only [RCLike.inner_apply,RCLike.conj_to_real]
      ring
  change Integrable (fun ω=>⟪U.responseSnd (Y ω),E ω⟫) μ ∧
    |∫ ω,⟪U.responseSnd (Y ω),E ω⟫ ∂μ|≤_ 
  refine ⟨((h₁.1.sub h₂.1).const_mul (-(Real.sqrt ν)⁻¹)).congr (Eventually.of_forall fun ω=>(he ω).symm),?_⟩
  simp_rw [he,integral_const_mul,integral_sub h₁.1 h₂.1,abs_mul,abs_neg,abs_of_nonneg (by positivity : 0≤(Real.sqrt ν)⁻¹)]
  have hb : |(∫ ω,G U.faceAOp U.faceBOp ω ∂μ)-(∫ ω,G U.faceBOp U.faceAOp ω ∂μ)|≤C+C := (abs_sub _ _).trans (add_le_add h₁.2 h₂.2)
  refine (mul_le_mul_of_nonneg_left hb (by positivity)).trans_eq ?_
  rw [show C+C=2*C by ring]
  dsimp [C]
  rw [show (324:ℝ)=2*162 by norm_num]
  simp only [div_eq_mul_inv]
  ac_rfl
end OrientedLines
