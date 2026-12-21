module

public import OrientedLines.Model.CenteredPairing

/-! # Constant-datum pairing with the projected stream correction -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped RealInnerProductSpace ENNReal NNReal Topology
namespace OrientedLines.Discrete.Box
open Analysis
variable {d : ℕ} (U : Box d)

theorem responseSnd_minimiser_eq_residual (hU : 0<U.volume) {ν : ℝ} (hν : 0<ν)
    (κ : Site d→Fin d→Fin d→ℝ) (P : Datum d) :
    U.responseSnd (transformedMinimizer (U.responseVariations ν) (U.responseBase ν P)
      (1+U.responseCoefficient ν κ))=Real.sqrt ν • U.weightedEdgeRestrict
        (U.residual (fun _ _=>ν) κ (U.minimiser hU (fun _ _=>hν) κ P)) := by
  rw [U.transformedMinimizer_eq_response hU hν,U.responseTransform_apply hU hν]
  ext e
  change (Real.sqrt ν)⁻¹*(U.edgeScale e*((U.minimiser hU (fun _ _=>hν) κ P).2-
      U.streamOp κ (U.minimiser hU (fun _ _=>hν) κ P).1) e.val.1 e.val.2)=
    Real.sqrt ν*(U.edgeScale e*U.residual (fun _ _=>ν) κ (U.minimiser hU (fun _ _=>hν) κ P) e.val.1 e.val.2)
  rw [residual,mulHom_apply]
  field_simp [(Real.sqrt_pos.2 hν).ne',hν.ne']
  rw [Real.sq_sqrt hν.le]
  ring

theorem norm_responseSnd_le : ‖U.responseSnd‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [one_mul]
  exact WithLp.norm_snd_le U.EdgeSpace z

/-- The normalized centered residual component extracted from one member of
the augmented response. -/
noncomputable def scaledCenteredResidual {I : Type} [Fintype I] (l : I) (i : Fin d) :
    ConstantResponseSpace (ResponseDirectSum (fun _ : I=>U.ResponseSpace)) →L[ℝ] U.VertexSpace :=
  (1/2:ℝ) • ((U.centeredDifference i).comp (U.responseSnd.comp
    ((PiLp.proj 2 (fun _ : I=>U.ResponseSpace) l).comp
      (PiLp.proj 2 (ConstantResponseFamily (ResponseDirectSum (fun _ : I=>U.ResponseSpace))) true))))

theorem scaledCenteredResidual_apply {I : Type} [Fintype I] (l : I) (i : Fin d)
    (z : ConstantResponseSpace (ResponseDirectSum (fun _ : I=>U.ResponseSpace))) :
    U.scaledCenteredResidual l i z=(1/2:ℝ) • U.centeredDifference i (U.responseSnd (z true l)) := rfl

theorem norm_scaledCenteredResidual_le {I : Type} [Fintype I] (hU : 0<U.volume) (l : I) (i : Fin d) :
    ‖U.scaledCenteredResidual l i‖≤1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro z
  rw [scaledCenteredResidual_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(1/2:ℝ)),one_mul]
  have hdiff := ((U.centeredDifference i).le_opNorm (U.responseSnd (z true l))).trans
    (mul_le_mul_of_nonneg_right (U.norm_centeredDifference_le hU i) (norm_nonneg _))
  have hsnd := (U.responseSnd.le_opNorm (z true l)).trans
    (by simpa using mul_le_mul_of_nonneg_right U.norm_responseSnd_le (norm_nonneg _))
  have h₃ := norm_proj_responseDirectSum_le (fun _ : I=>U.ResponseSpace) l (z true)
  have h₄ := norm_proj_responseDirectSum_le (ConstantResponseFamily (ResponseDirectSum (fun _ : I=>U.ResponseSpace))) true z
  linarith

theorem centeredDifference_weightedEdgeRestrict (hU : 0<U.volume) (i : Fin d) (F : Site d→Fin d→ℝ) :
    U.centeredDifference i (U.weightedEdgeRestrict F)=U.weightedVertexRestrict
      (fun x=>if x∈U.interior then F x i+F (x-unit i) i else 0) := by
  rw [U.centeredDifference_apply]
  congr 1
  funext x
  by_cases hx : x∈U.interior
  · simp only [if_pos hx]
    rw [U.weightedEdgeExtend_weightedEdgeRestrict hU F (x,i)
      (U.mem_edges.2 ⟨U.interior_subset_vertices hx,U.add_unit_mem_vertices hx i⟩),
      U.weightedEdgeExtend_weightedEdgeRestrict hU F (x-unit i,i)
      (U.mem_edges.2 ⟨U.sub_unit_mem_vertices hx i,by simpa using U.interior_subset_vertices hx⟩)]
  · simp [hx]
end OrientedLines.Discrete.Box

namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

set_option maxHeartbeats 1000000 in
/-- The signed pairing of a low-frequency line field with the actual scaled
zero-boundary potential and centered residual in a fixed normalized datum. -/
theorem abs_integral_lowFreq_potential_residual_pair_le (e : ℕ≃LineIndex dfix)
    (m₀ : StreamMultipliers dfix (2*Real.pi)) (U : Box 3) (hU : 0<U.volume)
    {ν V : ℝ} (hν : 1≤ν) (hV : 0≤V) (hm₀ : ∀ i j,‖m₀ i j‖^2≤V)
    (s : Axis→ℝ) (R S : ℝ) (hR : 1≤R) (hsize : ∀ j,(U.size j:ℝ)≤R)
    (hS : 100000000≤S) (hνS : ν≤S) (hVS : V≤S) (hs : ∀ i,1≤s i ∧ s i≤S)
    (p q : Axis→ℝ) (hc : (∑ i,p i^2)+(∑ i,q i^2)≤1)
    (i : OrientedAxis dfix) (e' : Fin 2≃{j : Axis // j≠i.1})
    (m : Lp ℂ 2 (torusMeasure {j : Axis // j≠i.1} (2*Real.pi))) (hm : ‖m‖≤1)
    (hms : ∀ᵐ θ ∂torusMeasure {j : Axis // j≠i.1} (2*Real.pi), (R⁻¹)^2≤∑ j,‖θ j‖^2 → m θ=0)
    (hreal : ∀ j k,(torusCoeff (m₀ i j) k).im=0)
    (hhigh : ∀ j,∀ᵐ θ ∂torusMeasure {j : Axis // j≠i.1} (2*Real.pi), ∑ j,‖θ j‖^2<(R⁻¹)^2 → m₀ i j θ=0) :
    let μ := environmentLaw dfix
    let P : Datum 3 := (fun i=>p i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q i)
    let κ := fun ω=>multiplierPlaquette m₀ ω
    let z := fun ω=>U.minimiser hU (fun _ _=> (show 0<ν by linarith)) (κ ω) P
    let u := fun ω=>(U.minimisingPotential hU (fun _ _=> (show 0<ν by linarith)) (κ ω) P : Site 3→ℝ)
    let r := fun ω=>U.residual (fun _ _=>ν) (κ ω) (z ω)
    let f := fun x : Site 3=>realPartLp (translateLpC x (multiplierField i m))
    let Q := fun ω=>(∑ x∈U.interior,f x ω*(u ω x/R)*(r ω x i.val+r ω (x-unit i.val) i.val))/(U.volume:ℝ)
    Integrable Q μ ∧ |∫ ω,Q ω ∂μ|≤
      4/Real.sqrt ν*Real.exp 3*S^9900*R^(-(1:ℝ)/2) := by
  dsimp only
  let μ := environmentLaw dfix
  have hν₀ : 0<ν := by linarith
  have hsν : 0<Real.sqrt ν := Real.sqrt_pos.2 hν₀
  have hR₀ : 0<R := by linarith
  have hvol : 0<(U.volume:ℝ) := by exact_mod_cast hU
  let P : Datum 3 := (fun i=>p i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q i)
  let κ := fun ω=>multiplierPlaquette m₀ ω
  let z := fun ω=>U.minimiser hU (fun _ _=>hν₀) (κ ω) P
  let u := fun ω=>(U.minimisingPotential hU (fun _ _=>hν₀) (κ ω) P : Site 3→ℝ)
  let r := fun ω=>U.residual (fun _ _=>ν) (κ ω) (z ω)
  let f := fun x : Site 3=>realPartLp (translateLpC x (multiplierField i m))
  let Y := fun (ω : Environment dfix)=>WithLp.toLp 2 (fun _ : Unit=>transformedMinimizer
    (U.responseVariations ν) (U.responseBase ν P) (1+U.responseCoefficient ν (κ ω)))
  let L₀ := U.scaledPotentialComponent ν R (I:=Unit) ()
  let M₀ := U.scaledCenteredResidual () i.val
  have hL := U.norm_scaledPotentialComponent_le hU hν hR (hsize 0) (I:=Unit) ()
  have hM := U.norm_scaledCenteredResidual_le hU ()
    i.val
  have hb := abs_integral_lowFreq_response_pair_le (I:=Unit) (J:=↥U.vertices) e m₀ U hU hν hV hm₀ s R S hR hsize
    hS hνS hVS hs (fun _=>p) (fun _=>q) (by simpa using hc) i e' m hm hms hreal hhigh id L₀ M₀ hL hM
  let X := fun ω=>∑ x:↥U.vertices,f x.val ω*(L₀ (constantResponseDatum (Y ω))) x*(M₀ (constantResponseDatum (Y ω))) x
  change Integrable X μ ∧ |∫ ω,X ω ∂μ|≤_ at hb
  obtain ⟨hI,hb⟩ := hb
  have hL₀ (ω : Environment dfix) (x : ↥U.vertices) :
      (L₀ (constantResponseDatum (Y ω))) x=(1/2:ℝ)*(U.vertexScale x*(u ω x.val/R)) := by
    rw [show L₀=U.scaledPotentialComponent ν R () from rfl,U.scaledPotentialComponent_constantResponseDatum,
      show (Y ω) ()=transformedMinimizer (U.responseVariations ν) (U.responseBase ν P) (1+U.responseCoefficient ν (κ ω)) from rfl,
      U.responsePotentialU_minimiser 0 hU hν₀ hR₀]
    change (1/2:ℝ)*(R⁻¹*(U.vertexScale x*u ω x.val))=_
    ring
  have hM₀ (ω : Environment dfix) (x : ↥U.vertices) :
      (M₀ (constantResponseDatum (Y ω))) x=(Real.sqrt ν/2)*(U.vertexScale x*
        (if x.val∈U.interior then r ω x.val i.val+r ω (x.val-unit i.val) i.val else 0)) := by
    rw [show M₀=U.scaledCenteredResidual () i.val from rfl,U.scaledCenteredResidual_apply]
    change ((1/2:ℝ) • U.centeredDifference i.val (U.responseSnd (transformedMinimizer
      (U.responseVariations ν) (U.responseBase ν P) (1+U.responseCoefficient ν (κ ω))))) x=_
    rw [U.responseSnd_minimiser_eq_residual hU hν₀,map_smul,U.centeredDifference_weightedEdgeRestrict hU]
    change (1/2:ℝ)*(Real.sqrt ν*(U.vertexScale x*(if x.val∈U.interior then
      r ω x.val i.val+r ω (x.val-unit i.val) i.val else 0)))=_
    ring
  have he (ω : Environment dfix) :
      X ω=(Real.sqrt ν/4)*((∑ x∈U.interior,f x ω*(u ω x/R)*(r ω x i.val+r ω (x-unit i.val) i.val))/(U.volume:ℝ)) := by
    change (∑ x:↥U.vertices,f x.val ω*(L₀ (constantResponseDatum (Y ω))) x*
      (M₀ (constantResponseDatum (Y ω))) x)=_
    simp_rw [hL₀,hM₀]
    have hpoint (x : ↥U.vertices) :
        f x.val ω*(1/2*(U.vertexScale x*(u ω x.val/R)))*
          (Real.sqrt ν/2*(U.vertexScale x*(if x.val∈U.interior then r ω x.val i.val+r ω (x.val-unit i.val) i.val else 0)))=
        Real.sqrt ν/4*(if x.val∈U.interior then
          f x.val ω*(u ω x.val/R)*(r ω x.val i.val+r ω (x.val-unit i.val) i.val)/(U.volume:ℝ) else 0) := by
      by_cases hx : x.val∈U.interior
      · simp only [if_pos hx]
        have hscale : (U.vertexScale x)^2=1/(U.volume:ℝ) := by
          rw [Box.vertexScale,U.vertexWeight_interior hx,Real.sq_sqrt (by positivity)]
        calc
          _ = Real.sqrt ν/4*((U.vertexScale x)^2*(f x.val ω*(u ω x.val/R)*(r ω x.val i.val+r ω (x.val-unit i.val) i.val))) := by ring
          _ = _ := by rw [hscale]; ring
      · simp [hx]
    simp_rw [hpoint]
    rw [←Finset.mul_sum,Finset.sum_div]
    congr 1
    rw [←Finset.sum_subtype U.vertices (fun _=>Iff.rfl)
      (fun x=>if x∈U.interior then f x ω*(u ω x/R)*(r ω x i.val+r ω (x-unit i.val) i.val)/(U.volume:ℝ) else 0)]
    rw [←Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.inter_eq_right.mpr U.interior_subset_vertices]
  refine ⟨?_,?_⟩
  · exact (hI.const_mul (4/Real.sqrt ν)).congr (Eventually.of_forall fun ω=>by
      change 4/Real.sqrt ν * X ω = _
      rw [he]
      field_simp [hsν.ne']
      rfl)
  simp_rw [he,integral_const_mul,abs_mul,abs_of_pos (by positivity : 0<Real.sqrt ν/4)] at hb
  rw [mul_comm (Real.sqrt ν/4)] at hb
  have h := (le_div_iff₀ (show 0<Real.sqrt ν/4 by positivity)).2 hb
  refine h.trans_eq ?_
  rw [div_eq_mul_inv,inv_div,div_eq_mul_inv]
  ac_rfl
end OrientedLines


namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
theorem ae_band_stream_curl_with_drift
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    (hσ : ∀ i j,0<σ i j) {R L : ℝ} (hR : 0<R) (hL : 0<L) :
    let KR := fun j=>ballComplCutoff (T:=2*Real.pi) (hσ j) (inv_pos.mpr hR)
    let KL := fun j=>ballComplCutoff (T:=2*Real.pi) (hσ j) (inv_pos.mpr hL)
    let κ := fun ω=>multiplierPlaquette ((fun i j=>cutLp (KL i) j)-(fun i j=>cutLp (KR i) j)) ω
    let v := fun (ω : Environment dfix) x i=>cutoffFineDrift σ KL i (translate x ω)-
      cutoffFineDrift σ KR i (translate x ω)
    let f := fun (i : OrientedAxis dfix) (x : Site 3)=>realPartLp
      (translateLpC x (multiplierField i (scaledBandDriftMultiplier (σ i) (hσ i) hR hL)))
    ∀ᵐ ω ∂environmentLaw dfix,
      (∀ x i j,κ ω x i j= -κ ω x j i) ∧
      (∀ x i,v ω (x+unit i) i=v ω x i) ∧
      (∀ x i,(∑ j,(κ ω x i j-κ ω (x-unit j) i j))= -4*v ω x i) ∧
      (∀ x i,f i x ω=2*R*v ω x i.val) := by
  dsimp only
  let KR := fun j=>ballComplCutoff (T:=2*Real.pi) (hσ j) (inv_pos.mpr hR)
  let KL := fun j=>ballComplCutoff (T:=2*Real.pi) (hσ j) (inv_pos.mpr hL)
  let κR := fun ω=>multiplierPlaquette (fun i j=>cutLp (KR i) j) ω
  let κL := fun ω=>multiplierPlaquette (fun i j=>cutLp (KL i) j) ω
  let κ := fun ω=>multiplierPlaquette ((fun i j=>cutLp (KL i) j)-(fun i j=>cutLp (KR i) j)) ω
  let v := fun (ω : Environment dfix) x i=>cutoffFineDrift σ KL i (translate x ω)-
    cutoffFineDrift σ KR i (translate x ω)
  let f := fun (i : OrientedAxis dfix) (x : Site 3)=>realPartLp
    (translateLpC x (multiplierField i (scaledBandDriftMultiplier (σ i) (hσ i) hR hL)))
  have he := ae_all_iff.2 (fun (x : Site 3)=>ae_all_iff.2 fun (i : OrientedAxis dfix)=>ae_scaledBandDrift_eq σ hσ hR hL i x)
  filter_upwards [ae_cutoff_stream_curl σ KR,ae_cutoff_stream_curl σ KL,
    ae_multiplierPlaquette_sub (fun i j=>cutLp (KL i) j) (fun i j=>cutLp (KR i) j),he] with ω h₁ h₂ hκ hfourier
  change κ ω=κL ω-κR ω at hκ
  change (∀ x i j,κR ω x i j= -κR ω x j i) ∧
    (∀ x i,cutoffFineDrift σ KR i (translate (x+unit i) ω)=cutoffFineDrift σ KR i (translate x ω)) ∧
    (∀ x i,(∑ j,(κR ω x i j-κR ω (x-unit j) i j))= -4*cutoffFineDrift σ KR i (translate x ω)) at h₁
  change (∀ x i j,κL ω x i j= -κL ω x j i) ∧
    (∀ x i,cutoffFineDrift σ KL i (translate (x+unit i) ω)=cutoffFineDrift σ KL i (translate x ω)) ∧
    (∀ x i,(∑ j,(κL ω x i j-κL ω (x-unit j) i j))= -4*cutoffFineDrift σ KL i (translate x ω)) at h₂
  change ∀ x i,f i x ω=2*R*v ω x i.val at hfourier
  have hskew (x : Site 3) (i j : Axis) : κ ω x i j= -κ ω x j i := by
    rw [hκ]
    change κL ω x i j-κR ω x i j= -(κL ω x j i-κR ω x j i)
    rw [h₁.1 x i j,h₂.1 x i j]
    ring
  have hv (x : Site 3) (i : Axis) : v ω (x+unit i) i=v ω x i := by
    dsimp [v]
    rw [h₁.2.1 x i,h₂.2.1 x i]
  have hc (x : Site 3) (i : Axis) : (∑ j, (κ ω x i j-κ ω (x-unit j) i j))= -4*v ω x i := by
    rw [hκ]
    simp only [Pi.sub_apply]
    have h : ∀ j : Axis,κL ω x i j-κR ω x i j-(κL ω (x-unit j) i j-κR ω (x-unit j) i j)=
      (κL ω x i j-κL ω (x-unit j) i j)-(κR ω x i j-κR ω (x-unit j) i j) := fun j=>by ring
    simp_rw [h]
    rw [Finset.sum_sub_distrib,h₁.2.2 x i,h₂.2.2 x i]
    dsimp [v]
    ring
  exact ⟨hskew,hv,hc,hfourier⟩
end OrientedLines

namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

set_option maxHeartbeats 1000000 in
/-- The second constant-datum pairing in (constant.pairings): the actual
stream gradient projection paired with the fine response. -/
theorem abs_integral_band_projection_residual_pair_le (e : ℕ≃LineIndex dfix)
    (U : Box 3) (hU : 0<U.volume)
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ) (hσ : ∀ i j,0<σ i j)
    {ν V : ℝ} (hν : 1≤ν) (hV : 0≤V) (s : Axis→ℝ)
    (R L S : ℝ) (hR : 1≤R) (hRL : R≤L) (hsize : ∀ j,(U.size j:ℝ)≤R)
    (hS : 100000000≤S) (hνS : ν≤S) (hVS : V≤S) (hs : ∀ i,1≤s i ∧ s i≤S)
    (p q : Axis→ℝ) (hc : (∑ i,p i^2)+(∑ i,q i^2)≤1) :
    let μ := environmentLaw dfix
    let KR := fun j=>ballComplCutoff (T:=2*Real.pi) (hσ j) (inv_pos.mpr (show 0<R by linarith))
    let KL := fun j=>ballComplCutoff (T:=2*Real.pi) (hσ j) (inv_pos.mpr (show 0<L by linarith))
    let m₀ : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (KR i) j
    let m₁ : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (KL i) j
    let κ := fun ω=>multiplierPlaquette m₀ ω
    let P : Datum 3 := (fun i=>p i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q i)
    let u := fun ω=>(U.minimisingPotential hU (fun _ _=> (show 0<ν by linarith)) (κ ω) P : Site 3→ℝ)
    let Y := fun ω=>transformedMinimizer (U.responseVariations ν) (U.responseBase ν P)
      (1+U.responseCoefficient ν (κ ω))
    let D := fun ω=>(Real.sqrt ν)⁻¹ • U.gradientProjection (U.weightedEdgeRestrict
      (U.streamOp (multiplierPlaquette (m₁-m₀) ω) (grad (u ω))))
    (∀ i j,‖m₀ i j‖^2≤V) →
    Integrable (fun ω=>⟪U.responseSnd (Y ω),D ω⟫) μ ∧
    |∫ ω,⟪U.responseSnd (Y ω),D ω⟫ ∂μ|≤12/Real.sqrt ν*Real.exp 3*S^9900*R^(-(1:ℝ)/2) := by
  dsimp only
  intro hm₀
  let μ := environmentLaw dfix
  have hν₀ : 0<ν := by linarith
  have hsν : 0<Real.sqrt ν := Real.sqrt_pos.2 hν₀
  have hR₀ : 0<R := by linarith
  have hL₀ : 0<L := by linarith
  let KR := fun j=>ballComplCutoff (T:=2*Real.pi) (hσ j) (inv_pos.mpr hR₀)
  let KL := fun j=>ballComplCutoff (T:=2*Real.pi) (hσ j) (inv_pos.mpr hL₀)
  let m₀ : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (KR i) j
  let m₁ : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (KL i) j
  let κ := fun ω=>multiplierPlaquette m₀ ω
  let κB := fun ω=>multiplierPlaquette (m₁-m₀) ω
  let P : Datum 3 := (fun i=>p i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q i)
  let z := fun ω=>U.minimiser hU (fun _ _=>hν₀) (κ ω) P
  let u := fun ω=>(U.minimisingPotential hU (fun _ _=>hν₀) (κ ω) P : Site 3→ℝ)
  let r := fun ω=>U.residual (fun _ _=>ν) (κ ω) (z ω)
  let Y := fun ω=>transformedMinimizer (U.responseVariations ν) (U.responseBase ν P)
      (1+U.responseCoefficient ν (κ ω))
  let D := fun ω=>(Real.sqrt ν)⁻¹ • U.gradientProjection (U.weightedEdgeRestrict
      (U.streamOp (κB ω) (grad (u ω))))
  let f := fun (i : OrientedAxis dfix) (x : Site 3)=>realPartLp
    (translateLpC x (multiplierField i (scaledBandDriftMultiplier (σ i) (hσ i) hR₀ hL₀)))
  let v := fun (ω : Environment dfix) x i=>cutoffFineDrift σ KL i (translate x ω)-
    cutoffFineDrift σ KR i (translate x ω)
  let G := fun (i : OrientedAxis dfix) ω=>(∑ x∈U.interior,f i x ω*(u ω x/R)*(r ω x i.val+r ω (x-unit i.val) i.val))/(U.volume:ℝ)
  let B := 4/Real.sqrt ν*Real.exp 3*S^9900*R^(-(1:ℝ)/2)
  have hG (i : OrientedAxis dfix) : Integrable (G i) μ ∧ |∫ ω,G i ω ∂μ|≤B := by
    have hcard : Fintype.card {j : Axis // j≠i.1}=2 := by
      rw [Fintype.card_subtype_compl,Fintype.card_subtype_eq]; decide
    let e' : Fin 2 ≃ {j : Axis // j≠i.1} := Fintype.equivOfCardEq (by simp [hcard])
    have hreal (j) k : (torusCoeff (m₀ i j) k).im=0 :=
      cutLp_coeff_real _ (ballComplCutoff_neg_mem (hσ i) (inv_pos.mpr hR₀)) j k
    have hhigh (j : {j : Axis // j≠i.1}) :
        ∀ᵐ θ ∂torusMeasure {j : Axis // j≠i.1} (2*Real.pi),
          ∑ k,‖θ k‖^2<(R⁻¹)^2 → m₀ i j θ=0 := by
      filter_upwards [(memLp_cutMul (σ i) (KR i).measurableSet' (KR i).bound_pos (KR i).le_denom j 2).coeFn_toLp] with θ hθ hθ'
      rw [show m₀ i j θ = _ from hθ,cutMul,Set.indicator_of_notMem]
      simpa [KR,ballComplCutoff_set] using not_le_of_gt hθ'
    exact abs_integral_lowFreq_potential_residual_pair_le e m₀ U hU hν hV hm₀ s R S hR hsize
      hS hνS hVS hs p q hc i e' (scaledBandDriftMultiplier (σ i) (hσ i) hR₀ hL₀)
      (norm_scaledBandDriftMultiplier_le hcard (σ i) (hσ i) hR hRL)
      (ae_scaledBandDriftMultiplier_support (σ i) (hσ i) hR₀ hL₀ hRL) hreal hhigh
  have he : (fun ω=>⟪U.responseSnd (Y ω),D ω⟫)=ᵐ[μ] fun ω=>∑ i,G i ω := by
    filter_upwards [ae_band_stream_curl_with_drift σ hσ hR₀ hL₀] with ω hω
    change (∀ x i j,κB ω x i j= -κB ω x j i) ∧
      (∀ x i,v ω (x+unit i) i=v ω x i) ∧
      (∀ x i,(∑ j,(κB ω x i j-κB ω (x-unit j) i j))= -4*v ω x i) ∧
      (∀ x i,f i x ω=2*R*v ω x i.val) at hω
    obtain ⟨ψ,hψ⟩ := U.exists_grad_eq_residual hU (U.energyBil_minimiser hU (fun _ _=>hν₀) (κ ω) P)
    have hr : U.weightedEdgeRestrict (r ω)=U.weightedEdgeRestrict (grad ψ) := by
      ext x
      rw [U.weightedEdgeRestrict_apply,U.weightedEdgeRestrict_apply,show r ω x.val.1 x.val.2=grad ψ x.val.1 x.val.2 from (hψ x.val x.property).symm]
    change ⟪U.responseSnd (Y ω),D ω⟫=_
    rw [show U.responseSnd (Y ω)=Real.sqrt ν • U.weightedEdgeRestrict (r ω) from U.responseSnd_minimiser_eq_residual hU hν₀ (κ ω) P]
    dsimp [D]
    rw [real_inner_smul_left,real_inner_smul_right,←mul_assoc,mul_inv_cancel₀ hsν.ne',one_mul,hr]
    have hmem : U.weightedEdgeRestrict (grad ψ)∈LinearMap.range (U.weightedEdgeRestrict.comp gradHom) := ⟨ψ,rfl⟩
    unfold Box.gradientProjection
    rw [←Submodule.inner_starProjection_left_eq_right,Submodule.starProjection_eq_self_iff.mpr hmem,
      U.inner_weightedEdgeRestrict,U.edgeInner_comm,U.edgeInner_streamOp_grad_eq_interior (κB ω) hω.1 (v ω) hω.2.1 hω.2.2.1 _ _
        (U.minimisingPotential hU (fun _ _=>hν₀) (κ ω) P).property]
    let A := fun x (i : Axis)=>v ω x i*(ψ (x+unit i)-ψ (x-unit i))
    have hfree (x : Site 3) (i : Axis) (hi : ¬(i:ℕ)<dfix) : A x i=0 := by simp [A,v,cutoffFineDrift,hi]
    have hs (x : Site 3) : (∑ i,A x i)=∑ i : OrientedAxis dfix,A x i.val := by
      classical
      rw [←Finset.sum_subtype (Finset.univ.filter (fun i : Axis=>(i:ℕ)<dfix)) (by simp) (A x),Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro i _
      split_ifs with hi
      · rfl
      · exact hfree x i hi
    change 2*(∑ x∈U.interior,u ω x*(∑ i,A x i))/(U.volume:ℝ)=_
    simp_rw [hs]
    simp only [Finset.mul_sum,Finset.sum_div]
    dsimp [G]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro x hx
    have h₁ : (x,i.val)∈U.edges := U.mem_edges.2 ⟨U.interior_subset_vertices hx,U.add_unit_mem_vertices hx _⟩
    have h₂ : (x-unit i.val,i.val)∈U.edges := U.mem_edges.2 ⟨U.sub_unit_mem_vertices hx _,by simpa using U.interior_subset_vertices hx⟩
    change ∀ e∈U.edges,grad ψ e.1 e.2=r ω e.1 e.2 at hψ
    have hg : ψ (x+unit i.val)-ψ (x-unit i.val)=r ω x i.val+r ω (x-unit i.val) i.val := by
      rw [show r ω x i.val=grad ψ x i.val from (hψ (x,i.val) h₁).symm,show r ω (x-unit i.val) i.val=grad ψ (x-unit i.val) i.val from (hψ (x-unit i.val,i.val) h₂).symm]
      simp only [grad,sub_add_cancel]
      ring
    dsimp [A]
    rw [hg,hω.2.2.2 x i]
    field_simp [hR₀.ne']
  have hI : Integrable (fun ω=>∑ i,G i ω) μ := integrable_finsetSum _ fun i _=>(hG i).1
  refine ⟨hI.congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_finsetSum _ (fun i _=>(hG i).1)]
  have h : |∑ i : OrientedAxis dfix,∫ ω,G i ω ∂μ|≤∑ _ : OrientedAxis dfix,B := (abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _=>(hG i).2)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  refine h.trans ?_
  have hcard : (Fintype.card (OrientedAxis dfix):ℝ)≤3 := by
    exact_mod_cast (Fintype.card_subtype_le (fun i : Axis=>(i:ℕ)<dfix))
  calc
    _ ≤ 3*B := mul_le_mul_of_nonneg_right hcard (by dsimp [B]; positivity)
    _ = _ := by dsimp [B]; rw [show 12 / Real.sqrt ν = 3 * (4 / Real.sqrt ν) by ring]; ac_rfl
end OrientedLines
