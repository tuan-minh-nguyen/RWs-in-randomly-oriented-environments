module

public import OrientedLines.Model.FourierProjection
public import OrientedLines.Model.CutoffPotentialBounds

/-! # Projected error for the normalized sharp-cutoff trials -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial
open scoped RealInnerProductSpace ENNReal NNReal Topology
namespace OrientedLines.Discrete.Box
variable {d : ℕ} (U : Box d)

theorem stream_projection_weighted_bound (hU : 0<U.volume)
    (κ : Site d→Fin d→Fin d→ℝ)
    (hκ : ∀ x i j,κ x i j = -κ x j i) (v : Site d→Fin d→ℝ)
    (hv : ∀ x i,v (x+unit i) i=v x i)
    (hc : ∀ x i,(∑ j, (κ x i j-κ (x-unit j) i j))= -4*v x i)
    (u : Site d→ℝ) (hu : u∈U.zeroBoundary) :
    ‖U.gradientProjection (U.weightedEdgeRestrict (U.streamOp κ (grad u)))‖^2 ≤
      16*(∑ x∈U.interior,∑ i,(u x*v x i)^2)/U.volume := by
  obtain ⟨f,hf,hbound⟩ := U.exists_stream_projection_bound hU κ hκ v hv hc u hu
  have h := U.norm_gradientProjection_le_of_solZero (U.streamOp κ (grad u)) _ hf
  rw [sub_sub_cancel,U.edgeInner_restrictEdge_left,U.edgeInner_comm (grad f),U.edgeInner_restrictEdge_left] at h
  exact h.trans hbound
end OrientedLines.Discrete.Box

namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem ae_band_stream_projection_le (U : Box 3) (hU : 0<U.volume)
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    (hσ : ∀ i j,0<σ i j) {R L : ℝ} (hR : 0<R) (hL : 0<L) :
    let KR := fun j=>ballComplCutoff (T:=2*Real.pi) (hσ j) (inv_pos.mpr hR)
    let KL := fun j=>ballComplCutoff (T:=2*Real.pi) (hσ j) (inv_pos.mpr hL)
    let κ := fun ω=>multiplierPlaquette ((fun i j=>cutLp (KL i) j)-(fun i j=>cutLp (KR i) j)) ω
    let f := fun (i : OrientedAxis dfix) (x : Site 3)=>realPartLp
      (translateLpC x (multiplierField i (scaledBandDriftMultiplier (σ i) (hσ i) hR hL)))
    ∀ᵐ ω ∂environmentLaw dfix,∀ u : U.zeroBoundary,
      ‖U.gradientProjection (U.weightedEdgeRestrict (U.streamOp (κ ω) (grad u)))‖^2≤
        4*(∑ x : ↥U.vertices, U.vertexWeight x.val/(U.volume:ℝ)*
          (∑ i : OrientedAxis dfix,(f i x.val ω)^2*((u : Site 3→ℝ) x.val/R)^2)) := by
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
    ae_multiplierPlaquette_sub (fun i j=>cutLp (KL i) j) (fun i j=>cutLp (KR i) j),he] with ω h₁ h₂ hκ hfourier u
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
  have hb := U.stream_projection_weighted_bound hU (κ ω) hskew (v ω) hv hc u u.property
  apply hb.trans
  have hs (x : Site 3) :
      (∑ i : Axis, ((u : Site 3→ℝ) x*v ω x i)^2)=
        ∑ i : OrientedAxis dfix,((u : Site 3→ℝ) x*v ω x i.val)^2 := by
    classical
    rw [←Finset.sum_subtype (Finset.univ.filter (fun i : Axis=>(i:ℕ)<dfix)) (by simp) (fun i=>((u : Site 3→ℝ) x*v ω x i)^2),Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    split_ifs with hi
    · rfl
    · simp [v,cutoffFineDrift,hi]
  have hpoint (x : Site 3) (i : OrientedAxis dfix) :
      4*((u : Site 3→ℝ) x*v ω x i.val)^2=(f i x ω)^2*((u : Site 3→ℝ) x/R)^2 := by
    rw [hfourier x i]
    field_simp [hR.ne']
    ring
  simp_rw [hs]
  have heq : (16*(∑ x∈U.interior,∑ i : OrientedAxis dfix,((u : Site 3→ℝ) x*v ω x i.val)^2)/(U.volume:ℝ))=
      4*(∑ x∈U.interior,U.vertexWeight x/(U.volume:ℝ)*
        (∑ i : OrientedAxis dfix,(f i x ω)^2*((u : Site 3→ℝ) x/R)^2)) := by
    rw [Finset.mul_sum,Finset.sum_div,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x hx
    rw [U.vertexWeight_interior hx]
    simp only [Finset.mul_sum,Finset.sum_div]
    apply Finset.sum_congr rfl
    intro i _
    rw [←hpoint x i]
    ring
  rw [heq]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  change _≤∑ x : ↥U.vertices,U.vertexWeight x.val/(U.volume:ℝ)*
    (∑ i : OrientedAxis dfix,(f i x.val ω)^2*((u : Site 3→ℝ) x.val/R)^2)
  rw [←Finset.sum_subtype U.vertices (fun _=>Iff.rfl) (fun x=>U.vertexWeight x/(U.volume:ℝ)*(∑ i : OrientedAxis dfix,(f i x ω)^2*((u : Site 3→ℝ) x/R)^2))]
  apply Finset.sum_le_sum_of_subset_of_nonneg U.interior_subset_vertices
  intro x _ _
  exact mul_nonneg (div_nonneg (U.vertexWeight_pos x).le (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _=>mul_nonneg (sq_nonneg _) (sq_nonneg _))
end OrientedLines

namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

set_option maxHeartbeats 3000000 in
/-- Expected energy of the actual projected stream of a minimizing potential
at random polynomial data. The basis potentials are those of the fine cutoff. -/
theorem integral_band_stream_projection_le (e : ℕ≃LineIndex dfix)
    (U : Box 3) (hU : 0<U.volume)
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ) (hσ : ∀ i j,0<σ i j)
    {ν V : ℝ} (hν : 1≤ν) (hV : 0≤V)
    (s : Axis→ℝ) (a : K→lp (fun _ : LineIndex dfix=>ℝ) 2)
    (hA₂ : ∀ k,‖a k‖^2≤1) {η : ℝ} (hη : 0≤η)
    (hA : ∀ k b,|a k b|≤η)
    (R L A S : ℝ) (hR : 1≤R) (hRL : R≤L) (hsize : ∀ j,(U.size j:ℝ)≤R)
    (hA₀ : 0≤A) (hηR : η≤A/R) (hηmin : 1/R≤η)
    (hS : 100000000≤S) (hνS : ν≤S) (hVS : V≤S) (hAS : A≤S)
    (hs : ∀ i,1≤s i ∧ s i≤S)
    (p₀ q₀ : I→Axis→ℝ) (hc : ∑ l,((∑ i,p₀ l i^2)+(∑ i,q₀ l i^2))≤1)
    (p : I→MvPolynomial K ℝ) (b₀ : ℕ) (hp : ∀ i,(p i).totalDegree≤2)
    (hcoeff : ∀ i,coeffAbsSum (p i)≤S^b₀) :
    let μ := environmentLaw dfix
    let KR := fun j=>ballComplCutoff (T:=2*Real.pi) (hσ j) (inv_pos.mpr (show 0<R by linarith))
    let KL := fun j=>ballComplCutoff (T:=2*Real.pi) (hσ j) (inv_pos.mpr (show 0<L by linarith))
    let m₀ : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (KR i) j
    let m₁ : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (KL i) j
    let Z := fun (ω : Environment dfix) k=>lineField dfix (a k) ω
    let P : I→Datum 3 := fun l=>(fun i=>p₀ l i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q₀ l i)
    let u := fun ω=>U.minimisingPotential hU (fun _ _=> (show 0<ν by linarith))
      (multiplierPlaquette m₀ ω) (∑ i,eval (Z ω) (p i) • P i)
    let u₀ := fun (ω : Environment dfix) l x=>(U.minimisingPotential hU (fun _ _=> (show 0<ν by linarith))
        (multiplierPlaquette m₀ ω) (P l) : Site 3→ℝ) x/R
    let W := fun (x : ↥U.vertices)=>U.vertexWeight x.val/(U.volume:ℝ)
    let D := fun ω=>ν⁻¹*‖U.gradientProjection (U.weightedEdgeRestrict
      (U.streamOp (multiplierPlaquette (m₁-m₀) ω) (grad (u ω))))‖^2
    (∀ i j,‖m₀ i j‖^2≤V) →
    (∀ k (q : ↥U.plaquettes),⟪a k,streamLineCoeffs m₀ q.val.1 q.val.2.1 q.val.2.2⟫=0) →
    Integrable D μ ∧
    (∫ ω,D ω ∂μ)≤4*(Fintype.card (OrientedAxis dfix):ℝ)/ν*
      (405*(Real.exp 3)^2*
        ((∑ i,∫ ω,(eval (Z ω) (p i))^2 ∂μ)+(Fintype.card I:ℝ)*S^(b₀+b₀+19800)*R^(-(1:ℝ)/2))*
        (∫ ω,∑ x:↥U.vertices,W x*(∑ i,(u₀ ω i x.val)^2) ∂μ)+
      ((Fintype.card I:ℝ)*Real.exp 3)^2*(4*S^(b₀+b₀+26400)*R^(-(1:ℝ)/2))) := by
  dsimp only
  intro hm₀ hcancel
  let μ := environmentLaw dfix
  have hR₀ : 0<R := by linarith
  have hL₀ : 0<L := by linarith
  let KR := fun j=>ballComplCutoff (T:=2*Real.pi) (hσ j) (inv_pos.mpr hR₀)
  let KL := fun j=>ballComplCutoff (T:=2*Real.pi) (hσ j) (inv_pos.mpr hL₀)
  let m₀ : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (KR i) j
  let m₁ : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (KL i) j
  let Z := fun (ω : Environment dfix) k=>lineField dfix (a k) ω
  let P : I→Datum 3 := fun l=>(fun i=>p₀ l i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q₀ l i)
  let u := fun ω=>U.minimisingPotential hU (fun _ _=> (show 0<ν by linarith))
    (multiplierPlaquette m₀ ω) (∑ i,eval (Z ω) (p i) • P i)
  let u₀ := fun (ω : Environment dfix) l x=>(U.minimisingPotential hU (fun _ _=> (show 0<ν by linarith))
    (multiplierPlaquette m₀ ω) (P l) : Site 3→ℝ) x/R
  let W := fun (x : ↥U.vertices)=>U.vertexWeight x.val/(U.volume:ℝ)
  let f := fun (i : OrientedAxis dfix) (x : Site 3)=>realPartLp
    (translateLpC x (multiplierField i (scaledBandDriftMultiplier (σ i) (hσ i) hR₀ hL₀)))
  let G := fun (i : OrientedAxis dfix) ω=>∑ x:↥U.vertices,W x*(f i x.val ω)^2*
    (∑ j,u₀ ω j x.val*eval (Z ω) (p j))^2
  let D := fun ω=>ν⁻¹*‖U.gradientProjection (U.weightedEdgeRestrict
    (U.streamOp (multiplierPlaquette (m₁-m₀) ω) (grad (u ω))))‖^2
  let B := 405*(Real.exp 3)^2*
        ((∑ i,∫ ω,(eval (Z ω) (p i))^2 ∂μ)+(Fintype.card I:ℝ)*S^(b₀+b₀+19800)*R^(-(1:ℝ)/2))*
        (∫ ω,∑ x:↥U.vertices,W x*(∑ i,(u₀ ω i x.val)^2) ∂μ)+
      ((Fintype.card I:ℝ)*Real.exp 3)^2*(4*S^(b₀+b₀+26400)*R^(-(1:ℝ)/2))
  change Integrable D μ ∧ (∫ ω,D ω ∂μ)≤4*(Fintype.card (OrientedAxis dfix):ℝ)/ν*B
  have hG (i : OrientedAxis dfix) : Integrable (G i) μ ∧ (∫ ω,G i ω ∂μ)≤B := by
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
    exact integral_lowFreq_multiplier_potential_sq_le e m₀ U hU hν hV hm₀ s a hA₂ hη hA hcancel R A S hR hsize
      hA₀ hηR hηmin hS hνS hVS hAS hs p₀ q₀ hc p b₀ hp hcoeff i e'
      (scaledBandDriftMultiplier (σ i) (hσ i) hR₀ hL₀)
      (norm_scaledBandDriftMultiplier_le hcard (σ i) (hσ i) hR hRL)
      (ae_scaledBandDriftMultiplier_support (σ i) (hσ i) hR₀ hL₀ hRL) hreal hhigh
  have hu (ω : Environment dfix) (x : Site 3) :
      (u ω : Site 3→ℝ) x/R=∑ j,u₀ ω j x*eval (Z ω) (p j) := by
    dsimp [u,u₀]
    rw [map_sum]
    simp_rw [map_smul,Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul]
    rw [Finset.sum_div]
    exact Finset.sum_congr rfl fun j _=>by ring
  have hdom : ∀ᵐ ω ∂μ,D ω≤(4/ν)*∑ i,G i ω := by
    filter_upwards [ae_band_stream_projection_le U hU σ hσ hR₀ hL₀] with ω hω
    have h := hω (u ω)
    change ‖U.gradientProjection (U.weightedEdgeRestrict
      (U.streamOp (multiplierPlaquette (m₁-m₀) ω) (grad (u ω))))‖^2≤
        4*(∑ x:↥U.vertices,W x*(∑ i : OrientedAxis dfix,(f i x.val ω)^2*((u ω : Site 3→ℝ) x.val/R)^2)) at h
    simp_rw [hu] at h
    dsimp only [D,G]
    refine (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_
    rw [←mul_assoc,show ν⁻¹*4=4/ν by ring]
    congr 1
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _=>Finset.sum_congr rfl fun _ _=>by ring
  have hDm : AEStronglyMeasurable D μ := by
    have hUm (x : Site 3) : Measurable fun ω=>(u ω : Site 3→ℝ) x := by
      have hz (k : K) : Measurable fun ω=>Z ω k := Lp.stronglyMeasurable _ |>.measurable
      have heval (i : I) : Measurable fun ω=>eval (Z ω) (p i) :=
        (continuous_eval (p i)).measurable.comp (measurable_pi_lambda _ hz)
      have heq : ∀ ω,(u ω : Site 3→ℝ) x=∑ j,eval (Z ω) (p j)*
          (U.minimisingPotential hU (fun _ _=> (show 0<ν by linarith))
            (multiplierPlaquette m₀ ω) (P j) : Site 3→ℝ) x := by
        intro ω
        dsimp [u]
        rw [map_sum]
        simp_rw [map_smul,Submodule.coe_sum,Finset.sum_apply,Submodule.coe_smul,Pi.smul_apply,smul_eq_mul]
      simp_rw [heq]
      exact Finset.measurable_sum _ fun i _=>(heval i).mul
        (U.measurable_minimisingPotential_apply hU (fun _ _=>by linarith) (measurable_multiplierPlaquette m₀) (P i) x)
    have hgrad (x : Site 3) (i : Axis) : Measurable fun ω=>grad (u ω) x i :=
      (hUm (x+unit i)).sub (hUm x)
    have hκ := measurable_multiplierPlaquette (m₁-m₀)
    have hF (x : Site 3) (i : Axis) : Measurable fun ω=>U.streamOp (multiplierPlaquette (m₁-m₀) ω) (grad (u ω)) x i := by
      unfold Box.streamOp Box.streamNum
      refine (Finset.measurable_sum _ fun p _=>?_).div_const _
      have ha : Measurable fun ω=>faceA (grad (u ω)) p.1 p.2.1 p.2.2 :=
        ((hgrad _ _).add (hgrad _ _)).div_const _
      have hb : Measurable fun ω=>faceB (grad (u ω)) p.1 p.2.1 p.2.2 :=
        ((hgrad _ _).add (hgrad _ _)).div_const _
      refine (measurable_const.mul (hκ p.1 p.2.1 p.2.2)).mul ?_
      have hm (e : Site 3 × Axis) (f : Environment dfix→ℝ) (hf : Measurable f) :
          Measurable fun ω=>if (x,i)=e then f ω/2 else 0 := by
        by_cases he : (x,i)=e
        · simpa only [if_pos he] using hf.div_const 2
        · simp only [if_neg he]; exact measurable_const
      exact (((hm _ _ hb).add (hm _ _ hb)).sub (hm _ _ ha)).sub (hm _ _ ha)
    have hm := aestronglyMeasurable_weightedEdgeRestrict U _ (fun x i=>(hF x i).aestronglyMeasurable)
    exact ((U.gradientProjection.continuous.comp_aestronglyMeasurable hm).norm.pow 2).const_mul _
  have hI : Integrable (fun ω=>(4/ν)*∑ i,G i ω) μ :=
    (integrable_finsetSum _ fun i _=>(hG i).1).const_mul _
  have hD : Integrable D μ := hI.mono' hDm (by
    filter_upwards [hdom] with ω hω
    rw [Real.norm_eq_abs,abs_of_nonneg (by dsimp [D]; positivity)]
    exact hω)
  refine ⟨hD,(integral_mono_ae hD hI hdom).trans ?_⟩
  rw [integral_const_mul,integral_finsetSum _ (fun i _=>(hG i).1)]
  have hsum := Finset.sum_le_sum (fun i (_ : i∈(Finset.univ : Finset (OrientedAxis dfix)))=>(hG i).2)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hsum
  exact (mul_le_mul_of_nonneg_left hsum (by positivity : 0≤4/ν)).trans_eq (by ring)
end OrientedLines

namespace OrientedLines
open Analysis Discrete Matrix
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {K : Type} [Fintype K] [DecidableEq K]

set_option maxHeartbeats 3000000 in
/-- The sum of the expected normalized potential norms for the scaled
standard basis, with exactly the trace defect from (pot). -/
theorem integral_normalizedBasisP_potential_sum_le (U : Box 3) (R : ℕ) (hR : 1≤R)
    (hsize : ∀ j,U.size j=R) (hU : 0<U.volume)
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    {c s ν : ℝ} (hc : 0<c) (hσ : ∀ i j,1≤σ i j) (hs : ∀ i j,σ i j≤s)
    (hν : 3≤ν) (hνs : ν≤s) (hrange : c*s^(3/2:ℝ)≤1+Real.log (R:ℝ)) :
    let a := fun i : Axis=>if (i:ℕ)<dfix then s else ν
    let KR := fun j=>ballComplCutoff (T:=2*Real.pi) (fun k=>zero_lt_one.trans_le (hσ j k))
      (inv_pos.mpr (show 0<(R:ℝ) by exact_mod_cast (show 0<R by omega)))
    let κ := fun ω=>multiplierPlaquette (fun i j=>cutLp (KR i) j) ω
    let hν' : ∀ (x : Site 3) (i : Axis),0<(fun _ _=>ν) x i := fun _ _=>by linarith
    let B : Matrix Axis Axis ℝ := Matrix.of fun i j=>
      U.meanCoarseBil (environmentLaw dfix) hU hν' κ (Pi.single i 1,0) (Pi.single j 1,0)
    let D := Matrix.diagonal fun i=>(Real.sqrt (a i))⁻¹
    let δ := (D*B*D-1).trace
    let u := fun (ω : Environment dfix) l x=>(U.minimisingPotential hU hν' (κ ω)
      (normalizedBasisP a l) : Site 3→ℝ) x/(R:ℝ)
    let W := fun (x : ↥U.vertices)=>U.vertexWeight x.val/(U.volume:ℝ)
    (∀ i,(∫ ω,U.coarseForm (fun _ _=>ν) (κ ω) 0 (Pi.single i (Real.sqrt (a i))) ∂environmentLaw dfix)=1) →
    0≤δ ∧
    (∫ ω,∑ x:↥U.vertices,W x*(∑ l,(u ω l x.val)^2) ∂environmentLaw dfix)≤
      20*δ/ν+(30+2688*(2/c)*(3*(2/c)+3*(2/c)^2+884736*(2/c)*(2+Real.pi^2)))/s := by
  dsimp only
  intro hflux
  let a := fun i : Axis=>if (i:ℕ)<dfix then s else ν
  have hR₀ : 0<(R:ℝ) := by exact_mod_cast (show 0<R by omega)
  let KR := fun j=>ballComplCutoff (T:=2*Real.pi) (fun k=>zero_lt_one.trans_le (hσ j k)) (inv_pos.mpr hR₀)
  let κ := fun ω=>multiplierPlaquette (fun i j=>cutLp (KR i) j) ω
  let hν' : ∀ (x : Site 3) (i : Axis),0<(fun _ _=>ν) x i := fun _ _=>by linarith
  let B : Matrix Axis Axis ℝ := Matrix.of fun i j=>
    U.meanCoarseBil (environmentLaw dfix) hU hν' κ (Pi.single i 1,0) (Pi.single j 1,0)
  let D := Matrix.diagonal fun i=>(Real.sqrt (a i))⁻¹
  let δ := (D*B*D-1).trace
  let E := 20*δ/ν+(30+2688*(2/c)*(3*(2/c)+3*(2/c)^2+884736*(2/c)*(2+Real.pi^2)))/s
  let P : Axis⊕Axis→Datum 3 := Sum.elim
    (fun i=>(Pi.single i (Real.sqrt (a i))⁻¹,0)) (fun i=>(0,Pi.single i (Real.sqrt (a i))))
  let u := fun (ω : Environment dfix) l=>(U.minimisingPotential hU hν' (κ ω) (normalizedBasisP a l) : Site 3→ℝ)
  let W := fun (x : ↥U.vertices)=>U.vertexWeight x.val/(U.volume:ℝ)
  change 0≤δ ∧ (∫ ω,∑ x:↥U.vertices,W x*(∑ l,(u ω l x.val/(R:ℝ))^2) ∂environmentLaw dfix)≤E
  have hK (j : OrientedAxis dfix) :
      ballComplCutoff (T:=2*Real.pi) (fun k=>zero_lt_one.trans_le (hσ j k))
      (Real.sqrt_pos.2 (show 0<((R:ℝ)^2)⁻¹ by positivity)) = KR j := by
    have he : Real.sqrt (((R:ℝ)^2)⁻¹)=(R:ℝ)⁻¹ := by rw [Real.sqrt_inv,Real.sqrt_sq hR₀.le]
    unfold KR
    congr 1
  have hP (l : Axis⊕Axis) : (∑ i,(Pi.single l (1/3:ℝ) : Axis⊕Axis→ℝ) i • P i)=normalizedBasisP a l := by
    rw [Finset.sum_eq_single l]
    · rw [Pi.single_eq_same,normalizedBasisP_eq]
      congr 1
      cases l with
      | inl i =>
        apply Prod.ext <;> funext j <;> by_cases h : j=i <;> simp [P,datumEquiv,Box.normalizationWeight,h]
      | inr i =>
        apply Prod.ext <;> funext j <;> by_cases h : j=i <;> simp [P,datumEquiv,Box.normalizationWeight,h]
    · intro i _ h
      simp [Pi.single_eq_of_ne h]
    · simp
  have hB (l : Axis⊕Axis) :
      0≤δ ∧ Integrable (fun ω=>U.inner (u ω l) (u ω l)) (environmentLaw dfix) ∧
      (∫ ω,U.inner (u ω l) (u ω l) ∂environmentLaw dfix)/(R:ℝ)^2≤(1/9:ℝ)*E := by
    have h := integral_cutoff_normalized_potentials_le U R hR hsize hU σ hc hσ hs hν hνs hrange (Pi.single l (1/3:ℝ) : Axis⊕Axis→ℝ)
    dsimp only at h
    simp_rw [hK] at h
    have h := h hflux
    change 0≤δ ∧ Integrable (fun ω=>U.inner
      (U.minimisingPotential hU hν' (κ ω) (∑ i,(Pi.single l (1/3:ℝ) : Axis⊕Axis→ℝ) i • P i))
      (U.minimisingPotential hU hν' (κ ω) (∑ i,(Pi.single l (1/3:ℝ) : Axis⊕Axis→ℝ) i • P i))) _ ∧ _ at h
    simp only [hP] at h
    refine ⟨h.1,h.2.1,?_⟩
    have hs : (∑ i,(Pi.single l (1/3:ℝ) : Axis⊕Axis→ℝ) i^2)=(1/9:ℝ) := by
      rw [Finset.sum_eq_single l]
      · norm_num
      · intro i _ hi
        simp [Pi.single_eq_of_ne hi]
      · simp
    have hh := h.2.2.2.1
    change (∫ ω,U.inner
      (U.minimisingPotential hU hν' (κ ω) (∑ i,(Pi.single l (1/3:ℝ) : Axis⊕Axis→ℝ) i • P i))
      (U.minimisingPotential hU hν' (κ ω) (∑ i,(Pi.single l (1/3:ℝ) : Axis⊕Axis→ℝ) i • P i)) ∂environmentLaw dfix)/(R:ℝ)^2≤
      (∑ i,(Pi.single l (1/3:ℝ) : Axis⊕Axis→ℝ) i^2)*E at hh
    rw [hs,hP] at hh
    exact hh
  have hδ : 0≤δ := (hB (Sum.inl 0)).1
  refine ⟨hδ,?_⟩
  have hν₀ : 0<ν := by linarith
  have hs₀ : 0<s := by linarith
  have hE : 0≤E := by dsimp [E]; positivity
  have heq (ω : Environment dfix) :
      (∑ x:↥U.vertices,W x*(∑ l,(u ω l x.val/(R:ℝ))^2))=
        ∑ l,U.inner (u ω l) (u ω l)/(R:ℝ)^2 := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro l _
    rw [Box.inner,Finset.sum_div,Finset.sum_div,Finset.sum_subtype U.vertices (fun _=>Iff.rfl)]
    apply Finset.sum_congr rfl
    intro x _
    dsimp [W]
    rw [div_pow]
    ring
  simp_rw [heq]
  rw [integral_finsetSum _ (fun l _=>(hB l).2.1.div_const _)]
  simp_rw [integral_div]
  have hs := Finset.sum_le_sum (fun l (_ : l∈(Finset.univ : Finset (Axis⊕Axis)))=>(hB l).2.2)
  apply hs.trans
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_sum,Fintype.card_fin,nsmul_eq_mul]
  linarith
end OrientedLines

namespace OrientedLines
open Analysis Discrete Matrix
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {K : Type} [Fintype K] [DecidableEq K]

set_option maxHeartbeats 3000000 in
/-- Equation (projerr) for the six polynomial data and actual sharp cutoffs.
The displayed remainder retains the explicit potential bound, before collecting
the scale-polynomial factors. -/
theorem integral_normalized_band_projection_le (e : ℕ≃LineIndex dfix)
    (U : Box 3) (R : ℕ) (hR : 1≤R) (hsize : ∀ j,U.size j=R) (hU : 0<U.volume)
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    {c s ν V : ℝ} (hc : 0<c) (hσ : ∀ i j,1≤σ i j) (hs : ∀ i j,σ i j≤s)
    (hν : 3≤ν) (hνs : ν≤s) (hV : 0≤V) (hrange : c*s^(3/2:ℝ)≤1+Real.log (R:ℝ))
    (a : K→lp (fun _ : LineIndex dfix=>ℝ) 2) (hA₂ : ∀ k,‖a k‖^2≤1)
    {η : ℝ} (hη : 0≤η) (hA : ∀ k b,|a k b|≤η)
    (L A S : ℝ) (hRL : (R:ℝ)≤L) (hA₀ : 0≤A) (hηR : η≤A/(R:ℝ)) (hηmin : 1/(R:ℝ)≤η)
    (hS : 100000000≤S) (hsS : s≤S) (hVS : V≤S) (hAS : A≤S)
    (p : (Axis⊕Axis)→MvPolynomial K ℝ) (b₀ : ℕ)
    (hp : ∀ i,(p i).totalDegree≤2) (hcoeff : ∀ i,coeffAbsSum (p i)≤S^b₀) :
    let μ := environmentLaw dfix
    let a₀ := fun i : Axis=>if (i:ℕ)<dfix then s else ν
    let KR := fun j=>ballComplCutoff (T:=2*Real.pi) (fun k=>zero_lt_one.trans_le (hσ j k))
      (inv_pos.mpr (show 0<(R:ℝ) by exact_mod_cast (show 0<R by omega)))
    let KL := fun j=>ballComplCutoff (T:=2*Real.pi) (fun k=>zero_lt_one.trans_le (hσ j k))
      (inv_pos.mpr (lt_of_lt_of_le (show 0<(R:ℝ) by exact_mod_cast (show 0<R by omega)) hRL))
    let m₀ : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (KR i) j
    let m₁ : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (KL i) j
    let κ := fun ω=>multiplierPlaquette m₀ ω
    let hν' : ∀ (x : Site 3) (i : Axis),0<(fun _ _=>ν) x i := fun _ _=>by linarith
    let B : Matrix Axis Axis ℝ := Matrix.of fun i j=>
      U.meanCoarseBil μ hU hν' κ (Pi.single i 1,0) (Pi.single j 1,0)
    let D := Matrix.diagonal fun i=>(Real.sqrt (a₀ i))⁻¹
    let δ := (D*B*D-1).trace
    let Z := fun (ω : Environment dfix) k=>lineField dfix (a k) ω
    let X := fun ω i=>eval (Z ω) (p i)
    let u := fun ω=>U.minimisingPotential hU hν' (κ ω)
      (datumEquiv 3 (Box.normalizationWeight a₀*X ω))
    let E := 20*δ/ν+(30+2688*(2/c)*(3*(2/c)+3*(2/c)^2+884736*(2/c)*(2+Real.pi^2)))/s
    let F := fun ω=>ν⁻¹*‖U.gradientProjection (U.weightedEdgeRestrict
      (U.streamOp (multiplierPlaquette (m₁-m₀) ω) (grad (u ω))))‖^2
    (∀ i j,‖m₀ i j‖^2≤V) →
    (∀ k (q : ↥U.plaquettes),⟪a k,streamLineCoeffs m₀ q.val.1 q.val.2.1 q.val.2.2⟫=0) →
    (∀ i,(∫ ω,U.coarseForm (fun _ _=>ν) (κ ω) 0 (Pi.single i (Real.sqrt (a₀ i))) ∂μ)=1) →
    0≤δ ∧ Integrable F μ ∧
    (∫ ω,F ω ∂μ)≤12/ν*
      (405*(Real.exp 3)^2*(9*(∑ i,∫ ω,(X ω i)^2 ∂μ)+6*S^(b₀+b₀+19802)*(R:ℝ)^(-(1:ℝ)/2))*E+
        (6*Real.exp 3)^2*(4*S^(b₀+b₀+26402)*(R:ℝ)^(-(1:ℝ)/2))) := by
  dsimp only
  intro hm₀ hcancel hflux
  let μ := environmentLaw dfix
  have hR₁ : 1≤(R:ℝ) := by exact_mod_cast hR
  have hR₀ : 0<(R:ℝ) := by linarith
  have hL₀ : 0<L := by linarith
  have hν₀ : 0<ν := by linarith
  have hs₀ : 0<s := by linarith
  let a₀ := fun i : Axis=>if (i:ℕ)<dfix then s else ν
  let KR := fun j=>ballComplCutoff (T:=2*Real.pi) (fun k=>zero_lt_one.trans_le (hσ j k)) (inv_pos.mpr hR₀)
  let KL := fun j=>ballComplCutoff (T:=2*Real.pi) (fun k=>zero_lt_one.trans_le (hσ j k)) (inv_pos.mpr hL₀)
  let m₀ : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (KR i) j
  let m₁ : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (KL i) j
  let κ := fun ω=>multiplierPlaquette m₀ ω
  let hν' : ∀ (x : Site 3) (i : Axis),0<(fun _ _=>ν) x i := fun _ _=>by linarith
  let B : Matrix Axis Axis ℝ := Matrix.of fun i j=>
    U.meanCoarseBil μ hU hν' κ (Pi.single i 1,0) (Pi.single j 1,0)
  let D := Matrix.diagonal fun i=>(Real.sqrt (a₀ i))⁻¹
  let δ := (D*B*D-1).trace
  let Z := fun (ω : Environment dfix) k=>lineField dfix (a k) ω
  let X := fun ω i=>eval (Z ω) (p i)
  let u := fun ω=>U.minimisingPotential hU hν' (κ ω)
    (datumEquiv 3 (Box.normalizationWeight a₀*X ω))
  let E := 20*δ/ν+(30+2688*(2/c)*(3*(2/c)+3*(2/c)^2+884736*(2/c)*(2+Real.pi^2)))/s
  let F := fun ω=>ν⁻¹*‖U.gradientProjection (U.weightedEdgeRestrict
    (U.streamOp (multiplierPlaquette (m₁-m₀) ω) (grad (u ω))))‖^2
  let p₀ : Axis⊕Axis→Axis→ℝ := fun l i=>if l=Sum.inl i then 1/3 else 0
  let q₀ : Axis⊕Axis→Axis→ℝ := fun l i=>if l=Sum.inr i then 1/3 else 0
  let p' := fun i=>C (3:ℝ)*p i
  have hc' : ∑ l,((∑ i,p₀ l i^2)+(∑ i,q₀ l i^2))≤1 := by
    have hp₀ (i : Axis) : ∑ l,p₀ l i^2=(1/3:ℝ)^2 := by
      rw [sum_eq_single (Sum.inl i)]
      · simp [p₀]
      · intro l _ hl
        simp [p₀,hl]
      · simp
    have hq₀ (i : Axis) : ∑ l,q₀ l i^2=(1/3:ℝ)^2 := by
      rw [sum_eq_single (Sum.inr i)]
      · simp [q₀]
      · intro l _ hl
        simp [q₀,hl]
      · simp
    rw [sum_add_distrib,sum_comm (f:=fun l i=>p₀ l i^2),sum_comm (f:=fun l i=>q₀ l i^2)]
    simp only [hp₀,hq₀,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    norm_num
  have hd (i : Axis⊕Axis) : (p' i).totalDegree≤2 := by
    simpa only [p',totalDegree_C,zero_add] using (totalDegree_mul (C (3:ℝ)) (p i)).trans (by simpa using hp i)
  have hcoef (i : Axis⊕Axis) : coeffAbsSum (p' i)≤S^(b₀+1) := by
    change coeffAbsSum (C (3:ℝ)*p i)≤S^(b₀+1)
    rw [coeffAbsSum_C_mul,abs_of_nonneg (by norm_num : 0≤(3:ℝ)),pow_succ]
    calc
      _ ≤ 3*S^b₀ := mul_le_mul_of_nonneg_left (hcoeff i) (by norm_num)
      _ ≤ _ := by rw [mul_comm 3]; gcongr; linarith
  have ha₀ (i : Axis) : 1≤a₀ i ∧ a₀ i≤S := by dsimp [a₀]; split <;> constructor <;> linarith
  have h := integral_band_stream_projection_le e U hU σ (fun j k=>zero_lt_one.trans_le (hσ j k))
    (show 1≤ν by linarith) hV a₀ a hA₂ hη hA (R:ℝ) L A S hR₁ hRL
    (fun j=>by rw [hsize]) hA₀ hηR hηmin hS (hνs.trans hsS) hVS hAS ha₀ p₀ q₀ hc' p' (b₀+1) hd hcoef hm₀ hcancel
  dsimp only at h
  let u₀ := fun (ω : Environment dfix) l x=>(U.minimisingPotential hU hν' (κ ω)
    (normalizedBasisP a₀ l) : Site 3→ℝ) x/(R:ℝ)
  let W := fun (x : ↥U.vertices)=>U.vertexWeight x.val/(U.volume:ℝ)
  let T := ∫ ω,∑ x:↥U.vertices,W x*(∑ l,(u₀ ω l x.val)^2) ∂μ
  have hdatum (ω : Environment dfix) :
      (∑ i,eval (Z ω) (p' i) • normalizedBasisP a₀ i)=datumEquiv 3 (Box.normalizationWeight a₀*X ω) := by
    simp only [p',map_mul,eval_C]
    exact sum_normalizedBasisP a₀ (X ω)
  change Integrable (fun ω=>ν⁻¹*‖U.gradientProjection (U.weightedEdgeRestrict
      (U.streamOp (multiplierPlaquette (m₁-m₀) ω)
        (grad (U.minimisingPotential hU hν' (κ ω) (∑ i,eval (Z ω) (p' i) • normalizedBasisP a₀ i)))))‖^2) μ ∧
    (∫ ω,ν⁻¹*‖U.gradientProjection (U.weightedEdgeRestrict
      (U.streamOp (multiplierPlaquette (m₁-m₀) ω)
        (grad (U.minimisingPotential hU hν' (κ ω) (∑ i,eval (Z ω) (p' i) • normalizedBasisP a₀ i)))))‖^2 ∂μ)≤
      4*(Fintype.card (OrientedAxis dfix):ℝ)/ν*
      (405*(Real.exp 3)^2*((∑ i,∫ ω,(eval (Z ω) (p' i))^2 ∂μ)+
        (Fintype.card (Axis⊕Axis):ℝ)*S^(b₀+1+(b₀+1)+19800)*(R:ℝ)^(-(1:ℝ)/2))*T+
        ((Fintype.card (Axis⊕Axis):ℝ)*Real.exp 3)^2*(4*S^(b₀+1+(b₀+1)+26400)*(R:ℝ)^(-(1:ℝ)/2))) at h
  simp_rw [hdatum] at h
  have hX (i : Axis⊕Axis) : (∫ ω,(eval (Z ω) (p' i))^2 ∂μ)=9*(∫ ω,(X ω i)^2 ∂μ) := by
    have he : ∀ ω,(eval (Z ω) (p' i))^2=9*(X ω i)^2 := by
      intro ω
      simp only [p',map_mul,eval_C,X]
      ring
    simp_rw [he,integral_const_mul]
  simp_rw [hX,←Finset.mul_sum,show b₀+1+(b₀+1)+19800=b₀+b₀+19802 by omega,
    show b₀+1+(b₀+1)+26400=b₀+b₀+26402 by omega] at h
  simp only [Fintype.card_sum,Fintype.card_fin,Nat.reduceAdd,Nat.cast_ofNat] at h
  obtain ⟨hδ,hT⟩ := integral_normalizedBasisP_potential_sum_le U R hR hsize hU σ hc hσ hs hν hνs hrange hflux
  change 0≤δ at hδ
  change T≤E at hT
  refine ⟨hδ,h.1,h.2.trans ?_⟩
  have hcard : (Fintype.card (OrientedAxis dfix):ℝ)≤3 := by
    exact_mod_cast (Fintype.card_subtype_le (fun i : Axis=>(i:ℕ)<dfix))
  have hT₀ : 0≤T := by
    apply integral_nonneg
    intro ω
    exact Finset.sum_nonneg fun x _=>mul_nonneg (div_nonneg (U.vertexWeight_pos x.val).le (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun _ _=>sq_nonneg _)
  have hX₀ : 0≤∑ i,∫ ω,(X ω i)^2 ∂μ := Finset.sum_nonneg fun _ _=>integral_nonneg fun _=>sq_nonneg _
  have hE₀ : 0≤E := hT₀.trans hT
  gcongr
  linarith only [hcard]
end OrientedLines
