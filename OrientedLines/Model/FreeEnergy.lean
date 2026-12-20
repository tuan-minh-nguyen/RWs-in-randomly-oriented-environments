module

public import OrientedLines.Model.StreamBandVariance

/-! # Free-direction energy bound in Section 4.1 -/

@[expose] public section

namespace OrientedLines.Discrete.Box
open scoped RealInnerProductSpace
variable {d : ℕ} (U : Box d)

theorem weightedEdgeExtend_mem_solZero_of_orthogonal (hU : 0<U.volume) (z : U.EdgeSpace)
    (hz : z∈(LinearMap.range (U.weightedEdgeRestrict.comp gradHom))ᗮ) :
    U.weightedEdgeExtend z∈U.solZero := by
  refine ⟨?_,?_⟩
  · intro x i hx
    simp [weightedEdgeExtend,hx]
  · intro f
    rw [← U.inner_weightedEdgeRestrict,U.weightedEdgeRestrict_weightedEdgeExtend hU,real_inner_comm]
    exact (Submodule.mem_orthogonal _ _).mp hz _ ⟨f,rfl⟩

/-- The solenoidal component of the constant-field stream is an admissible trial flux. -/
theorem coarseForm_le_gradientProjection (hsize : ∀ i,0<U.size i)
    {ν : ℝ} (hν : 0<ν) (κ : Site d → Fin d → Fin d → ℝ) (p : Fin d → ℝ) :
    U.coarseForm (fun _ _=>ν) κ p 0 ≤ ν*(∑ i,p i^2)+
      ν⁻¹*‖U.gradientProjection (U.weightedEdgeRestrict (U.streamOp κ (constField p)))‖^2 := by
  have hU := U.volume_pos_iff.mpr hsize
  let V := U.streamOp κ (constField p)
  let z := U.weightedEdgeRestrict V
  let g := U.weightedEdgeExtend (z-U.gradientProjection z)
  have hg : g∈U.solZero := U.weightedEdgeExtend_mem_solZero_of_orthogonal hU _
    (Submodule.sub_starProjection_mem_orthogonal _)
  have hadm : U.IsAdmissible p 0 (constField p,g) := by
    refine ⟨?_,?_⟩
    · simpa only [Prod.fst,sub_self] using U.potZero.zero_mem
    · simpa only [Prod.snd,show constField (0:Fin d→ℝ)=0 from rfl,sub_zero] using hg
  refine (U.minEnergy_le (fun _ _=>hν.le) κ hadm).trans_eq ?_
  rw [U.energy_eq]
  change U.edgeInner (constField p) (mulHom (fun _ _=>ν) (constField p))+
    U.edgeInner (g-V) (mulHom (fun _ _=>ν⁻¹) (g-V))=_
  rw [U.edgeInner_mulHom_const,U.edgeInner_constField_self hsize,U.edgeInner_mulHom_const,
    ← U.norm_sq_weightedEdgeRestrict, map_sub]
  have he : U.weightedEdgeRestrict g=z-U.gradientProjection z :=
    U.weightedEdgeRestrict_weightedEdgeExtend hU _
  rw [he]
  change _+ν⁻¹*‖z-U.gradientProjection z-z‖^2=_ 
  rw [show z-U.gradientProjection z-z= -U.gradientProjection z by abel,norm_neg]

theorem coarseForm_const_lower (hsize : ∀ i,0<U.size i) {ν : ℝ} (hν : 0<ν)
    (κ : Site d → Fin d → Fin d → ℝ) (p q : Fin d → ℝ) :
    ν*(∑ i,p i^2)≤U.coarseForm (fun _ _=>ν) κ p q := by
  have hU := U.volume_pos_iff.mpr hsize
  let z := U.minimiser hU (fun _ _=>hν) κ (p,q)
  have hadm := U.isAdmissible_minimiser hU (fun _ _=>hν) κ (p,q)
  change U.IsAdmissible p q z at hadm
  have hmean (i : Fin d) := (U.edgeMean_of_isAdmissible hsize hadm i).1
  have hinner : U.edgeInner z.1 (constField p)=∑ i,p i^2 := by
    rw [U.edgeInner_constField]
    apply Finset.sum_congr rfl
    intro i _
    rw [hmean]
    ring
  have hnn := U.edgeInner_self_nonneg (z.1-constField p)
  rw [U.edgeInner_sub_left,U.edgeInner_sub_right,U.edgeInner_sub_right,
    U.edgeInner_comm (constField p) z.1,hinner,U.edgeInner_constField_self hsize] at hnn
  have hmin : U.coarseForm (fun _ _=>ν) κ p q=U.energy (fun _ _=>ν) κ z :=
    U.coarseForm_eq_of_isMin (fun _ _=>hν.le) hadm (fun _ hz=>U.energy_minimiser_le hU (fun _ _=>hν) κ (p,q) hz)
  rw [hmin,U.energy_eq]
  change _ ≤ U.edgeInner z.1 (mulHom (fun _ _=>ν) z.1)+
    U.edgeInner (z.2-U.streamOp κ z.1) (mulHom (fun _ _=>ν⁻¹) (z.2-U.streamOp κ z.1))
  rw [U.edgeInner_mulHom_const,U.edgeInner_mulHom_const]
  have h2 := U.edgeInner_self_nonneg (z.2-U.streamOp κ z.1)
  nlinarith [mul_nonneg (inv_nonneg.mpr hν.le) h2,
    mul_nonneg hν.le (show 0≤U.edgeInner z.1 z.1-∑ i,p i^2 by linarith)]

end OrientedLines.Discrete.Box

namespace OrientedLines
open MeasureTheory Filter Finset Discrete Analysis
open scoped ENNReal NNReal
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
local notation "μ" => environmentLaw 2

/-- The free-direction part of the boundary estimate, before the variational trial. -/
theorem exists_freeStream_projection_constant :
    ∃ C : ℝ, 0≤C ∧ ∀ (U : Box 3) (n N : ℕ), (∀ i,U.size i=n) → 2^N≤n →
      ∀ (s ν : ℝ) (hν : 0<ν) (hνs : ν≤s),
      let hs : 0<s := hν.trans_le hνs
      let m := dyadicStreamCutoff (lineStreamDiagonal 2 s ν) (lineStreamDiagonal_pos hs hν) N
      let p : Axis → ℝ := Pi.single 2 (Real.sqrt ν)⁻¹
      (∫ ω,‖U.gradientProjection (U.weightedEdgeRestrict
        (U.streamOp (multiplierPlaquette m ω) (constField p)))‖^2 ∂μ)≤
        C*(Real.sqrt (s*ν))⁻¹ := by
  obtain ⟨C₀,hC₀,hproj⟩ := exists_dyadicStreamFree_projection_constant (dfix:=2)
  let K := 4*Real.pi*Real.log 5
  have hK : 0≤K := by dsimp [K]; positivity
  refine ⟨(C₀*(2+Real.sqrt 2))^2*K,by positivity,?_⟩
  intro U n N hn hN s ν hν hνs
  dsimp only
  let hs := hν.trans_le hνs
  let σ := lineStreamDiagonal 2 s ν
  let hσ := lineStreamDiagonal_pos (dfix:=2) hs hν
  let p : Axis → ℝ := Pi.single 2 (Real.sqrt ν)⁻¹
  have hp (i : Axis) (hi : (i:ℕ)<2) : p i=0 := by
    have hi' : i≠2 := by intro he; subst i; norm_num at hi
    simp [p,hi']
  have hn₀ : 0<n := (pow_pos (by decide : 0<(2:ℕ)) N).trans_le hN
  have h := hproj U n hn hn₀ σ hσ N p hp
  have hp_eq : p=(fun i : Axis=> (Pi.single 2 (1:ℝ) : Axis→ℝ) i/Real.sqrt (if (i:ℕ)<2 then s else ν)) := by
    funext i
    fin_cases i <;> simp [p]
  have hvar (b : ℕ) (_ : b∈range (N+1)) : streamBandVariance (dyadicStreamBand σ hσ b) p≤K*(Real.sqrt (s*ν))⁻¹ := by
    rw [hp_eq]
    have hh := streamBandVariance_dyadic_two_le hs hν hνs b (Pi.single 2 (1:ℝ))
    simpa [σ,K,Fin.sum_univ_three,Pi.single_apply] using hh
  have hsum := sum_sqrt_dyadic_variance_le N hN _ _ hvar
  have hroot := h.trans (mul_le_mul_of_nonneg_left hsum hC₀)
  let E := ∫ ω,‖U.gradientProjection (U.weightedEdgeRestrict
      (U.streamOp (multiplierPlaquette (dyadicStreamCutoff σ hσ N) ω) (constField p)))‖^2 ∂μ
  have hE : 0≤E := integral_nonneg fun _=>sq_nonneg _
  have hh := pow_le_pow_left₀ (Real.sqrt_nonneg E) hroot 2
  rw [Real.sq_sqrt hE] at hh
  change E≤_
  change E≤(C₀*((2+Real.sqrt 2)*Real.sqrt (K*(Real.sqrt (s*ν))⁻¹)))^2 at hh
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity : 0≤K*(Real.sqrt (s*ν))⁻¹)] at hh
  exact hh.trans_eq (by ring)

/-- The two-sided free-direction bound of Section 4.1, for the expected cell energy. -/
theorem exists_freeDirection_energy_constant :
    ∃ C : ℝ, 0≤C ∧ ∀ (U : Box 3) (n N : ℕ), (∀ i,U.size i=n) → 2^N≤n →
      ∀ (s ν : ℝ) (hν : 0<ν) (hνs : ν≤s),
      let hs : 0<s := hν.trans_le hνs
      let m := dyadicStreamCutoff (lineStreamDiagonal 2 s ν) (lineStreamDiagonal_pos hs hν) N
      let p : Axis → ℝ := Pi.single 2 (Real.sqrt ν)⁻¹
      let E := ∫ ω,U.coarseForm (fun _ _=>ν) (multiplierPlaquette m ω) p 0 ∂μ
      0≤E-1 ∧ E-1≤C*(Real.sqrt (s*ν))⁻¹*ν⁻¹ := by
  obtain ⟨C,hC,hproj⟩ := exists_freeStream_projection_constant
  refine ⟨C,hC,?_⟩
  intro U n N hn hN s ν hν hνs
  dsimp only
  let hs := hν.trans_le hνs
  let σ := lineStreamDiagonal 2 s ν
  let hσ := lineStreamDiagonal_pos (dfix:=2) hs hν
  let m := dyadicStreamCutoff σ hσ N
  let p : Axis → ℝ := Pi.single 2 (Real.sqrt ν)⁻¹
  have hn₀ : 0<n := (pow_pos (by decide : 0<(2:ℕ)) N).trans_le hN
  have hsize i : 0<U.size i := by rw [hn]; exact hn₀
  have hp : ν*∑ i,p i^2=1 := by
    simp [p,Fin.sum_univ_three,show (0:Axis)≠2 by decide,show (1:Axis)≠2 by decide,Real.sq_sqrt hν.le,hν.ne']
  have hκm (x : Site 3) (i j : Axis) : Measurable fun ω=>multiplierPlaquette m ω x i j :=
    measurable_cutoff_plaquette σ (fun a=>ballComplCutoff (hσ a) (show 0<(2:ℝ)⁻¹^N by positivity)) x i j
  have hE := U.integrable_coarseForm (fun _ _=>hν.le) hκm (memLp_multiplierPlaquette m) (p,0)
  have hI := (memLp_two_iff_integrable_sq_norm (memLp_projectedMultiplierStream U m p).1).mp (memLp_projectedMultiplierStream U m p)
  let f := fun ω=>U.coarseForm (fun _ _=>ν) (multiplierPlaquette m ω) p 0
  let g := fun ω=>‖U.gradientProjection (U.weightedEdgeRestrict
        (U.streamOp (multiplierPlaquette m ω) (constField p)))‖^2
  have hlo : ∀ ω,1≤f ω := by
    intro ω
    rw [← hp]
    exact U.coarseForm_const_lower hsize hν _ p 0
  have hhi : ∀ ω,f ω≤1+ν⁻¹*g ω := by
    intro ω
    rw [← hp]
    exact U.coarseForm_le_gradientProjection hsize hν _ p
  have hlo' : (1:ℝ)≤∫ ω,f ω ∂μ := by
    simpa using integral_mono (integrable_const (1:ℝ)) hE hlo
  have hhi' := integral_mono hE ((integrable_const (1:ℝ)).add (hI.const_mul ν⁻¹)) hhi
  change (∫ ω,f ω ∂μ)≤∫ ω,1+ν⁻¹*g ω ∂μ at hhi'
  rw [integral_add (integrable_const _) (hI.const_mul _),integral_const_mul,integral_const,probReal_univ,one_smul] at hhi'
  have hg := hproj U n N hn hN s ν hν hνs
  change (∫ ω,g ω ∂μ)≤C*(Real.sqrt (s*ν))⁻¹ at hg
  change 0≤(∫ ω,f ω ∂μ)-1 ∧ (∫ ω,f ω ∂μ)-1≤_
  constructor
  · linarith
  · have h := mul_le_mul_of_nonneg_left hg (inv_nonneg.mpr hν.le)
    linarith

end OrientedLines
