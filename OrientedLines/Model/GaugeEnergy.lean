module

public import OrientedLines.Model.FreeEnergy
public import OrientedLines.Model.GaugeVariance
public import OrientedLines.Discrete.CellSymmetry
public import OrientedLines.Analysis.GaugeChange
public import Mathlib.Analysis.InnerProductSpace.Rayleigh
public import Mathlib.Analysis.Matrix.Hermitian

/-! # Changes of the normalized expected energy matrix in Section 4.1 -/

@[expose] public section

namespace OrientedLines.Discrete.Box
open scoped RealInnerProductSpace
variable {d : ℕ} (U : Box d)

/-- The change of stream acts on every zero-boundary gradient as a solenoidal field,
when the two plaquette fields have the same curl. -/
theorem streamDiff_mem_solZero_of_same_curl
    {κ κ' : Site d → Fin d → Fin d → ℝ}
    (hκ : ∀ x i j, κ x i j = -κ x j i)
    (hκ' : ∀ x i j, κ' x i j = -κ' x j i)
    {v : Site d → Fin d → ℝ} (hv : ∀ x i, v (x+unit i) i = v x i)
    (hc : ∀ x i, (∑ j, (κ x i j - κ (x-unit j) i j)) = -4*v x i)
    (hc' : ∀ x i, (∑ j, (κ' x i j - κ' (x-unit j) i j)) = -4*v x i)
    (F : Site d→Fin d→ℝ) (hF : F∈U.potZero) : U.streamDiff κ κ' F∈U.solZero := by
  refine U.streamDiff_mem_solZero_of_adjDiv ?_ hF
  intro f x hx
  have h := U.adjDiv_alpha_interior hx κ hκ v hv hc 0 f
  have h' := U.adjDiv_alpha_interior hx κ' hκ' v hv hc' 0 f
  simp only [zero_smul,zero_add,zero_div,zero_mul] at h h'
  linarith

theorem sqrt_coarseForm_le_add_projection (hU : 0<U.volume) {ν : ℝ} (hν : 0<ν)
    (κ κ' : Site d→Fin d→Fin d→ℝ) (p q : Fin d→ℝ)
    (hdiff : ∀ F∈U.potZero,U.streamDiff κ κ' F∈U.solZero) :
    Real.sqrt (U.coarseForm (fun _ _=>ν) κ' p q)≤
      Real.sqrt (U.coarseForm (fun _ _=>ν) κ p q)+
      (Real.sqrt ν)⁻¹*‖U.gradientProjection (U.weightedEdgeRestrict (U.streamDiff κ κ' (constField p)))‖ := by
  let z := U.minimiser hU (fun _ _=>hν) κ (p,q)
  have hz : U.IsAdmissible p q z := U.isAdmissible_minimiser hU (fun _ _=>hν) κ (p,q)
  let v := U.weightedEdgeRestrict (U.streamDiff κ κ' (constField p))
  let g := U.weightedEdgeExtend (v-U.gradientProjection v)
  have hg : g∈U.solZero := U.weightedEdgeExtend_mem_solZero_of_orthogonal hU _
    (Submodule.sub_starProjection_mem_orthogonal _)
  let w : EdgePair d := (z.1,z.2+U.streamDiff κ κ' (z.1-constField p)+g)
  have hw : U.IsAdmissible p q w := by
    refine ⟨hz.1,?_⟩
    change z.2+U.streamDiff κ κ' (z.1-constField p)+g-constField q∈U.solZero
    rw [show z.2+U.streamDiff κ κ' (z.1-constField p)+g-constField q=
      (z.2-constField q)+U.streamDiff κ κ' (z.1-constField p)+g by abel]
    exact U.solZero.add_mem (U.solZero.add_mem hz.2 (hdiff _ hz.1)) hg
  have hmin : U.coarseForm (fun _ _=>ν) κ p q=U.energy (fun _ _=>ν) κ z :=
    U.coarseForm_eq_of_isMin (fun _ _=>hν.le) hz
      (fun _ h=>U.energy_minimiser_le hU (fun _ _=>hν) κ (p,q) h)
  have hEq : U.weightedEdgeRestrict (w.2-U.streamOp κ' w.1) =
      U.weightedEdgeRestrict (z.2-U.streamOp κ z.1)-U.gradientProjection v := by
    change U.weightedEdgeRestrict (z.2+U.streamDiff κ κ' (z.1-constField p)+g-U.streamOp κ' z.1)=_
    rw [map_sub,map_add,map_add,map_sub,U.streamDiff_apply,U.weightedEdgeRestrict_weightedEdgeExtend hU,
      map_sub,map_sub]
    dsimp only [v]
    rw [U.streamDiff_apply,map_sub]
    simp only [map_sub]
    abel
  let Z := (1+U.responseCoefficient ν κ) (U.responseRestrict ν z)
  let W := (1+U.responseCoefficient ν κ') (U.responseRestrict ν w)
  let H : U.ResponseSpace := WithLp.toLp 2 (0,(Real.sqrt ν)⁻¹ • U.gradientProjection v)
  have hWH : W=Z-H := by
    dsimp only [W,Z,H]
    rw [U.responseTransform_apply hU hν,U.responseTransform_apply hU hν,hEq,smul_sub]
    apply WithLp.ofLp_injective 2
    change (_,_) = (_,_)
    exact Prod.ext (by simp [w]) rfl
  have hnormH : ‖H‖=(Real.sqrt ν)⁻¹*‖U.gradientProjection v‖ := by
    dsimp only [H]
    rw [WithLp.prod_norm_eq_of_L2]
    simp [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg ν),Real.sqrt_sq (show 0≤(Real.sqrt ν)⁻¹*‖U.gradientProjection v‖ by positivity)]
  calc
    _ ≤ Real.sqrt (U.energy (fun _ _=>ν) κ' w) :=
      Real.sqrt_le_sqrt (U.minEnergy_le (fun _ _=>hν.le) κ' hw)
    _ = ‖W‖ := by rw [← U.norm_sq_responseTransform hU hν,Real.sqrt_sq (norm_nonneg _)]
    _ ≤ ‖Z‖+‖H‖ := by rw [hWH]; exact norm_sub_le _ _
    _ = _ := by rw [hnormH,hmin,← U.norm_sq_responseTransform hU hν,Real.sqrt_sq (norm_nonneg _)]

theorem abs_sqrt_coarseForm_sub_le_projection (hU : 0<U.volume) {ν : ℝ} (hν : 0<ν)
    (κ κ' : Site d→Fin d→Fin d→ℝ) (p q : Fin d→ℝ)
    (hdiff : ∀ F∈U.potZero,U.streamDiff κ κ' F∈U.solZero) :
    |Real.sqrt (U.coarseForm (fun _ _=>ν) κ' p q)-
      Real.sqrt (U.coarseForm (fun _ _=>ν) κ p q)|≤
      (Real.sqrt ν)⁻¹*‖U.gradientProjection (U.weightedEdgeRestrict (U.streamDiff κ κ' (constField p)))‖ := by
  have hs : ∀ F,U.streamDiff κ' κ F= -U.streamDiff κ κ' F := by
    intro F
    simp only [streamDiff_apply,neg_sub]
  have hdiff' : ∀ F∈U.potZero,U.streamDiff κ' κ F∈U.solZero := by
    intro F hF
    rw [hs]
    exact U.solZero.neg_mem (hdiff F hF)
  have h₁ := U.sqrt_coarseForm_le_add_projection hU hν κ κ' p q hdiff
  have h₂ := U.sqrt_coarseForm_le_add_projection hU hν κ' κ p q hdiff'
  rw [hs,map_neg,map_neg,norm_neg] at h₂
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end OrientedLines.Discrete.Box

namespace OrientedLines.Analysis
open MeasureTheory Filter
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem memLp_sqrt_of_integrable {f : Ω→ℝ} (hf : Integrable f μ) (hn : ∀ᵐ ω ∂μ,0≤f ω) :
    MemLp (fun ω=>Real.sqrt (f ω)) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm (Real.continuous_sqrt.comp_aestronglyMeasurable hf.aestronglyMeasurable)).2
  apply hf.congr
  filter_upwards [hn] with ω hω
  simp [Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt hω]

theorem norm_sq_toLp_sqrt {f : Ω→ℝ} (hf : Integrable f μ) (hn : ∀ᵐ ω ∂μ,0≤f ω) :
    ‖(memLp_sqrt_of_integrable hf hn).toLp _‖^2=∫ ω,f ω ∂μ := by
  rw [l2_norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [(memLp_sqrt_of_integrable hf hn).coeFn_toLp,hn] with ω h₁ h₂
  rw [h₁,Real.norm_eq_abs,abs_of_nonneg (Real.sqrt_nonneg _),Real.sq_sqrt h₂]

/-- The root of the expected energy changes by at most the L² norm of the pointwise error. -/
theorem abs_sqrt_integral_sub_le_of_ae {f g k : Ω→ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) (hk : MemLp k 2 μ)
    (hfn : ∀ᵐ ω ∂μ,0≤f ω) (hgn : ∀ᵐ ω ∂μ,0≤g ω)
    (h : ∀ᵐ ω ∂μ, |Real.sqrt (f ω)-Real.sqrt (g ω)|≤k ω) :
    |Real.sqrt (∫ ω,f ω ∂μ)-Real.sqrt (∫ ω,g ω ∂μ)|≤
      Real.sqrt (∫ ω,(k ω)^2 ∂μ) := by
  let F := (memLp_sqrt_of_integrable hf hfn).toLp _
  let G := (memLp_sqrt_of_integrable hg hgn).toLp _
  let K := hk.toLp k
  have hF : ‖F‖=Real.sqrt (∫ ω,f ω ∂μ) := by
    rw [← norm_sq_toLp_sqrt hf hfn,Real.sqrt_sq (norm_nonneg _)]
  have hG : ‖G‖=Real.sqrt (∫ ω,g ω ∂μ) := by
    rw [← norm_sq_toLp_sqrt hg hgn,Real.sqrt_sq (norm_nonneg _)]
  have hK : ‖K‖^2=∫ ω,(k ω)^2 ∂μ := by
    rw [l2_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [hk.coeFn_toLp] with ω hω
    rw [hω,Real.norm_eq_abs,sq_abs]
  rw [← hF,← hG,← hK,Real.sqrt_sq (norm_nonneg _)]
  refine (abs_norm_sub_norm_le F G).trans (Lp.norm_le_norm_of_ae_le ?_)
  filter_upwards [Lp.coeFn_sub F G,(memLp_sqrt_of_integrable hf hfn).coeFn_toLp,
    (memLp_sqrt_of_integrable hg hgn).coeFn_toLp,hk.coeFn_toLp,h] with ω h₁ h₂ h₃ h₄ h₅
  change F ω=Real.sqrt (f ω) at h₂
  change G ω=Real.sqrt (g ω) at h₃
  change K ω=k ω at h₄
  rw [h₁,Pi.sub_apply,h₂,h₃,h₄,Real.norm_eq_abs,Real.norm_eq_abs]
  exact h₅.trans (le_abs_self _)

end OrientedLines.Analysis

namespace OrientedLines
open MeasureTheory Filter Finset Discrete Analysis
open scoped ENNReal NNReal Matrix
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem ae_streamDiff_cutoff_mem_solZero {dfix : ℕ} (U : Box 3)
    (σ τ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    (K : ∀ i,Cutoff (σ i) (2*Real.pi)) (K' : ∀ i,Cutoff (τ i) (2*Real.pi))
    (hset : ∀ i,(K i).set=(K' i).set) :
    ∀ᵐ ω ∂environmentLaw dfix,∀ F∈U.potZero,U.streamDiff
      (multiplierPlaquette (fun i j=>cutLp (K i) j) ω)
      (multiplierPlaquette (fun i j=>cutLp (K' i) j) ω) F∈U.solZero := by
  filter_upwards [ae_cutoff_stream_curl σ K,ae_cutoff_stream_curl τ K'] with ω h₁ h₂
  obtain ⟨hκ,hv,hc⟩ := h₁
  obtain ⟨hκ',hv',hc'⟩ := h₂
  intro F hF
  exact U.streamDiff_mem_solZero_of_same_curl hκ hκ' hv hc
    (fun x i=>by rw [cutoffFineDrift_eq_of_cutoff_set_eq σ τ K K' hset i]; exact hc' x i) F hF

theorem ae_streamDiff_multiplierPlaquette {dfix : ℕ} (U : Box 3)
    (m m' : StreamMultipliers dfix (2*Real.pi)) (p : Axis→ℝ) :
    ∀ᵐ ω ∂environmentLaw dfix,
      U.streamDiff (multiplierPlaquette m ω) (multiplierPlaquette m' ω) (constField p)=
      U.streamOp (multiplierPlaquette (m'-m) ω) (constField p) := by
  filter_upwards [ae_multiplierPlaquette_sub m' m] with ω hω
  rw [hω,U.streamDiff_apply]
  have h := U.streamOp_add_coeff (multiplierPlaquette m' ω-multiplierPlaquette m ω)
    (multiplierPlaquette m ω) (constField p)
  rw [sub_add_cancel] at h
  abel_nf at h ⊢
  rw [h]
  abel

theorem abs_sqrt_expected_coarseForm_cutoff_change_le {dfix : ℕ} (U : Box 3)
    (hU : 0<U.volume) {ν : ℝ} (hν : 0<ν)
    (σ τ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    (K : ∀ i,Cutoff (σ i) (2*Real.pi)) (K' : ∀ i,Cutoff (τ i) (2*Real.pi))
    (hset : ∀ i,(K i).set=(K' i).set) (p q : Axis→ℝ) :
    let m : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (K i) j
    let m' : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (K' i) j
    |Real.sqrt (∫ ω,U.coarseForm (fun _ _=>ν) (multiplierPlaquette m' ω) p q ∂environmentLaw dfix)-
      Real.sqrt (∫ ω,U.coarseForm (fun _ _=>ν) (multiplierPlaquette m ω) p q ∂environmentLaw dfix)|≤
    Real.sqrt (ν⁻¹*(∫ ω,‖U.gradientProjection (U.weightedEdgeRestrict
      (U.streamOp (multiplierPlaquette (m'-m) ω) (constField p)))‖^2 ∂environmentLaw dfix)) := by
  dsimp only
  let m : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (K i) j
  let m' : StreamMultipliers dfix (2*Real.pi) := fun i j=>cutLp (K' i) j
  let f := fun ω=>U.coarseForm (fun _ _=>ν) (multiplierPlaquette m' ω) p q
  let g := fun ω=>U.coarseForm (fun _ _=>ν) (multiplierPlaquette m ω) p q
  let k := fun ω=>(Real.sqrt ν)⁻¹*‖U.gradientProjection (U.weightedEdgeRestrict
    (U.streamOp (multiplierPlaquette (m'-m) ω) (constField p)))‖
  have hf : Integrable f (environmentLaw dfix) :=
    U.integrable_coarseForm (fun _ _=>hν.le) (measurable_cutoff_plaquette τ K') (memLp_multiplierPlaquette m') (p,q)
  have hg : Integrable g (environmentLaw dfix) :=
    U.integrable_coarseForm (fun _ _=>hν.le) (measurable_cutoff_plaquette σ K) (memLp_multiplierPlaquette m) (p,q)
  have hk : MemLp k 2 (environmentLaw dfix) := (memLp_projectedMultiplierStream U (m'-m) p).norm.const_mul _
  have hfn : ∀ᵐ ω ∂environmentLaw dfix,0≤f ω := Eventually.of_forall fun ω=>U.coarseForm_nonneg (fun _ _=>hν.le) _ p q
  have hgn : ∀ᵐ ω ∂environmentLaw dfix,0≤g ω := Eventually.of_forall fun ω=>U.coarseForm_nonneg (fun _ _=>hν.le) _ p q
  have h : ∀ᵐ ω ∂environmentLaw dfix,|Real.sqrt (f ω)-Real.sqrt (g ω)|≤k ω := by
    filter_upwards [ae_streamDiff_cutoff_mem_solZero U σ τ K K' hset,ae_streamDiff_multiplierPlaquette U m m' p] with ω h₁ h₂
    have hh := U.abs_sqrt_coarseForm_sub_le_projection hU hν
      (multiplierPlaquette m ω) (multiplierPlaquette m' ω) p q h₁
    rw [h₂] at hh
    exact hh
  have hroot := abs_sqrt_integral_sub_le_of_ae hf hg hk hfn hgn h
  refine hroot.trans_eq ?_
  congr 1
  rw [← integral_const_mul]
  apply integral_congr_ae
  exact Eventually.of_forall fun ω=>by dsimp [k]; rw [mul_pow,inv_pow,Real.sq_sqrt hν.le]

/-- The square-root comparison of expected energies under a change of Fourier parameter. -/
theorem exists_gauge_energy_root_constant :
    ∃ C : ℝ,0≤C ∧ ∀ (U : Box 3) (n N : ℕ), (∀ i,U.size i=n) → 2^N≤n →
      ∀ (s t ν : ℝ) (hs : 0<s) (ht : 0<t) (hν : 0<ν), ν≤s → 1/2≤t/s → t/s≤2 →
      ∀ p q : Axis→ℝ,
      let m := dyadicStreamCutoff (lineStreamDiagonal 2 s ν) (lineStreamDiagonal_pos hs hν) N
      let m' := dyadicStreamCutoff (lineStreamDiagonal 2 t ν) (lineStreamDiagonal_pos ht hν) N
      let p₀ := fun i : Axis=>p i/Real.sqrt (if (i:ℕ)<2 then s else ν)
      |Real.sqrt (∫ ω,U.coarseForm (fun _ _=>ν) (multiplierPlaquette m' ω) p₀ q ∂environmentLaw 2)-
        Real.sqrt (∫ ω,U.coarseForm (fun _ _=>ν) (multiplierPlaquette m ω) p₀ q ∂environmentLaw 2)|≤
        C*|Real.log (t/s)| * Real.sqrt ((Real.sqrt (s*ν))⁻¹*ν⁻¹)*Real.sqrt (∑ i,p i^2) := by
  obtain ⟨C,hC,hproj⟩ := exists_gauge_projection_constant
  refine ⟨Real.sqrt C,Real.sqrt_nonneg _,?_⟩
  intro U n N hn hN s t ν hs ht hν hνs hlo hhi p q
  dsimp only
  let σ := lineStreamDiagonal 2 s ν
  let τ := lineStreamDiagonal 2 t ν
  let hσ := lineStreamDiagonal_pos (dfix:=2) hs hν
  let hτ := lineStreamDiagonal_pos (dfix:=2) ht hν
  let p₀ := fun i : Axis=>p i/Real.sqrt (if (i:ℕ)<2 then s else ν)
  have hn₀ : 0<n := (pow_pos (by decide : 0<(2:ℕ)) N).trans_le hN
  have hU : 0<U.volume := U.volume_pos_iff.mpr fun i=>by rw [hn]; exact hn₀
  let K := fun i=>ballComplCutoff (T:=2*Real.pi) (hσ i) (show 0<(2:ℝ)⁻¹^N by positivity)
  let K' := fun i=>ballComplCutoff (T:=2*Real.pi) (hτ i) (show 0<(2:ℝ)⁻¹^N by positivity)
  have hroot := abs_sqrt_expected_coarseForm_cutoff_change_le U hU hν σ τ K K' (fun i=>by simp [K,K']) p₀ q
  have hb := Real.sqrt_le_sqrt (hproj U n N hn hN s t ν hs ht hν hνs hlo hhi p)
  refine hroot.trans (hb.trans_eq ?_)
  rw [show C*|Real.log (t/s)|^2*(Real.sqrt (s*ν))⁻¹*ν⁻¹*(∑ i,p i^2)=
    C*(|Real.log (t/s)|^2*(((Real.sqrt (s*ν))⁻¹*ν⁻¹)*(∑ i,p i^2))) by ring,
    Real.sqrt_mul hC,Real.sqrt_mul (sq_nonneg _),Real.sqrt_mul (by positivity),Real.sqrt_sq (abs_nonneg _)]
  ring

end OrientedLines

namespace OrientedLines.Analysis
open Finset

theorem abs_log_le_one_of_half_le {x : ℝ} (hx : 0<x) (hlo : 1/2≤x) (hhi : x≤2) :
    |Real.log x|≤1 := by
  have h₁ := Real.log_le_sub_one_of_pos hx
  have h₂ := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
  rw [Real.log_inv] at h₂
  have hinv : x⁻¹≤2 := by rw [inv_eq_one_div,div_le_iff₀ hx]; linarith
  exact abs_le.mpr ⟨by linarith,by linarith⟩

theorem abs_sub_le_of_root_relative {X Y M c e N : ℝ}
    (hX : 0≤X) (hY : 0≤Y) (hM : 0≤M) (hc : 0≤c) (he : 0≤e) (he' : e≤1) (hN : 0≤N)
    (hub : Y≤M*N) (hroot : |Real.sqrt X-Real.sqrt Y|≤c*e*Real.sqrt N) :
    |X-Y|≤(2*Real.sqrt M*c+c^2)*e*N := by
  have h := abs_sub_le_of_abs_sqrt_sub_le hX hY (by positivity : 0≤c*e*Real.sqrt N) hub hroot
  have hsq : e^2≤e := by nlinarith
  rw [Real.sqrt_mul hM] at h
  calc
    _ ≤ 2* (Real.sqrt M*Real.sqrt N)*(c*e*Real.sqrt N)+(c*e*Real.sqrt N)^2 := h
    _ = (2*Real.sqrt M*c*e+c^2*e^2)*N := by
      rw [mul_pow,mul_pow,Real.sq_sqrt hN]
      calc
        _ = 2*Real.sqrt M*c*e*(Real.sqrt N*Real.sqrt N)+(c^2*e^2)*N := by ring
        _ = _ := by rw [Real.mul_self_sqrt hN]; ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_right _ hN
      nlinarith [mul_le_mul_of_nonneg_left hsq (sq_nonneg c)]

end OrientedLines.Analysis

namespace OrientedLines
open MeasureTheory Filter Finset Discrete Analysis
open scoped ENNReal NNReal Matrix
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

/-- The normalized quadratic-form version of the gauge-change matrix estimate. -/
theorem exists_gauge_energy_difference_constant (C₀ : ℝ) (hC₀ : 0≤C₀) :
    ∃ C : ℝ,0≤C ∧ ∀ (U : Box 3) (n N : ℕ), (∀ i,U.size i=n) → 2^N≤n →
      ∀ (s t ν : ℝ) (hs : 0<s) (ht : 0<t) (hν : 1≤ν), ν≤s → 1/2≤t/s → t/s≤2 →
      ∀ p q : Axis→ℝ,
      let hν₀ : 0<ν := zero_lt_one.trans_le hν
      let m := dyadicStreamCutoff (lineStreamDiagonal 2 s ν) (lineStreamDiagonal_pos hs hν₀) N
      let m' := dyadicStreamCutoff (lineStreamDiagonal 2 t ν) (lineStreamDiagonal_pos ht hν₀) N
      let p₀ := fun i : Axis=>p i/Real.sqrt (if (i:ℕ)<2 then s else ν)
      let q₀ := fun i : Axis=>q i*Real.sqrt (if (i:ℕ)<2 then s else ν)
      let Y := ∫ ω,U.coarseForm (fun _ _=>ν) (multiplierPlaquette m ω) p₀ q₀ ∂environmentLaw 2
      let X := ∫ ω,U.coarseForm (fun _ _=>ν) (multiplierPlaquette m' ω) p₀ q₀ ∂environmentLaw 2
      Y≤C₀*((∑ i,p i^2)+(∑ i,q i^2)) →
      |X-Y|≤C*|Real.log (t/s)| * Real.sqrt ((Real.sqrt (s*ν))⁻¹*ν⁻¹)*
        ((∑ i,p i^2)+(∑ i,q i^2)) := by
  obtain ⟨c,hc,hroot⟩ := exists_gauge_energy_root_constant
  refine ⟨2*Real.sqrt C₀*c+c^2,by positivity,?_⟩
  intro U n N hn hN s t ν hs ht hν hνs hlo hhi p q
  dsimp only
  intro hM
  let hν₀ : 0<ν := zero_lt_one.trans_le hν
  let σ := lineStreamDiagonal 2 s ν
  let τ := lineStreamDiagonal 2 t ν
  let hσ := lineStreamDiagonal_pos (dfix:=2) hs hν₀
  let hτ := lineStreamDiagonal_pos (dfix:=2) ht hν₀
  let p₀ := fun i : Axis=>p i/Real.sqrt (if (i:ℕ)<2 then s else ν)
  let q₀ := fun i : Axis=>q i*Real.sqrt (if (i:ℕ)<2 then s else ν)
  let Y := ∫ ω,U.coarseForm (fun _ _=>ν) (multiplierPlaquette (dyadicStreamCutoff σ hσ N) ω) p₀ q₀ ∂environmentLaw 2
  let X := ∫ ω,U.coarseForm (fun _ _=>ν) (multiplierPlaquette (dyadicStreamCutoff τ hτ N) ω) p₀ q₀ ∂environmentLaw 2
  let E := |Real.log (t/s)| * Real.sqrt ((Real.sqrt (s*ν))⁻¹*ν⁻¹)
  let Z := (∑ i,p i^2)+(∑ i,q i^2)
  have hY : 0≤Y := integral_nonneg fun _=>U.coarseForm_nonneg (fun _ _=>hν₀.le) _ p₀ q₀
  have hX : 0≤X := integral_nonneg fun _=>U.coarseForm_nonneg (fun _ _=>hν₀.le) _ p₀ q₀
  have hE : 0≤E := by dsimp [E]; positivity
  have hE' : E≤1 := by
    have hlog := abs_log_le_one_of_half_le (div_pos ht hs) hlo hhi
    have hs' : 1≤s := hν.trans hνs
    have hsn : 1≤s*ν := by nlinarith [mul_nonneg (sub_nonneg.mpr hs') (sub_nonneg.mpr hν)]
    have hsqrt : 1≤Real.sqrt (s*ν) := by simpa using Real.sqrt_le_sqrt hsn
    have hi₁ : (Real.sqrt (s*ν))⁻¹≤1 := inv_le_one_of_one_le₀ hsqrt
    have hi₂ : ν⁻¹≤1 := inv_le_one_of_one_le₀ hν
    have hh : (Real.sqrt (s*ν))⁻¹*ν⁻¹≤1 := mul_le_one₀ hi₁ (by positivity) hi₂
    have hh' : Real.sqrt ((Real.sqrt (s*ν))⁻¹*ν⁻¹)≤1 := by simpa using Real.sqrt_le_sqrt hh
    exact mul_le_one₀ hlog (Real.sqrt_nonneg _) hh'
  have hZ : 0≤Z := by dsimp [Z]; positivity
  have h := hroot U n N hn hN s t ν hs ht hν₀ hνs hlo hhi p q₀
  change |Real.sqrt X-Real.sqrt Y|≤_ at h
  have hh : |Real.sqrt X-Real.sqrt Y|≤c*E*Real.sqrt Z := by
    refine h.trans ?_
    rw [show c*|Real.log (t/s)| * Real.sqrt ((Real.sqrt (s*ν))⁻¹*ν⁻¹)=c*E by dsimp [E]; ring]
    gcongr
    dsimp [Z]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>sq_nonneg _)
  change |X-Y|≤_
  exact (abs_sub_le_of_root_relative hX hY hC₀ hc hE hE' hZ hM hh).trans_eq (by dsimp [E,Z]; ring)

end OrientedLines

namespace OrientedLines.Analysis
open scoped RealInnerProductSpace Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A symmetric real matrix is bounded in operator norm by a bound for its quadratic form. -/
theorem matrix_opNorm_le_of_quadratic (M : Matrix ι ι ℝ) (hM : M.IsSymm) (B : ℝ) (hB : 0≤B)
    (h : ∀ x : ι→ℝ, |x ⬝ᵥ (M *ᵥ x)|≤B*(∑ i,x i^2)) :
    ‖M.toEuclideanLin.toContinuousLinearMap‖≤B := by
  let T := M.toEuclideanLin.toContinuousLinearMap
  have hsym : T.IsSymmetric := by
    change M.toEuclideanLin.IsSymmetric
    exact Matrix.isSymmetric_toEuclideanLin_iff.mpr (by simpa only [Matrix.IsHermitian,Matrix.conjTranspose_eq_transpose_of_trivial] using hM.eq)
  rw [ContinuousLinearMap.norm_eq_iSup_rayleighQuotient T hsym]
  apply ciSup_le
  intro x
  have hq : |⟪T x,x⟫|≤B*‖x‖^2 := by
    rw [EuclideanSpace.norm_sq_eq,PiLp.inner_apply]
    change |∑ i,x.ofLp i*(M *ᵥ x.ofLp) i|≤B*(∑ i,‖x.ofLp i‖^2)
    simpa only [dotProduct,Real.norm_eq_abs,sq_abs] using h x.ofLp
  by_cases hx : x=0
  · subst x; simp [ContinuousLinearMap.rayleighQuotient,hB]
  · rw [ContinuousLinearMap.rayleighQuotient,ContinuousLinearMap.reApplyInnerSelf_apply,RCLike.re_to_real,
      abs_div,abs_of_nonneg (sq_nonneg ‖x‖),div_le_iff₀ (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hx))]
    exact hq

end OrientedLines.Analysis

namespace OrientedLines
open MeasureTheory Filter Finset Discrete Analysis
open scoped ENNReal NNReal Matrix
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

/-- The normalized datum for the two-oriented-direction environment. -/
noncomputable def diagonalDatumMap (s ν : ℝ) : (Axis ⊕ Axis → ℝ) →ₗ[ℝ] Datum 3 where
  toFun x := (fun i=>x (Sum.inl i)/Real.sqrt (if (i:ℕ)<2 then s else ν),
              fun i=>x (Sum.inr i)*Real.sqrt (if (i:ℕ)<2 then s else ν))
  map_add' x y := by ext i <;> simp [add_div,add_mul]
  map_smul' c x := by ext i <;> simp [mul_div_assoc,mul_assoc]

/-- The normalized expected matrix represented by the actual mean cell form. -/
noncomputable def normalizedExpectedCutoffMatrix (U : Box 3) (hU : 0<U.volume)
    {ν : ℝ} (hν : 0<ν) (s : ℝ)
    (σ : ∀ i : OrientedAxis 2,{j : Axis // j≠i.1}→ℝ)
    (K : ∀ i,Cutoff (σ i) (2*Real.pi)) : Matrix (Axis ⊕ Axis) (Axis ⊕ Axis) ℝ :=
  LinearMap.BilinForm.toMatrix' ((U.meanCoarseBilHom (environmentLaw 2) hU (fun _ _=>hν)
    (κ:=multiplierPlaquette (fun i j=>cutLp (K i) j)) (measurable_cutoff_plaquette σ K) ((memLp_multiplierPlaquette (fun i j=>cutLp (K i) j)))).compl₁₂
      (diagonalDatumMap s ν) (diagonalDatumMap s ν))

theorem dotProduct_normalizedExpectedCutoffMatrix (U : Box 3) (hU : 0<U.volume)
    {ν : ℝ} (hν : 0<ν) (s : ℝ)
    (σ : ∀ i : OrientedAxis 2,{j : Axis // j≠i.1}→ℝ)
    (K : ∀ i,Cutoff (σ i) (2*Real.pi)) (x : Axis ⊕ Axis→ℝ) :
    x ⬝ᵥ (normalizedExpectedCutoffMatrix U hU hν s σ K *ᵥ x)=
      ∫ ω,U.coarseForm (fun _ _=>ν) (multiplierPlaquette (fun i j=>cutLp (K i) j) ω)
        (diagonalDatumMap s ν x).1 (diagonalDatumMap s ν x).2 ∂environmentLaw 2 := by
  rw [← Matrix.toBilin'_apply',normalizedExpectedCutoffMatrix,Matrix.toBilin'_toMatrix']
  change (∫ ω,U.coarseBil hU (fun _ _=>hν) (multiplierPlaquette (fun i j=>cutLp (K i) j) ω)
    (diagonalDatumMap s ν x) (diagonalDatumMap s ν x) ∂environmentLaw 2)=_
  apply integral_congr_ae
  exact Eventually.of_forall fun ω=>(U.coarseForm_eq_coarseBil hU (fun _ _=>hν) _ _).symm

theorem normalizedExpectedCutoffMatrix_isSymm (U : Box 3) (hU : 0<U.volume)
    {ν : ℝ} (hν : 0<ν) (s : ℝ)
    (σ : ∀ i : OrientedAxis 2,{j : Axis // j≠i.1}→ℝ)
    (K : ∀ i,Cutoff (σ i) (2*Real.pi)) :
    (normalizedExpectedCutoffMatrix U hU hν s σ K).IsSymm := by
  ext i j
  rw [Matrix.transpose_apply,normalizedExpectedCutoffMatrix,LinearMap.BilinForm.toMatrix'_apply,
    LinearMap.BilinForm.toMatrix'_apply]
  simp only [LinearMap.compl₁₂_apply]
  exact U.meanCoarseBil_comm _ hU _ _ _ _

end OrientedLines

namespace OrientedLines.Analysis
open scoped RealInnerProductSpace Matrix
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem dotProduct_le_of_matrix_opNorm (M : Matrix ι ι ℝ) (B : ℝ)
    (h : ‖M.toEuclideanLin.toContinuousLinearMap‖≤B) (x : ι→ℝ) :
    x ⬝ᵥ (M *ᵥ x)≤B*(∑ i,x i^2) := by
  let T := M.toEuclideanLin.toContinuousLinearMap
  let v : EuclideanSpace ℝ ι := WithLp.toLp 2 x
  have hh := (real_inner_le_norm (T v) v).trans
    (mul_le_mul_of_nonneg_right ((T.le_opNorm v).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))) (norm_nonneg _))
  have he : ⟪T v,v⟫=x ⬝ᵥ (M *ᵥ x) := by
    rw [PiLp.inner_apply]; rfl
  rw [he, mul_assoc,← pow_two,EuclideanSpace.norm_sq_eq] at hh
  simpa only [v,Real.norm_eq_abs,sq_abs] using hh

end OrientedLines.Analysis

namespace OrientedLines
open MeasureTheory Filter Finset Discrete Analysis
open scoped ENNReal NNReal Matrix
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

/-- The normalized mean matrix at a dyadic cutoff; the Fourier parameter and
the normalization parameter can be chosen separately. -/
noncomputable def normalizedExpectedDyadicMatrix (U : Box 3) (hU : 0<U.volume)
    {ν t : ℝ} (hν : 0<ν) (ht : 0<t) (s : ℝ) (N : ℕ) : Matrix (Axis ⊕ Axis) (Axis ⊕ Axis) ℝ :=
  normalizedExpectedCutoffMatrix U hU hν s (lineStreamDiagonal 2 t ν)
    (fun i=>ballComplCutoff (lineStreamDiagonal_pos ht hν i) (show 0<(2:ℝ)⁻¹^N by positivity))

theorem dotProduct_normalizedExpectedDyadicMatrix (U : Box 3) (hU : 0<U.volume)
    {ν t : ℝ} (hν : 0<ν) (ht : 0<t) (s : ℝ) (N : ℕ) (x : Axis ⊕ Axis→ℝ) :
    x ⬝ᵥ (normalizedExpectedDyadicMatrix U hU hν ht s N *ᵥ x)=
      ∫ ω,U.coarseForm (fun _ _=>ν)
        (multiplierPlaquette (dyadicStreamCutoff (lineStreamDiagonal 2 t ν) (lineStreamDiagonal_pos ht hν) N) ω)
        (diagonalDatumMap s ν x).1 (diagonalDatumMap s ν x).2 ∂environmentLaw 2 :=
  dotProduct_normalizedExpectedCutoffMatrix U hU hν s _ _ x

theorem normalizedExpectedDyadicMatrix_isSymm (U : Box 3) (hU : 0<U.volume)
    {ν t : ℝ} (hν : 0<ν) (ht : 0<t) (s : ℝ) (N : ℕ) :
    (normalizedExpectedDyadicMatrix U hU hν ht s N).IsSymm :=
  normalizedExpectedCutoffMatrix_isSymm U hU hν s _ _

/-- The operator norm form of the change-of-parameter estimate (gauge2). -/
theorem exists_gauge_matrix_constant (C₀ : ℝ) (hC₀ : 0≤C₀) :
    ∃ C : ℝ,0≤C ∧ ∀ (U : Box 3) (hU : 0<U.volume) (n N : ℕ),
      (∀ i,U.size i=n) → 2^N≤n →
      ∀ (s t ν : ℝ) (hs : 0<s) (ht : 0<t) (hν : 1≤ν), ν≤s → 1/2≤t/s → t/s≤2 →
      let hν₀ : 0<ν := zero_lt_one.trans_le hν
      let M := normalizedExpectedDyadicMatrix U hU hν₀ hs s N
      let M' := normalizedExpectedDyadicMatrix U hU hν₀ ht s N
      ‖M.toEuclideanLin.toContinuousLinearMap‖≤C₀ →
      ‖(M'-M).toEuclideanLin.toContinuousLinearMap‖≤
        C*|Real.log (t/s)| * Real.sqrt ((Real.sqrt (s*ν))⁻¹*ν⁻¹) := by
  obtain ⟨C,hC,h⟩ := exists_gauge_energy_difference_constant C₀ hC₀
  refine ⟨C,hC,?_⟩
  intro U hU n N hn hN s t ν hs ht hν hνs hlo hhi
  dsimp only
  intro hM
  let hν₀ := zero_lt_one.trans_le hν
  let M := normalizedExpectedDyadicMatrix U hU hν₀ hs s N
  let M' := normalizedExpectedDyadicMatrix U hU hν₀ ht s N
  change ‖(M'-M).toEuclideanLin.toContinuousLinearMap‖≤_
  apply matrix_opNorm_le_of_quadratic
  · exact (normalizedExpectedDyadicMatrix_isSymm U hU hν₀ ht s N).sub
      (normalizedExpectedDyadicMatrix_isSymm U hU hν₀ hs s N)
  · positivity
  · intro x
    have hY := dotProduct_le_of_matrix_opNorm M C₀ hM x
    rw [dotProduct_normalizedExpectedDyadicMatrix,Fintype.sum_sum_type] at hY
    have hh := h U n N hn hN s t ν hs ht hν hνs hlo hhi
      (fun i=>x (Sum.inl i)) (fun i=>x (Sum.inr i)) hY
    rw [Matrix.sub_mulVec,dotProduct_sub,dotProduct_normalizedExpectedDyadicMatrix,
      dotProduct_normalizedExpectedDyadicMatrix,Fintype.sum_sum_type]
    exact hh

end OrientedLines

namespace OrientedLines
open MeasureTheory Filter Finset Discrete Analysis
open scoped ENNReal NNReal Matrix
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

noncomputable def changeNormalizationDatum (s t ν : ℝ) (x : Axis ⊕ Axis→ℝ) : Axis ⊕ Axis→ℝ :=
  Sum.elim (fun i=>x (Sum.inl i)*(Real.sqrt (if (i:ℕ)<2 then s else ν)/
    Real.sqrt (if (i:ℕ)<2 then t else ν)))
    (fun i=>x (Sum.inr i)*(Real.sqrt (if (i:ℕ)<2 then t else ν)/
      Real.sqrt (if (i:ℕ)<2 then s else ν)))

theorem diagonalDatumMap_changeNormalization (s t ν : ℝ) (hs : 0<s) (ht : 0<t) (hν : 0<ν)
    (x : Axis ⊕ Axis→ℝ) :
    diagonalDatumMap s ν (changeNormalizationDatum s t ν x)=diagonalDatumMap t ν x := by
  ext i
  · change x (Sum.inl i)*(Real.sqrt (if (i:ℕ)<2 then s else ν)/Real.sqrt (if (i:ℕ)<2 then t else ν))/
      Real.sqrt (if (i:ℕ)<2 then s else ν)=x (Sum.inl i)/Real.sqrt (if (i:ℕ)<2 then t else ν)
    split <;> field_simp
  · change x (Sum.inr i)*(Real.sqrt (if (i:ℕ)<2 then t else ν)/Real.sqrt (if (i:ℕ)<2 then s else ν))*
      Real.sqrt (if (i:ℕ)<2 then s else ν)=x (Sum.inr i)*Real.sqrt (if (i:ℕ)<2 then t else ν)
    split <;> field_simp

theorem sum_sq_changeNormalizationDatum_le (s t ν : ℝ) (hs : 0<s) (ht : 0<t) (hν : 0<ν)
    (hlo : 1/2≤t/s) (hhi : t/s≤2) (x : Axis ⊕ Axis→ℝ) :
    (∑ i,(changeNormalizationDatum s t ν x i)^2)≤2*∑ i,x i^2 := by
  have hrev : s/t≤2 := by rw [div_le_iff₀ ht]; rw [le_div_iff₀ hs] at hlo; linarith
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rcases i with i|i
  · change (x (Sum.inl i)*(Real.sqrt (if (i:ℕ)<2 then s else ν)/Real.sqrt (if (i:ℕ)<2 then t else ν)))^2≤_
    rw [mul_pow,div_pow]
    split
    · rw [Real.sq_sqrt hs.le,Real.sq_sqrt ht.le]
      nlinarith [mul_le_mul_of_nonneg_left hrev (sq_nonneg (x (Sum.inl i)))]
    · rw [Real.sq_sqrt hν.le,div_self hν.ne',mul_one]; nlinarith
  · change (x (Sum.inr i)*(Real.sqrt (if (i:ℕ)<2 then t else ν)/Real.sqrt (if (i:ℕ)<2 then s else ν)))^2≤_
    rw [mul_pow,div_pow]
    split
    · rw [Real.sq_sqrt ht.le,Real.sq_sqrt hs.le]
      nlinarith [mul_le_mul_of_nonneg_left hhi (sq_nonneg (x (Sum.inr i)))]
    · rw [Real.sq_sqrt hν.le,div_self hν.ne',mul_one]; nlinarith

/-- The same gauge estimate with the new normalization, using the same old bound C₀. -/
theorem exists_gauge_matrix_new_normalization_constant (C₀ : ℝ) (hC₀ : 0≤C₀) :
    ∃ C : ℝ,0≤C ∧ ∀ (U : Box 3) (hU : 0<U.volume) (n N : ℕ),
      (∀ i,U.size i=n) → 2^N≤n →
      ∀ (s t ν : ℝ) (hs : 0<s) (ht : 0<t) (hν : 1≤ν), ν≤s → 1/2≤t/s → t/s≤2 →
      let hν₀ : 0<ν := zero_lt_one.trans_le hν
      let M := normalizedExpectedDyadicMatrix U hU hν₀ hs s N
      let Mnew := normalizedExpectedDyadicMatrix U hU hν₀ hs t N
      let Mnew' := normalizedExpectedDyadicMatrix U hU hν₀ ht t N
      ‖M.toEuclideanLin.toContinuousLinearMap‖≤C₀ →
      ‖(Mnew'-Mnew).toEuclideanLin.toContinuousLinearMap‖≤
        C*|Real.log (t/s)| * Real.sqrt ((Real.sqrt (s*ν))⁻¹*ν⁻¹) := by
  obtain ⟨C,hC,h⟩ := exists_gauge_energy_difference_constant C₀ hC₀
  refine ⟨2*C,by positivity,?_⟩
  intro U hU n N hn hN s t ν hs ht hν hνs hlo hhi
  dsimp only
  intro hM
  let hν₀ := zero_lt_one.trans_le hν
  let M := normalizedExpectedDyadicMatrix U hU hν₀ hs s N
  let Mnew := normalizedExpectedDyadicMatrix U hU hν₀ hs t N
  let Mnew' := normalizedExpectedDyadicMatrix U hU hν₀ ht t N
  change ‖(Mnew'-Mnew).toEuclideanLin.toContinuousLinearMap‖≤_
  apply matrix_opNorm_le_of_quadratic
  · exact (normalizedExpectedDyadicMatrix_isSymm U hU hν₀ ht t N).sub
      (normalizedExpectedDyadicMatrix_isSymm U hU hν₀ hs t N)
  · positivity
  · intro x
    let y := changeNormalizationDatum s t ν x
    have hY := dotProduct_le_of_matrix_opNorm M C₀ hM y
    rw [dotProduct_normalizedExpectedDyadicMatrix,Fintype.sum_sum_type] at hY
    have hh := h U n N hn hN s t ν hs ht hν hνs hlo hhi (fun i=>y (Sum.inl i)) (fun i=>y (Sum.inr i)) hY
    change |(∫ ω,U.coarseForm (fun _ _=>ν) _ (diagonalDatumMap s ν y).1 (diagonalDatumMap s ν y).2 ∂environmentLaw 2)-
      (∫ ω,U.coarseForm (fun _ _=>ν) _ (diagonalDatumMap s ν y).1 (diagonalDatumMap s ν y).2 ∂environmentLaw 2)|≤_ at hh
    rw [diagonalDatumMap_changeNormalization s t ν hs ht hν₀ x] at hh
    rw [Matrix.sub_mulVec,dotProduct_sub,dotProduct_normalizedExpectedDyadicMatrix,
      dotProduct_normalizedExpectedDyadicMatrix]
    refine hh.trans ?_
    rw [← Fintype.sum_sum_type (fun i : Axis ⊕ Axis=>y i^2)]
    have hnrm := sum_sq_changeNormalizationDatum_le s t ν hs ht hν₀ hlo hhi x
    exact (mul_le_mul_of_nonneg_left hnrm (by positivity : 0≤C*|Real.log (t/s)| *
      Real.sqrt ((Real.sqrt (s*ν))⁻¹*ν⁻¹))).trans_eq (by ring)

end OrientedLines

namespace OrientedLines.Analysis
open MeasureTheory Filter Finset AddCircle
open scoped ENNReal
variable {ι : Type*} [Fintype ι] {T : ℝ} [Fact (0<T)]

omit [Fact (0<T)] in
theorem denom_const (s : ℝ) (θ : ι→AddCircle T) :
    denom (fun _=>s) θ=s*∑ j,‖1-fourier 1 (θ j)‖^2 := by
  rw [denom,Finset.mul_sum]

theorem cutLp_const_coeff_eq {s t : ℝ} (hs : 0<s) (ht : 0<t)
    (K : Cutoff (fun _ : ι=>s) T) (K' : Cutoff (fun _ : ι=>t) T) (hset : K.set=K'.set) (j : ι) :
    cutLp K j=cutLp K' j := by
  apply Lp.ext
  filter_upwards [(memLp_cutMul _ K.measurableSet' K.bound_pos K.le_denom j 2).coeFn_toLp,
    (memLp_cutMul _ K'.measurableSet' K'.bound_pos K'.le_denom j 2).coeFn_toLp] with θ h₁ h₂
  change cutLp K j θ=cutMul _ _ j θ at h₁
  change cutLp K' j θ=cutMul _ _ j θ at h₂
  rw [h₁,h₂,← hset]
  by_cases hθ : θ∈K.set
  · have hden : 0<denom (fun _=>s) θ := K.bound_pos.trans_le (K.le_denom θ hθ)
    rw [denom_const] at hden
    have hz : 0<∑ j,‖1-fourier 1 (θ j)‖^2 := pos_of_mul_pos_right hden hs.le
    simp only [cutMul,Set.indicator_of_mem hθ,denom_const,Complex.ofReal_mul]
    field_simp [hs.ne',ht.ne',hz.ne']
  · simp [cutMul,hθ]

end OrientedLines.Analysis

namespace OrientedLines
open MeasureTheory Filter Finset Discrete Analysis
open scoped ENNReal NNReal
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem lineStreamDiagonal_three (s ν : ℝ) (i : OrientedAxis 3) :
    lineStreamDiagonal 3 s ν i=fun _=>s := by
  funext j
  simp [lineStreamDiagonal,j.1.isLt]

theorem dyadicStreamCutoff_three_parameter_eq {s t ν : ℝ}
    (hs : 0<s) (ht : 0<t) (hν : 0<ν) (N : ℕ) :
    dyadicStreamCutoff (lineStreamDiagonal 3 s ν) (lineStreamDiagonal_pos hs hν) N=
      dyadicStreamCutoff (lineStreamDiagonal 3 t ν) (lineStreamDiagonal_pos ht hν) N := by
  funext i j
  let σ := lineStreamDiagonal 3 s ν i
  let τ := lineStreamDiagonal 3 t ν i
  have hσ : ∀ j,0<σ j := lineStreamDiagonal_pos hs hν i
  have hτ : ∀ j,0<τ j := lineStreamDiagonal_pos ht hν i
  let K := ballComplCutoff (T:=2*Real.pi) hσ (show 0<(2:ℝ)⁻¹^N by positivity)
  let K' := ballComplCutoff (T:=2*Real.pi) hτ (show 0<(2:ℝ)⁻¹^N by positivity)
  change cutLp K j=cutLp K' j
  have hset : K.set=K'.set := by simp [K,K']
  have h₁ : σ=fun _=>s := lineStreamDiagonal_three s ν i
  have h₂ : τ=fun _=>t := lineStreamDiagonal_three t ν i
  clear_value K K' σ τ
  subst σ
  subst τ
  exact cutLp_const_coeff_eq hs ht K K' hset j

end OrientedLines
