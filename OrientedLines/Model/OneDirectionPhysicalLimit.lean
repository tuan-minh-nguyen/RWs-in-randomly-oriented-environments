module

public import OrientedLines.Model.OneDirectionTimeScaling
public import OrientedLines.Model.PhysicalTimeWarp
import OrientedLines.Path.SkorokhodApproximation
import OrientedLines.Model.ClockUniformEvents

/-! # The one-direction quenched invariance principle at all real times -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set WithLp
open scoped Topology NNReal ENNReal OrientedLines.Whitt
namespace OrientedLines

private abbrev V := Axis → ℝ
private abbrev E := EuclideanSpace ℝ Axis
private abbrev Param := ℝ × V

private theorem exact_time_warp (T : ℝ≥0) (p : WalkSpace) (t : ℝ≥0) :
    scaledPath (spatialScale LineModel.one.dfix LineModel.one.logExponent T) T p t =
      toLp 2 (fun a => oneDirectionTimeCoeff T a *
        originalDyadicPath (dyadicTimeIndex T) p ((dyadicTimeRatio T).toNNReal*t) a) := by
  ext a
  have hR : 0 ≤ dyadicTimeRatio T := by unfold dyadicTimeRatio; positivity
  simp only [scaledPath_apply,originalDyadicPath_apply,originalWalkForPolygon,
    NNReal.coe_mul,Real.coe_toNNReal _ hR]
  rw [← mul_assoc,oneDirectionTimeCoeff_mul_inv,
    show (2:ℝ)^dyadicTimeIndex T * (dyadicTimeRatio T * (t:ℝ)) = (T:ℝ)*(t:ℝ) by
      rw [← mul_assoc,mul_comm ((2:ℝ)^dyadicTimeIndex T),dyadicTimeRatio_mul]]

private theorem measurableSet_physical_error (ω : Environment 1) (T : ℝ≥0) (hT : 1 ≤ T) (H : ℕ) (δ : ℝ) :
    MeasurableSet {p : WalkSpace | ∃ t ≤ (H:ℝ≥0), δ <
      dist (scaledPath (spatialScale LineModel.one.dfix LineModel.one.logExponent T) T p t)
        (warp (halfLineVectorPolygon ω (dyadicTimeIndex T) p.2,
          (dyadicTimeRatio T,oneDirectionTimeCoeff T)) t)} := by
  let a := spatialScale LineModel.one.dfix LineModel.one.logExponent T
  let Y (p : WalkSpace) := warp (halfLineVectorPolygon ω (dyadicTimeIndex T) p.2,
    (dyadicTimeRatio T,oneDirectionTimeCoeff T))
  have hYm : Measurable Y := continuous_warp.measurable.comp
    (((measurable_halfLineVectorPolygon ω (dyadicTimeIndex T)).comp measurable_snd).prodMk measurable_const)
  have hh := measurableSet_clock_uniform_test (T:ℝ) (by
    have hT' : (1:ℝ) ≤ T := by exact_mod_cast hT
    linarith) (H:ℝ) δ (fun p k t => dist (rescale a (walkState 0 p.2 k)) (Y p t.toNNReal))
      (fun k t => by
        apply Measurable.dist
        · exact (measurable_of_countable (rescale a)).comp ((measurable_walkState 0 k).comp measurable_snd)
        · exact (continuous_eval_const _).measurable.comp hYm)
      (fun p k => continuous_const.dist ((Y p).continuous.comp continuous_real_toNNReal))
  convert hh using 1
  ext p
  constructor
  · rintro ⟨t,ht,hd⟩
    refine ⟨t,⟨NNReal.coe_nonneg _,by exact_mod_cast ht⟩,?_⟩
    rwa [Real.toNNReal_coe]
  · rintro ⟨t,ht,hd⟩
    refine ⟨⟨t,ht.1⟩,by exact_mod_cast ht.2,?_⟩
    rw [show t.toNNReal = (⟨t,ht.1⟩:ℝ≥0) from NNReal.eq (Real.coe_toNNReal _ ht.1)] at hd
    exact hd


private theorem aemeasurable_oneDirection_scaledBrownian (M : StandardBrownianModel) :
    AEMeasurable (M.scaledPath LineModel.one.limitCoeff) M.P := by
  let F (y : C(ℝ≥0,V)) := warp (y,((1,LineModel.one.limitCoeff):Param))
  have hc : Continuous F := continuous_warp.comp (continuous_id.prodMk continuous_const)
  have hh := ((continuous_ofContinuous_halfLine.comp hc).measurable).comp_aemeasurable
    (aemeasurable_brownianHalfLine M)
  refine hh.congr (Eventually.of_forall fun w => ?_)
  apply SkorokhodSpace.ext
  intro t
  ext a
  change LineModel.one.limitCoeff a * M.B a ((1:ℝ).toNNReal*t) w =
    LineModel.one.limitCoeff a * M.B a t w
  rw [Real.toNNReal_one,one_mul]

private theorem tight_halfLinePolygon_under_walk (ω : Environment 1)
    (h : IsTightMeasureSet (Set.range fun n => (skeletonLaw ω 0).map (halfLineVectorPolygon ω n))) :
    IsTightMeasureSet (Set.range fun n =>
      (quenchedLaw ω 0).map (fun p : WalkSpace => halfLineVectorPolygon ω n p.2)) := by
  apply h.subset
  rintro _ ⟨n,rfl⟩
  refine ⟨n,?_⟩
  have hmp := measurePreserving_snd (μ := gapLaw) (ν := skeletonLaw ω 0)
  change (skeletonLaw ω 0).map (halfLineVectorPolygon ω n) =
    (gapLaw.prod (skeletonLaw ω 0)).map (halfLineVectorPolygon ω n ∘ Prod.snd)
  rw [← Measure.map_map (measurable_halfLineVectorPolygon ω n) measurable_snd,hmp.map_eq]

private theorem physical_sequence {M : StandardBrownianModel} {ω : Environment 1}
    (hY : TendstoInDistribution (fun n (p : WalkSpace) => halfLineVectorPolygon ω n p.2)
      atTop (brownianHalfLine M) (fun _ => quenchedLaw ω 0) M.P)
    (ht : IsTightMeasureSet (Set.range fun n =>
      (quenchedLaw ω 0).map (fun p : WalkSpace => halfLineVectorPolygon ω n p.2)))
    (hnear : ∀ H : ℕ, ∀ δ > (0:ℝ),
      Tendsto (fun n => (quenchedLaw ω 0) {p | ∃ t ≤ (H:ℝ≥0), δ <
        dist (originalDyadicPath n p t) (halfLineVectorPolygon ω n p.2 t)}) atTop (𝓝 0))
    {T : ℕ → ℝ≥0} (hT : Tendsto T atTop atTop) (hT₁ : ∀ n, 1 ≤ T n)
    {r : ℝ} (hr : r ∈ Icc (1:ℝ) 2)
    (hRatio : Tendsto (fun n => dyadicTimeRatio (T n)) atTop (𝓝 r)) :
    TendstoInDistribution (fun n p =>
      scaledPath (spatialScale LineModel.one.dfix LineModel.one.logExponent (T n)) (T n) p)
      atTop (M.scaledPath LineModel.one.limitCoeff) (fun _ => quenchedLaw ω 0) M.P := by
  let P := quenchedLaw ω 0
  let N n := dyadicTimeIndex (T n)
  let b n : Param := (dyadicTimeRatio (T n),oneDirectionTimeCoeff (T n))
  let q : Param := (r,fun a => (Real.sqrt r)⁻¹ * LineModel.one.limitCoeff a)
  let Y₀ n (p : WalkSpace) := halfLineVectorPolygon ω (N n) p.2
  let Y n (p : WalkSpace) := warp (Y₀ n p,b n)
  let Z w := warp (brownianHalfLine M w,q)
  let X n := scaledPath (spatialScale LineModel.one.dfix LineModel.one.logExponent (T n)) (T n)
  have hN : Tendsto N atTop atTop := tendsto_dyadicTimeIndex.comp hT
  have hb₂ : Tendsto (fun n => (b n).2) atTop (𝓝 q.2) :=
    tendsto_pi_nhds.2 fun a => tendsto_oneDirectionTimeCoeff hT (zero_lt_one.trans_le hr.1) hRatio a
  have hb : Tendsto b atTop (𝓝 q) := hRatio.prodMk_nhds hb₂
  have hY₀ : TendstoInDistribution Y₀ atTop (brownianHalfLine M) (fun _ => P) M.P :=
    ⟨fun n => hY.forall_aemeasurable _,hY.aemeasurable_limit,hY.tendsto.comp hN⟩
  have hYm₀ (n : ℕ) : Measurable (Y₀ n) :=
    (measurable_halfLineVectorPolygon ω (N n)).comp measurable_snd
  have ht₀ : IsTightMeasureSet (Set.range fun n => P.map (Y₀ n)) := ht.subset (by
    rintro _ ⟨n,rfl⟩
    exact ⟨N n,rfl⟩)
  have hYY : TendstoInDistribution Y atTop Z (fun _ => P) M.P :=
    warped_halfLine_convergence hY₀ hYm₀ ht₀ hb
      (fun n => (dyadicTimeRatio_mem (hT₁ n)).2) hr.2
  have hYm (n : ℕ) : Measurable (Y n) :=
    continuous_warp.measurable.comp ((hYm₀ n).prodMk measurable_const)
  have hX (n : ℕ) : Measurable (X n) := measurable_scaledPath _ _
  have hApprox (H : ℕ) (δ : ℝ) (hδ : 0 < δ) :
      Tendsto (fun n => P {p | ∃ t ≤ (H:ℝ≥0), δ < dist (X n p t) (Y n p t)}) atTop (𝓝 0) := by
    let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)).symm.toContinuousLinearMap
    let C := (‖L‖+1)*(‖q.2‖+1)
    have hC : 0 < C := by dsimp [C]; positivity
    have hBound : ∀ᶠ n in atTop, ‖(b n).2‖ ≤ ‖q.2‖+1 := by
      filter_upwards [Metric.tendsto_nhds.1 hb₂ 1 zero_lt_one] with n hn
      have h := norm_le_norm_add_norm_sub q.2 ((b n).2)
      rw [norm_sub_rev] at h
      rw [dist_eq_norm] at hn
      linarith only [h,hn]
    have hErr := (hnear (2*H) (δ/C) (div_pos hδ hC)).comp hN
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hErr
      (Eventually.of_forall fun _ => zero_le) ?_
    filter_upwards [hBound] with n hn
    apply measure_mono
    rintro p ⟨t,ht,hd⟩
    let s : ℝ≥0 := (b n).1.toNNReal*t
    have hTime : s ≤ ((2*H:ℕ):ℝ≥0) := by
      have hv : (b n).1.toNNReal ≤ 2 := by
        exact Real.toNNReal_le_iff_le_coe.2 (dyadicTimeRatio_mem (hT₁ n)).2
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using mul_le_mul' hv ht
    refine ⟨s,hTime,?_⟩
    dsimp only [X] at hd
    rw [exact_time_warp] at hd
    change δ < dist (toLp 2 ((b n).2 * originalDyadicPath (N n) p s) : E)
      (toLp 2 ((b n).2 * Y₀ n p s)) at hd
    have hbnd := dist_warp_values (b n).2 (originalDyadicPath (N n) p s) (Y₀ n p s)
    have hc : ‖L‖ * ‖(b n).2‖ ≤ C := mul_le_mul (by linarith) hn (norm_nonneg _) (by positivity)
    change _ ≤ ‖L‖ * (‖(b n).2‖ * _) at hbnd
    rw [← mul_assoc] at hbnd
    have hlast := hd.trans_le (hbnd.trans (mul_le_mul_of_nonneg_right hc dist_nonneg))
    exact (div_lt_iff₀ hC).2 (by rwa [mul_comm] at hlast)
  have hlim := tendstoInDistribution_skorokhod_of_uniform_approx
    hYY hYm (tight_warp P hYm₀ ht₀ hb) (fun n => (hX n).aemeasurable)
    (fun H δ hδ => ⟨fun n => measurableSet_physical_error ω (T n) (hT₁ n) H δ,hApprox H δ hδ⟩)
  have hL := warpedBrownian_law M LineModel.one.limitCoeff (zero_lt_one.trans_le hr.1)
  have hMeas := aemeasurable_oneDirection_scaledBrownian M
  refine ⟨fun n => (hX n).aemeasurable,hMeas,?_⟩
  let μ : ProbabilityMeasure (SkorokhodSpace E) :=
    ⟨M.P.map (M.scaledPath LineModel.one.limitCoeff), Measure.isProbabilityMeasure_map hMeas⟩
  let ν : ProbabilityMeasure (SkorokhodSpace E) :=
    ⟨M.P.map _, Measure.isProbabilityMeasure_map hlim.aemeasurable_limit⟩
  have hm : ν = μ := ProbabilityMeasure.toMeasure_injective hL
  change Tendsto _ atTop (𝓝 μ)
  rw [← hm]
  exact hlim.tendsto

/-- Quenched invariance principle for one oriented direction with the
statement's exact normalization, at all real times tending to infinity. -/
theorem ae_quenched_oneDirection_physical (M : StandardBrownianModel) :
    ∀ᵐ ω ∂environmentLaw 1,
      TendstoInDistribution
        (fun T : ℝ≥0 => scaledPath (spatialScale LineModel.one.dfix LineModel.one.logExponent T) T)
        atTop (M.scaledPath LineModel.one.limitCoeff) (fun _ => quenchedLaw ω 0) M.P := by
  filter_upwards [ae_originalDyadic_uniform_coupling,ae_quenched_halfLineVectorPolygon_under_walk M,
    ae_quenched_halfLineVectorPolygon_tight] with ω hnear hY ht
  let X (T : ℝ≥0) := scaledPath (spatialScale LineModel.one.dfix LineModel.one.logExponent T) T
  have hX (T : ℝ≥0) : AEMeasurable (X T) (quenchedLaw ω 0) := (measurable_scaledPath _ _).aemeasurable
  have hZ := aemeasurable_oneDirection_scaledBrownian M
  refine ⟨hX,hZ,?_⟩
  let L (T : ℝ≥0) : ProbabilityMeasure (SkorokhodSpace E) :=
    ⟨(quenchedLaw ω 0).map (X T),Measure.isProbabilityMeasure_map (hX T)⟩
  let μ : ProbabilityMeasure (SkorokhodSpace E) :=
    ⟨M.P.map (M.scaledPath LineModel.one.limitCoeff),Measure.isProbabilityMeasure_map hZ⟩
  change Tendsto L atTop (𝓝 μ)
  apply tendsto_of_subseq_tendsto
  intro ts hts
  let T n := max 1 (ts n)
  have he : ∀ᶠ n in atTop, T n = ts n := (hts.eventually_ge_atTop 1).mono fun n hn => max_eq_right hn
  have hT : Tendsto T atTop atTop := hts.congr' (he.mono fun _ h => h.symm)
  have hT₁ (n : ℕ) : 1 ≤ T n := le_max_left _ _
  obtain ⟨r,hr,φ,hφ,hR⟩ := isCompact_Icc.tendsto_subseq (fun n => dyadicTimeRatio_mem (hT₁ n))
  refine ⟨φ,?_⟩
  have hTφ := hT.comp hφ.tendsto_atTop
  have hh := physical_sequence hY (tight_halfLinePolygon_under_walk ω ht) hnear hTφ
    (fun n => hT₁ (φ n)) hr hR
  have hh' : Tendsto (fun n => L (T (φ n))) atTop (𝓝 μ) := hh.tendsto
  exact hh'.congr' ((hφ.tendsto_atTop.eventually he).mono fun n h => congrArg L h)

end OrientedLines
