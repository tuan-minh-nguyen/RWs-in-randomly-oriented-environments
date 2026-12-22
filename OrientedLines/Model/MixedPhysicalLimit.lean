module
public import OrientedLines.Model.MixedPhysicalScaling
public import OrientedLines.Model.PhysicalTimeWarp
public import OrientedLines.Model.ClockUniformEvents

/-! # Quenched convergence at all physical times for two and three oriented axes -/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set WithLp
open scoped ENNReal NNReal Topology OrientedLines
namespace OrientedLines
open Analysis
variable {dfix : ℕ}

noncomputable def pathToVector : C(ℝ≥0,PathEuclidean)→C(ℝ≥0,PathVector) :=
  (⟨fun x : PathEuclidean=>x.ofLp,(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis=>ℝ)).continuous⟩ :
    C(PathEuclidean,PathVector)).comp

theorem continuous_pathToVector : Continuous pathToVector :=
  ContinuousMap.continuous_postcomp _

theorem exact_mixed_time_warp (dfix : ℕ) (T : ℝ≥0) (hT : 2≤T) (p : WalkSpace) (t : ℝ≥0) :
    scaledPath (spatialScale dfix (1/iterationPower dfix) T) T p t =
      toLp 2 (fun i=>mixedTimeCoeff dfix T i*dyadicMixedWalk dfix (dyadicTimeIndex T) p ((dyadicTimeRatio T).toNNReal*t) i) := by
  ext i
  have hR : 0≤dyadicTimeRatio T := by unfold dyadicTimeRatio;positivity
  simp only [scaledPath_apply,dyadicMixedWalk,NNReal.coe_mul,Real.coe_toNNReal _ hR,
    Real.coe_toNNReal _ (show 0≤(2:ℝ)^dyadicTimeIndex T by positivity)]
  rw [←mul_assoc,mixedTimeCoeff_mul_inv dfix hT,
    show (2:ℝ)^dyadicTimeIndex T*(dyadicTimeRatio T*(t:ℝ))=(T:ℝ)*(t:ℝ) by
      rw [←mul_assoc,mul_comm ((2:ℝ)^dyadicTimeIndex T),dyadicTimeRatio_mul]]

theorem dist_mixed_warp_values (b : PathVector) (x y : PathEuclidean) :
    dist (toLp 2 (b*x.ofLp) : PathEuclidean) (toLp 2 (b*y.ofLp))≤
      ‖(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis=>ℝ)).symm.toContinuousLinearMap‖ *
      (‖b‖*(‖(PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis=>ℝ)).toContinuousLinearMap‖*dist x y)) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis=>ℝ)).toContinuousLinearMap
  have h : dist x.ofLp y.ofLp≤‖L‖*dist x y := by
    rw [dist_eq_norm,dist_eq_norm]
    exact L.le_opNorm (x-y)
  exact (dist_warp_values b x.ofLp y.ofLp).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h (norm_nonneg _)) (ContinuousLinearMap.opNorm_nonneg _))

theorem measurableSet_mixed_physical_error (T : ℝ≥0) (hT : 2≤T)
    (Y : WalkSpace→C(ℝ≥0,PathEuclidean)) (hY : Measurable Y) (H : ℕ) (δ : ℝ) :
    MeasurableSet {p : WalkSpace | ∃ t≤(H:ℝ≥0),δ<dist
      (scaledPath (spatialScale dfix (1/iterationPower dfix) T) T p t) (Y p t)} := by
  let a := spatialScale dfix (1/iterationPower dfix) T
  have hh := measurableSet_clock_uniform_test (T:ℝ) (by
    have h : (2:ℝ)≤T := by exact_mod_cast hT
    linarith) (H:ℝ) δ (fun p k t=>dist (rescale a (walkState 0 p.2 k)) (Y p t.toNNReal))
    (fun k t=>((measurable_of_countable (rescale a)).comp ((measurable_walkState 0 k).comp measurable_snd)).dist
      ((continuous_eval_const _).measurable.comp hY))
    (fun p k=>continuous_const.dist ((Y p).continuous.comp continuous_real_toNNReal))
  convert hh using 1
  ext p
  constructor
  · rintro ⟨t,ht,hd⟩
    refine ⟨t,⟨NNReal.coe_nonneg _,by exact_mod_cast ht⟩,?_⟩
    rwa [Real.toNNReal_coe]
  · rintro ⟨t,ht,hd⟩
    refine ⟨⟨t,ht.1⟩,by exact_mod_cast ht.2,?_⟩
    rw [show t.toNNReal=(⟨t,ht.1⟩:ℝ≥0) from NNReal.eq (Real.coe_toNNReal _ ht.1)] at hd
    exact hd

theorem mixed_warpedBrownian_law (B : StandardBrownianModel) (σ : Axis→ℝ)
    {r : ℝ} (hr : 0<r) :
    B.P.map (fun w=>
      let y := warp (pathToVector (scaledBrownianContinuous B σ w),(r,fun _=>(Real.sqrt r)⁻¹))
      SkorokhodSpace.ofContinuous y y.continuous)=B.P.map (B.scaledPath σ) := by
  have he (w : B.Ω) : warp (pathToVector (scaledBrownianContinuous B σ w),(r,fun _=>(Real.sqrt r)⁻¹)) =
      warp (brownianHalfLine B w,(r,fun i=>(Real.sqrt r)⁻¹*σ i)) := by
    ext t i
    change (Real.sqrt r)⁻¹*(σ i*B.B i (r.toNNReal*t) w) =
      (Real.sqrt r)⁻¹*σ i*B.B i (r.toNNReal*t) w
    ring
  simp_rw [he]
  exact warpedBrownian_law B σ hr

set_option maxHeartbeats 1000000 in
theorem mixed_physical_sequence (hd : dfix=2∨dfix=3) (A : ℕ)
    {B : StandardBrownianModel} {ω : Environment dfix} {θ : DyadicShiftFamily}
    (hY : TendstoInDistribution (fun n=>dyadicSmoothMartingale hd A n ω θ) atTop
      (scaledBrownianContinuous B (mixedLimitDeviation dfix)) (fun _=>quenchedLaw ω 0) B.P)
    (ht : IsTightMeasureSet (Set.range fun n=>(quenchedLaw ω 0).map (dyadicSmoothMartingale hd A n ω θ)))
    (hnear : ∀ H : ℕ,∀ δ>0,Tendsto (fun n=>(quenchedLaw ω 0)
      {z | ∃ t≤(H:ℝ≥0),δ<dist (dyadicMixedWalk dfix n z t) (dyadicSmoothMartingale hd A n ω θ z t)}) atTop (𝓝 0))
    {T : ℕ→ℝ≥0} (hT : Tendsto T atTop atTop) (hT₂ : ∀ n,2≤T n)
    {r : ℝ} (hr : r ∈ Icc (1:ℝ) 2) (hRatio : Tendsto (fun n=>dyadicTimeRatio (T n)) atTop (𝓝 r)) :
    TendstoInDistribution (fun n=>scaledPath (spatialScale dfix (1/iterationPower dfix) (T n)) (T n)) atTop
      (B.scaledPath (mixedLimitDeviation dfix)) (fun _=>quenchedLaw ω 0) B.P := by
  let P := quenchedLaw ω 0
  let N n := dyadicTimeIndex (T n)
  let b n : TimeWarpParam := (dyadicTimeRatio (T n),mixedTimeCoeff dfix (T n))
  let q : TimeWarpParam := (r,fun _=>(Real.sqrt r)⁻¹)
  let Ye n := dyadicSmoothMartingale hd A (N n) ω θ
  let Y₀ n p := pathToVector (Ye n p)
  let Z₀ w := pathToVector (scaledBrownianContinuous B (mixedLimitDeviation dfix) w)
  let Y n p := warp (Y₀ n p,b n)
  let Z w := warp (Z₀ w,q)
  let X n := scaledPath (spatialScale dfix (1/iterationPower dfix) (T n)) (T n)
  have hN : Tendsto N atTop atTop := tendsto_dyadicTimeIndex.comp hT
  have hb₂ : Tendsto (fun n=>(b n).2) atTop (𝓝 q.2) :=
    tendsto_pi_nhds.2 fun i=>tendsto_mixedTimeCoeff dfix hT (zero_lt_one.trans_le hr.1) hRatio i
  have hb : Tendsto b atTop (𝓝 q) := hRatio.prodMk_nhds hb₂
  have hYe : TendstoInDistribution Ye atTop (scaledBrownianContinuous B (mixedLimitDeviation dfix)) (fun _=>P) B.P :=
    ⟨fun n=>hY.forall_aemeasurable _,hY.aemeasurable_limit,hY.tendsto.comp hN⟩
  have hY₀ : TendstoInDistribution Y₀ atTop Z₀ (fun _=>P) B.P := hYe.continuous_comp continuous_pathToVector
  have hYm₀ (n : ℕ) : Measurable (Y₀ n) :=
    continuous_pathToVector.measurable.comp (measurable_dyadicSmoothMartingale hd A (N n) ω θ)
  have ht₀ : IsTightMeasureSet (Set.range fun n=>P.map (Y₀ n)) := (ht.map continuous_pathToVector).subset (by
    rintro _ ⟨n,rfl⟩
    refine ⟨P.map (Ye n),⟨N n,rfl⟩,?_⟩
    exact Measure.map_map continuous_pathToVector.measurable
      (measurable_dyadicSmoothMartingale hd A (N n) ω θ))
  have hYY : TendstoInDistribution Y atTop Z (fun _=>P) B.P :=
    warped_halfLine_convergence hY₀ hYm₀ ht₀ hb
      (fun n=>(dyadicTimeRatio_mem ((by norm_num : (1:ℝ≥0)≤2).trans (hT₂ n))).2) hr.2
  have hYm (n : ℕ) : Measurable (Y n) :=
    continuous_warp.measurable.comp ((hYm₀ n).prodMk measurable_const)
  have hX (n : ℕ) : Measurable (X n) := measurable_scaledPath _ _
  have hApprox (H : ℕ) (δ : ℝ) (hδ : 0<δ) :
      Tendsto (fun n=>P {p | ∃ t≤(H:ℝ≥0),δ<dist (X n p t) (Y n p t)}) atTop (𝓝 0) := by
    let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis=>ℝ)).symm.toContinuousLinearMap
    let K := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis=>ℝ)).toContinuousLinearMap
    let C := (‖L‖+1)*(‖q.2‖+1)*(‖K‖+1)
    have hC : 0<C := by dsimp [C];positivity
    have hBound : ∀ᶠ n in atTop,‖(b n).2‖≤‖q.2‖+1 := by
      filter_upwards [Metric.tendsto_nhds.1 hb₂ 1 zero_lt_one] with n hn
      have h := norm_le_norm_add_norm_sub q.2 ((b n).2)
      rw [norm_sub_rev] at h
      rw [dist_eq_norm] at hn
      linarith only [h,hn]
    have hErr := (hnear (2*H) (δ/C) (div_pos hδ hC)).comp hN
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hErr
      (Eventually.of_forall fun _=>zero_le) ?_
    filter_upwards [hBound] with n hn
    apply measure_mono
    rintro p ⟨t,ht,hdist⟩
    let s : ℝ≥0 := (b n).1.toNNReal*t
    have hTime : s≤((2*H:ℕ):ℝ≥0) := by
      have hv : (b n).1.toNNReal≤2 := Real.toNNReal_le_iff_le_coe.2
        (dyadicTimeRatio_mem ((by norm_num : (1:ℝ≥0)≤2).trans (hT₂ n))).2
      simpa only [Nat.cast_mul,Nat.cast_ofNat] using mul_le_mul' hv ht
    refine ⟨s,hTime,?_⟩
    dsimp only [X] at hdist
    rw [exact_mixed_time_warp dfix (T n) (hT₂ n)] at hdist
    change δ<dist (toLp 2 ((b n).2*(dyadicMixedWalk dfix (N n) p s).ofLp) : PathEuclidean)
      (toLp 2 ((b n).2*(Ye n p s).ofLp)) at hdist
    have hbnd := dist_mixed_warp_values (b n).2 (dyadicMixedWalk dfix (N n) p s) (Ye n p s)
    have hc : ‖L‖*‖(b n).2‖*‖K‖≤C := by
      unfold C
      gcongr <;> linarith
    change _≤‖L‖*(‖(b n).2‖*(‖K‖*_)) at hbnd
    rw [←mul_assoc,←mul_assoc] at hbnd
    have hlast := hdist.trans_le (hbnd.trans (mul_le_mul_of_nonneg_right hc dist_nonneg))
    exact (div_lt_iff₀ hC).2 (by rwa [mul_comm] at hlast)
  have hlim := tendstoInDistribution_skorokhod_of_uniform_approx hYY hYm (tight_warp P hYm₀ ht₀ hb)
    (fun n=>(hX n).aemeasurable)
    (fun H δ hδ=>⟨fun n=>measurableSet_mixed_physical_error (T n) (hT₂ n) (Y n) (hYm n) H δ,hApprox H δ hδ⟩)
  have hL := mixed_warpedBrownian_law B (mixedLimitDeviation dfix) (zero_lt_one.trans_le hr.1)
  have hMeas : AEMeasurable (B.scaledPath (mixedLimitDeviation dfix)) B.P :=
    continuous_ofContinuous_halfLine.measurable.comp_aemeasurable hY.aemeasurable_limit
  refine ⟨fun n=>(hX n).aemeasurable,hMeas,?_⟩
  let μ : ProbabilityMeasure (SkorokhodSpace PathEuclidean) :=
    ⟨B.P.map (B.scaledPath (mixedLimitDeviation dfix)),Measure.isProbabilityMeasure_map hMeas⟩
  let ν : ProbabilityMeasure (SkorokhodSpace PathEuclidean) :=
    ⟨B.P.map _,Measure.isProbabilityMeasure_map hlim.aemeasurable_limit⟩
  have hm : ν=μ := ProbabilityMeasure.toMeasure_injective hL
  change Tendsto _ atTop (𝓝 μ)
  rw [←hm]
  exact hlim.tendsto

theorem ae_quenched_mixed_physical (W : ContinuousTimeWhitt) (hd : dfix=2∨dfix=3)
    (A : ℕ) (hA : 107≤A) (B : StandardBrownianModel) :
    ∀ᵐ ω ∂environmentLaw dfix,TendstoInDistribution
      (fun T : ℝ≥0=>scaledPath (spatialScale dfix (1/iterationPower dfix) T) T) atTop
      (B.scaledPath (mixedLimitDeviation dfix)) (fun _=>quenchedLaw ω 0) B.P := by
  filter_upwards [ae_dyadic_mixed_smooth_and_walk W hd A hA B] with ω hω
  obtain ⟨θ,hY,ht,hnear⟩ := hω
  let X (T : ℝ≥0) := scaledPath (spatialScale dfix (1/iterationPower dfix) T) T
  have hX (T : ℝ≥0) : AEMeasurable (X T) (quenchedLaw ω 0) := (measurable_scaledPath _ _).aemeasurable
  have hZ : AEMeasurable (B.scaledPath (mixedLimitDeviation dfix)) B.P :=
    continuous_ofContinuous_halfLine.measurable.comp_aemeasurable hY.aemeasurable_limit
  refine ⟨hX,hZ,?_⟩
  let L (T : ℝ≥0) : ProbabilityMeasure (SkorokhodSpace PathEuclidean) :=
    ⟨(quenchedLaw ω 0).map (X T),Measure.isProbabilityMeasure_map (hX T)⟩
  let μ : ProbabilityMeasure (SkorokhodSpace PathEuclidean) :=
    ⟨B.P.map (B.scaledPath (mixedLimitDeviation dfix)),Measure.isProbabilityMeasure_map hZ⟩
  change Tendsto L atTop (𝓝 μ)
  apply tendsto_of_subseq_tendsto
  intro ts hts
  let T n := max 2 (ts n)
  have he : ∀ᶠ n in atTop,T n=ts n := (hts.eventually_ge_atTop 2).mono fun n hn=>max_eq_right hn
  have hT : Tendsto T atTop atTop := hts.congr' (he.mono fun _ h=>h.symm)
  have hT₂ (n : ℕ) : 2≤T n := le_max_left _ _
  obtain ⟨r,hr,φ,hφ,hR⟩ := isCompact_Icc.tendsto_subseq (fun n=>dyadicTimeRatio_mem ((by norm_num : (1:ℝ≥0)≤2).trans (hT₂ n)))
  refine ⟨φ,?_⟩
  have hh := mixed_physical_sequence hd A hY ht hnear (hT.comp hφ.tendsto_atTop)
    (fun n=>hT₂ (φ n)) hr hR
  have hh' : Tendsto (fun n=>L (T (φ n))) atTop (𝓝 μ) := hh.tendsto
  exact hh'.congr' ((hφ.tendsto_atTop.eventually he).mono fun n h=>congrArg L h)

end OrientedLines
