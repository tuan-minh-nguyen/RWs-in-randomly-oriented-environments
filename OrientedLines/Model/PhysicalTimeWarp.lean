module
public import OrientedLines.Model.BrownianPathLaw
public import OrientedLines.Path.SkorokhodApproximation

/-! # Continuous path time changes and Brownian scaling -/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set WithLp
open scoped Topology NNReal ENNReal OrientedLines.Whitt
namespace OrientedLines
abbrev PathVector := Axis → ℝ
abbrev PathEuclidean := EuclideanSpace ℝ Axis
abbrev TimeWarpParam := ℝ × PathVector

noncomputable def warp (p : C(ℝ≥0,PathVector) × TimeWarpParam) : C(ℝ≥0,PathEuclidean) :=
  ⟨fun t => toLp 2 (fun a => p.2.2 a * p.1 (p.2.1.toNNReal*t) a), by fun_prop⟩

theorem continuous_warp : Continuous warp := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (C(ℝ≥0,PathVector) × TimeWarpParam) × ℝ≥0 =>
    toLp 2 (fun a => p.1.2.2 a * p.1.1 (p.1.2.1.toNNReal*p.2) a))
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => by fun_prop)

noncomputable def warpCompact (H K : ℕ) (p : C(PathUnitInterval,PathVector) × TimeWarpParam) :
    C(PathUnitInterval,PathEuclidean) :=
  ⟨fun t => toLp 2 (fun a => p.2.2 a *
    p.1 (clampUnitTime (((p.2.1.toNNReal * compactHorizonTime H t:ℝ≥0):ℝ)/((K:ℝ)+1))) a), by
      apply (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)
      exact continuous_const.mul ((continuous_apply a).comp (p.1.continuous.comp
        (continuous_clampUnitTime.comp ((NNReal.continuous_coe.comp
          (continuous_const.mul (compactHorizonTime H).continuous)).div_const _))))⟩

theorem continuous_warpCompact (H K : ℕ) : Continuous (warpCompact H K) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun p : (C(PathUnitInterval,PathVector) × TimeWarpParam) × PathUnitInterval =>
    toLp 2 (fun a => p.1.2.2 a * p.1.1
      (clampUnitTime (((p.1.2.1.toNNReal * compactHorizonTime H p.2:ℝ≥0):ℝ)/((K:ℝ)+1))) a))
  apply (PiLp.continuous_toLp 2 _).comp (continuous_pi fun a => ?_)
  apply Continuous.mul (by fun_prop)
  apply (continuous_apply a).comp
  apply continuous_eval.comp ((continuous_fst.comp continuous_fst).prodMk ?_)
  apply continuous_clampUnitTime.comp
  exact (NNReal.continuous_coe.comp ((continuous_real_toNNReal.comp (by fun_prop)).mul
    ((compactHorizonTime H).continuous.comp continuous_snd))).div_const _

theorem warpCompact_eq (H : ℕ) (p : C(ℝ≥0,PathVector) × TimeWarpParam) (hp : p.2.1 ≤ 2) :
    warpCompact H (2*(H+1)) (compactRestriction p.1 (2*(H+1)),p.2) =
      compactRestriction (warp p) H := by
  ext t a
  let s : ℝ≥0 := p.2.1.toNNReal * compactHorizonTime H t
  let K : ℕ := 2*(H+1)
  have hs : (s:ℝ) ≤ (K:ℝ)+1 := by
    have hr : p.2.1.toNNReal ≤ 2 := by
      exact Real.toNNReal_le_iff_le_coe.2 hp
    have hr' : (p.2.1.toNNReal:ℝ) ≤ 2 := by exact_mod_cast hr
    have h := compactHorizonTime_le H t
    unfold s K
    push_cast
    nlinarith only [mul_le_mul_of_nonneg_right hr' (NNReal.coe_nonneg (compactHorizonTime H t)),h]
  have he : compactHorizonTime K (clampUnitTime ((s:ℝ)/((K:ℝ)+1))) = s := by
    have hinv : clampUnitTime ((s:ℝ)/((K:ℝ)+1)) = compactHorizonInverse K s := by
      apply Subtype.ext
      change max 0 (min ((s:ℝ)/((K:ℝ)+1)) 1) = min ((s:ℝ)/((K:ℝ)+1)) 1
      exact max_eq_right (le_min (by positivity) zero_le_one)
    rw [hinv,compactHorizonTime_inverse K s hs]
  change p.2.2 a * p.1 (compactHorizonTime K (clampUnitTime ((s:ℝ)/((K:ℝ)+1)))) a =
    p.2.2 a * p.1 s a
  rw [he]

theorem tight_warp {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Y : ℕ → Ω → C(ℝ≥0,PathVector)} {b : ℕ → TimeWarpParam} {q : TimeWarpParam}
    (hY : ∀ n, Measurable (Y n)) (hT : IsTightMeasureSet (Set.range fun n => P.map (Y n)))
    (hb : Tendsto b atTop (𝓝 q)) :
    IsTightMeasureSet (Set.range fun n => P.map (fun p => warp (Y n p,b n))) := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  obtain ⟨K,hK,hP⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 hT ε hε
  let C := warp '' (K ×ˢ insert q (Set.range b))
  have hC : IsCompact C := (hK.prod hb.isCompact_insert_range).image continuous_warp
  refine ⟨C,hC,?_⟩
  rintro _ ⟨n,rfl⟩
  change (P.map (fun p => warp (Y n p,b n))) Cᶜ ≤ ε
  have hm : Measurable (fun p => warp (Y n p,b n)) :=
    continuous_warp.measurable.comp ((hY n).prodMk measurable_const)
  rw [Measure.map_apply hm
    hC.isClosed.measurableSet.compl]
  refine (measure_mono (t := (Y n) ⁻¹' Kᶜ) ?_).trans ?_
  · intro p hp hy
    exact hp ⟨(Y n p,b n),⟨hy,Or.inr (Set.mem_range_self n)⟩,rfl⟩
  · rw [← Measure.map_apply (hY n) hK.isClosed.measurableSet.compl]
    exact hP _ (Set.mem_range_self n)

theorem warped_halfLine_convergence {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {Y : ℕ → Ω → C(ℝ≥0,PathVector)} {Z : Ω' → C(ℝ≥0,PathVector)} {b : ℕ → TimeWarpParam} {q : TimeWarpParam}
    (hY : TendstoInDistribution Y atTop Z (fun _ => P) Q) (hYm : ∀ n, Measurable (Y n))
    (hT : IsTightMeasureSet (Set.range fun n => P.map (Y n))) (hb : Tendsto b atTop (𝓝 q))
    (hupper : ∀ n, (b n).1 ≤ 2) (hq : q.1 ≤ 2) :
    TendstoInDistribution (fun n p => warp (Y n p,b n)) atTop (fun p => warp (Z p,q))
      (fun _ => P) Q := by
  refine tendstoInDistribution_halfLine
    (fun n => continuous_warp.measurable.comp_aemeasurable
      ((hYm n).aemeasurable.prodMk aemeasurable_const))
    (continuous_warp.measurable.comp_aemeasurable (hY.aemeasurable_limit.prodMk aemeasurable_const))
    (tight_warp P hYm hT hb) fun H => ?_
  let K := 2*(H+1)
  have h := hY.continuous_comp (continuous_compactRestriction K)
  have hb' : TendstoInMeasure P (fun n (_ : Ω) => b n) atTop (fun _ => q) :=
    tendstoInMeasure_of_tendsto_ae (fun _ => aestronglyMeasurable_const)
      (Eventually.of_forall fun _ => hb)
  have hl := h.continuous_comp_prodMk_of_tendstoInMeasure_const
    (continuous_warpCompact H K) hb' (fun _ => aemeasurable_const)
  exact hl.congr (fun n => Eventually.of_forall fun p => warpCompact_eq H _ (hupper n))
    (Eventually.of_forall fun p => warpCompact_eq H _ hq)

theorem dist_warp_values (b : PathVector) (x y : PathVector) :
    dist (toLp 2 (b*x) : PathEuclidean) (toLp 2 (b*y)) ≤
      ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)).symm.toContinuousLinearMap).opNorm *
        (‖b‖ * dist x y) := by
  let L := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Axis => ℝ)).symm.toContinuousLinearMap
  have h := L.le_opNorm (b*(x-y))
  have he : L (b*(x-y)) = (toLp 2 (b*x) : PathEuclidean)-(toLp 2 (b*y) : PathEuclidean) := by
    ext a
    change b a * (x a-y a) = b a*x a-b a*y a
    ring
  rw [he] at h
  rw [dist_eq_norm,dist_eq_norm]
  exact h.trans (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (norm_nonneg _))

set_option backward.isDefEq.respectTransparency.types false in
theorem warpedBrownian_law (M : StandardBrownianModel) (σ : Axis→ℝ) {r : ℝ} (hr : 0 < r) :
    M.P.map (fun w =>
      let y := warp (brownianHalfLine M w,(r,fun a => (Real.sqrt r)⁻¹*σ a))
      SkorokhodSpace.ofContinuous y y.continuous) =
      M.P.map (M.scaledPath σ) := by
  let R := r.toNNReal
  have hR : 0 < R := Real.toNNReal_pos.2 hr
  let M' := M.rescaled R hR
  let F (y : C(ℝ≥0,PathVector)) :=
    let z := warp (y,(1,σ))
    SkorokhodSpace.ofContinuous z z.continuous
  have hF : Measurable F :=
    (continuous_ofContinuous_halfLine.comp (continuous_warp.comp (continuous_id.prodMk continuous_const))).measurable
  have he (M : StandardBrownianModel) (w : M.Ω) : F (brownianHalfLine M w) =
      M.scaledPath σ w := by
    apply SkorokhodSpace.ext
    intro t
    ext a
    change σ a * M.B a ((1:ℝ).toNNReal*t) w =
      σ a * M.B a t w
    rw [Real.toNNReal_one,one_mul]
  have he' (w : M.Ω) :
      (let y := warp (brownianHalfLine M w,(r,fun a => (Real.sqrt r)⁻¹*σ a))
       SkorokhodSpace.ofContinuous y y.continuous) = F (brownianHalfLine M' w) := by
    apply SkorokhodSpace.ext
    intro t
    ext a
    change (Real.sqrt r)⁻¹ * σ a * M.B a (R*t) w =
      σ a * ((Real.sqrt (R:ℝ))⁻¹ * M.B a (R*((1:ℝ).toNNReal*t)) w)
    rw [Real.toNNReal_one,one_mul,Real.coe_toNNReal _ hr.le]
    ring
  have hM := AEMeasurable.map_map_of_aemeasurable hF.aemeasurable (aemeasurable_brownianHalfLine M)
  have hM' := AEMeasurable.map_map_of_aemeasurable hF.aemeasurable (aemeasurable_brownianHalfLine M')
  calc
    _ = Measure.map F (M'.P.map (brownianHalfLine M')) := by
      rw [hM']
      change M.P.map _ = M.P.map (fun w => F (brownianHalfLine M' w))
      congr 1
      funext w
      exact he' w
    _ = Measure.map F (M.P.map (brownianHalfLine M)) :=
      congrArg (Measure.map F) (brownianHalfLine_law M' M)
    _ = _ := by
      rw [hM]
      exact congrArg (fun f => M.P.map f) (funext (he M))

end OrientedLines
