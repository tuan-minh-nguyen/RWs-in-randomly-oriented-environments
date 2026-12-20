module

public import OrientedLines.Model.OneDirectionHalfLinePolygon

/-! # The Brownian path law does not depend on its underlying probability space -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology
namespace OrientedLines

theorem brownianUnitVectorPath_law (M N : StandardBrownianModel) :
    M.P.map (brownianUnitVectorPath M) = N.P.map (brownianUnitVectorPath N) := by
  classical
  apply Whitt.continuousPath_measure_ext_of_finset_eval
  intro I
  let J : Finset (Axis × UnitTime) := Finset.univ ×ˢ I
  let τ (i : J) : ℝ≥0 := ⟨i.1.2.1,i.1.2.2.1⟩
  let X (i : J) := M.B i.1.1 (τ i)
  let Y (i : J) := N.B i.1.1 (τ i)
  have hX : IsGaussianProcess X M.P := M.isStandard.gaussian.comp_right (fun i : J => (i.1.1,τ i))
  have hY : IsGaussianProcess Y N.P := N.isStandard.gaussian.comp_right (fun i : J => (i.1.1,τ i))
  have hmX (i : J) : M.P[X i] = 0 := M.isStandard.mean _ _
  have hmY (i : J) : N.P[Y i] = 0 := N.isStandard.mean _ _
  have hcov (i j : J) : cov[X i,X j; M.P] = cov[Y i,Y j; N.P] :=
    (M.isStandard.covariance _ _ _ _).trans (N.isStandard.covariance _ _ _ _).symm
  have h : TendstoInDistribution (fun (_ : ℕ) w (i : J) => X i w) atTop
      (fun w (i : J) => Y i w) (fun _ => M.P) N.P := by
    apply Whitt.tendstoInDistribution_of_gaussian_linear_combinations hY hmY
    intro c
    have hl := (Whitt.gaussian_linear_combination hX hmX c).2
    simp_rw [hcov] at hl
    exact tendstoInDistribution_of_identDistrib 0
      (fun _ => ⟨hl.aemeasurable,hl.aemeasurable,rfl⟩)
      ⟨hl.aemeasurable, measurable_id.aemeasurable, hl.map_eq.trans Measure.map_id.symm⟩
  have heq := tendstoInDistribution_unique _ h
    (tendstoInDistribution_const (aemeasurable_pi_lambda _ fun i => (hX.hasGaussianLaw_eval i).aemeasurable))
  let f (z : J → ℝ) (t : I) (a : Axis) :=
    z ⟨(a,t.1),Finset.mem_product.2 ⟨Finset.mem_univ _,t.2⟩⟩
  have hf : Continuous f := continuous_pi fun t => continuous_pi fun a => continuous_apply _
  have hmap := congrArg (fun m => Measure.map f m) heq
  rw [AEMeasurable.map_map_of_aemeasurable hf.measurable.aemeasurable h.aemeasurable_limit,
    AEMeasurable.map_map_of_aemeasurable hf.measurable.aemeasurable (h.forall_aemeasurable 0)] at hmap
  change (M.P.map (brownianUnitVectorPath M)).map (fun y (t : I) => y t) =
    (N.P.map (brownianUnitVectorPath N)).map (fun y (t : I) => y t)
  rw [AEMeasurable.map_map_of_aemeasurable
    (continuous_pi fun t : I => continuous_eval_const (t:UnitTime)).measurable.aemeasurable
       (aemeasurable_brownianUnitVectorPath M),
    AEMeasurable.map_map_of_aemeasurable
      (continuous_pi fun t : I => continuous_eval_const (t:UnitTime)).measurable.aemeasurable
       (aemeasurable_brownianUnitVectorPath N)]
  exact hmap.symm

theorem brownianHalfLine_law (M N : StandardBrownianModel) :
    M.P.map (brownianHalfLine M) = N.P.map (brownianHalfLine N) := by
  apply halfLine_measure_ext
  intro H
  let r : ℝ≥0 := H+1
  have hr : 0 < r := by dsimp [r]; positivity
  let s := Real.sqrt (r:ℝ)
  have hs : 0 < s := by unfold s; positivity
  have he (M : StandardBrownianModel) (w : M.Ω) :
      compactRestriction (brownianHalfLine M w) H = s • brownianUnitVectorPath (M.rescaled r hr) w := by
    ext t a
    change M.B a (compactHorizonTime H t) w = s * (s⁻¹*M.B a (r*⟨t.1,t.2.1⟩) w)
    have he : compactHorizonTime H t = r*⟨t.1,t.2.1⟩ := by
      apply NNReal.eq
      change ((H:ℝ)+1)*t.1 = (r:ℝ)*t.1
      simp [r]
    rw [he,← mul_assoc,mul_inv_cancel₀ hs.ne',one_mul]
  have hm := brownianUnitVectorPath_law (M.rescaled r hr) (N.rescaled r hr)
  have hc : Continuous (fun f : UnitVectorPath => s • f) := by fun_prop
  have h := congrArg (fun m => Measure.map (fun f : UnitVectorPath => s • f) m) hm
  rw [AEMeasurable.map_map_of_aemeasurable hc.measurable.aemeasurable (aemeasurable_brownianUnitVectorPath _),
    AEMeasurable.map_map_of_aemeasurable hc.measurable.aemeasurable (aemeasurable_brownianUnitVectorPath _)] at h
  rw [AEMeasurable.map_map_of_aemeasurable (continuous_compactRestriction H).measurable.aemeasurable
    (aemeasurable_brownianHalfLine M), AEMeasurable.map_map_of_aemeasurable
    (continuous_compactRestriction H).measurable.aemeasurable (aemeasurable_brownianHalfLine N)]
  change M.P.map (fun w => compactRestriction (brownianHalfLine M w) H) =
    N.P.map (fun w => compactRestriction (brownianHalfLine N w) H)
  simp_rw [he]
  exact h

end OrientedLines
