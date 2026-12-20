module

public import OrientedLines.Model.OneDirectionClockCoupling
public import OrientedLines.Model.BrownianRescaling
public import OrientedLines.Path.HalfLineLaws

/-! # The joint skeleton polygon on the entire nonnegative time axis -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Topology NNReal ENNReal OrientedLines.Whitt
namespace OrientedLines

/-- Standard continuous Brownian vector on the nonnegative time axis. -/
noncomputable def brownianHalfLine (M : StandardBrownianModel) (w : M.Ω) :
    C(ℝ≥0, Axis → ℝ) :=
  ⟨fun t a => M.B a t w, continuous_pi fun a => M.isStandard.cont w a⟩

theorem aemeasurable_brownianHalfLine (M : StandardBrownianModel) :
    AEMeasurable (brownianHalfLine M) M.P := by
  apply aemeasurable_halfLine_of_eval
  intro t
  exact aemeasurable_pi_lambda _ fun a =>
    ((M.isStandard.isBrownianReal a).toIsPreBrownianReal).aemeasurable t

theorem vectorArrayScale_factor (H : ℕ) (a : Axis) (n : ℕ) :
    vectorArrayScale H a n = Real.sqrt (H:ℝ) * vectorArrayScale 1 a n := by
  by_cases ha : a = 0
  · subst a
    simp only [vectorArrayScale, if_true, axialArrayScale]
    have h (H : ℕ) : axialVarianceFactor H = (H:ℝ)*axialVarianceFactor 1 := by
      unfold axialVarianceFactor
      push_cast
      ring
    rw [h H, Real.sqrt_mul (by positivity), mul_assoc]
  · simp only [vectorArrayScale, ha, if_false, freeArrayScale, Nat.cast_one, one_mul]
    rw [Real.sqrt_mul (by positivity)]

/-- Polygon evaluated in physical units of dyadic time, before bundling continuity. -/
noncomputable def halfLinePolygonEval (ω : Environment 1) (n : ℕ)
    (p : Skeleton) (t : ℝ≥0) (a : Axis) : ℝ :=
  let x := (axialArrayLength 1 n:ℝ)*(t:ℝ)
  let k := ⌊x⌋₊
  (vectorArrayScale 1 a n)⁻¹ *
    (axialDyadicMartingale n ω a k p + (x-(k:ℝ))*dyadicMartingaleIncrement ω a n k p)

theorem halfLinePolygonEval_eq {H : ℕ} (hH : 0 < H) (ω : Environment 1) (n : ℕ)
    (p : Skeleton) (t : ℝ≥0) (ht : (t:ℝ) ≤ H) (a : Axis) :
    halfLinePolygonEval ω n p t a = Real.sqrt (H:ℝ) *
      vectorSkeletonPolygon ω H n p (clampUnitTime ((t:ℝ)/H)) a := by
  let x := (axialArrayLength 1 n:ℝ)*(t:ℝ)
  let k := ⌊x⌋₊
  have hH' : 0 < (H:ℝ) := by exact_mod_cast hH
  have hσ : (Real.sqrt (H:ℝ)) ≠ 0 := (Real.sqrt_pos.2 hH').ne'
  have ht' : (t:ℝ)/(H:ℝ) ∈ UnitTime := ⟨by positivity,(div_le_one hH').2 ht⟩
  have hx : (axialArrayLength H n:ℝ)*((t:ℝ)/(H:ℝ)) = x := by
    unfold x axialArrayLength
    push_cast
    field_simp [hH'.ne']
  rw [clampUnitTime_of_mem ht']
  change _ = Real.sqrt (H:ℝ) *
    Whitt.arrayPolygon (axialArrayLength H n) ((vectorMartingaleArray ω H a).d n) p ⟨_,ht'⟩
  rw [Whitt.arrayPolygon_apply]
  simp only
  rw [hx, dyadicMartingale_sum_at_prefix]
  change ((vectorArrayScale 1 a n)⁻¹ *
    (axialDyadicMartingale n ω a k p + (x-↑k)*dyadicMartingaleIncrement ω a n k p)) =
    Real.sqrt (H:ℝ) * ((vectorArrayScale H a n)⁻¹ * axialDyadicMartingale n ω a k p +
      if k < axialArrayLength H n then
        (vectorArrayScale H a n)⁻¹ * dyadicMartingaleIncrement ω a n k p * (x-↑k) else 0)
  rw [vectorArrayScale_factor H a n, mul_inv]
  have hc : Real.sqrt (H:ℝ) * (Real.sqrt (H:ℝ))⁻¹ = 1 := mul_inv_cancel₀ hσ
  by_cases hk : k < axialArrayLength H n
  · rw [if_pos hk]
    linear_combination
      (vectorArrayScale 1 a n)⁻¹ * (axialDyadicMartingale n ω a k p +
        (x-↑k)*dyadicMartingaleIncrement ω a n k p) * (-hc)
  · rw [if_neg hk,add_zero]
    have hxle : x ≤ axialArrayLength H n := hx ▸
      (mul_le_of_le_one_right (by positivity) ht'.2)
    have hk' : x = k := le_antisymm (hxle.trans (by exact_mod_cast Nat.le_of_not_gt hk))
      (Nat.floor_le (by unfold x; positivity))
    rw [hk',sub_self,zero_mul,add_zero]
    linear_combination (vectorArrayScale 1 a n)⁻¹ * axialDyadicMartingale n ω a k p * (-hc)

theorem continuous_halfLinePolygonEval (ω : Environment 1) (n : ℕ) (p : Skeleton) :
    Continuous (fun t => halfLinePolygonEval ω n p t) := by
  apply continuous_pi
  intro a
  apply continuous_iff_continuousAt.2
  intro t
  obtain ⟨H,hH⟩ := exists_nat_gt (t:ℝ)
  have hHp : 0 < H := by exact_mod_cast ((NNReal.coe_nonneg t).trans_lt hH)
  have hc : Continuous (fun s : ℝ≥0 => Real.sqrt (H:ℝ) *
      vectorSkeletonPolygon ω H n p (clampUnitTime ((s:ℝ)/H)) a) := by
    apply continuous_const.mul
    exact (continuous_apply a).comp ((vectorSkeletonPolygon ω H n p).continuous.comp
      (continuous_clampUnitTime.comp (continuous_subtype_val.div_const _)))
  have he : ∀ᶠ s : ℝ≥0 in 𝓝 t, (s:ℝ) < H :=
    continuous_subtype_val.continuousAt (Iio_mem_nhds hH)
  apply hc.continuousAt.congr
  filter_upwards [he] with s hs
  exact (halfLinePolygonEval_eq hHp ω n p s hs.le a).symm

noncomputable def halfLineVectorPolygon (ω : Environment 1) (n : ℕ) (p : Skeleton) :
    C(ℝ≥0, Axis → ℝ) :=
  ⟨fun t => halfLinePolygonEval ω n p t, continuous_halfLinePolygonEval ω n p⟩

theorem measurable_halfLineVectorPolygon (ω : Environment 1) (n : ℕ) :
    Measurable (halfLineVectorPolygon ω n) := by
  apply measurable_halfLine_of_eval
  intro t
  apply measurable_pi_lambda
  intro a
  obtain ⟨H,hH⟩ := exists_nat_gt (t:ℝ)
  have hHp : 0 < H := by exact_mod_cast ((NNReal.coe_nonneg t).trans_lt hH)
  simp_rw [show ∀ p, halfLineVectorPolygon ω n p t a =
      Real.sqrt (H:ℝ)*vectorSkeletonPolygon ω H n p (clampUnitTime ((t:ℝ)/H)) a
      from fun p => halfLinePolygonEval_eq hHp ω n p t hH.le a]
  exact measurable_const.mul ((measurable_pi_apply a).comp ((continuous_eval_const _).measurable.comp
    (measurable_vectorSkeletonPolygon ω H n)))

theorem compactRestriction_halfLineVectorPolygon (ω : Environment 1) (n : ℕ) (p : Skeleton) (H : ℕ) :
    compactRestriction (halfLineVectorPolygon ω n p) H =
      Real.sqrt ((H:ℝ)+1) • vectorSkeletonPolygon ω (H+1) n p := by
  ext t a
  let s := compactHorizonTime H t
  have hs : (s:ℝ) ≤ (H+1:ℕ) := by simpa only [Nat.cast_add,Nat.cast_one] using compactHorizonTime_le H t
  have he := halfLinePolygonEval_eq (Nat.succ_pos H) ω n p s hs a
  have hclamp : clampUnitTime ((s:ℝ)/(H+1:ℕ)) = t := by
    have hh : (s:ℝ)/(H+1:ℕ) = t.1 := by
      change ((H:ℝ)+1)*t.1/(H+1:ℕ) = t.1
      rw [Nat.cast_add, Nat.cast_one, mul_div_cancel_left₀ _ (by positivity)]
    rw [hh, clampUnitTime_of_mem t.2]
  rw [hclamp] at he
  simpa only [compactRestriction, ContinuousMap.comp_apply, halfLineVectorPolygon,
    ContinuousMap.coe_mk, ContinuousMap.smul_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_add, Nat.cast_one, Nat.cast_succ, s] using he

theorem ae_quenched_halfLineVectorPolygon_tight :
    ∀ᵐ ω ∂environmentLaw 1, IsTightMeasureSet (Set.range fun n =>
      (skeletonLaw ω 0).map (halfLineVectorPolygon ω n)) := by
  have h := ae_all_iff.2 fun H : ℕ => ae_vector_polygon_tight (Nat.succ_pos H)
  filter_upwards [h] with ω hω
  apply isTightMeasureSet_halfLine
  intro H
  let s := Real.sqrt ((H:ℝ)+1)
  have hc : Continuous (fun f : UnitVectorPath => s • f) := by fun_prop
  apply ((hω H).map hc).subset
  rintro _ ⟨_,⟨n,rfl⟩,rfl⟩
  refine ⟨_,⟨n,rfl⟩,?_⟩
  rw [Measure.map_map hc.measurable (measurable_vectorSkeletonPolygon ω (H+1) n),
    Measure.map_map (continuous_compactRestriction H).measurable (measurable_halfLineVectorPolygon ω n)]
  congr 1
  funext p
  exact (compactRestriction_halfLineVectorPolygon ω n p H).symm

/-- The corrected joint skeleton polygon converges on the half-line in the
topology of uniform convergence on compact intervals. -/
theorem ae_quenched_halfLineVectorPolygon (M : StandardBrownianModel) :
    ∀ᵐ ω ∂environmentLaw 1,
      TendstoInDistribution (halfLineVectorPolygon ω) atTop (brownianHalfLine M)
        (fun _ => skeletonLaw ω 0) M.P := by
  let r (H : ℕ) : ℝ≥0 := H+1
  have hr (H : ℕ) : 0 < r H := by unfold r; positivity
  have h := ae_all_iff.2 fun H : ℕ =>
    ae_quenched_vectorSkeletonPolygon (M.rescaled (r H) (hr H)) (Nat.succ_pos H)
  filter_upwards [h, ae_quenched_halfLineVectorPolygon_tight] with ω hω htight
  refine tendstoInDistribution_halfLine (fun n => (measurable_halfLineVectorPolygon ω n).aemeasurable)
    (aemeasurable_brownianHalfLine M) htight fun H => ?_
  let s := Real.sqrt ((H:ℝ)+1)
  have hc : Continuous (fun f : UnitVectorPath => s • f) := by fun_prop
  have hh := (hω H).continuous_comp hc
  have he (n : ℕ) (p : Skeleton) : s • vectorSkeletonPolygon ω (H+1) n p =
      compactRestriction (halfLineVectorPolygon ω n p) H :=
    (compactRestriction_halfLineVectorPolygon ω n p H).symm
  have he' (w : M.Ω) :
      s • brownianUnitVectorPath (M.rescaled (r H) (hr H)) w =
      compactRestriction (brownianHalfLine M w) H := by
    ext t a
    change s * ((Real.sqrt (r H:ℝ))⁻¹ * M.B a ((r H)*⟨t.1,t.2.1⟩) w) =
      M.B a (compactHorizonTime H t) w
    have hR : (r H:ℝ) = (H:ℝ)+1 := by simp [r]
    have he : r H * ⟨t.1,t.2.1⟩ = compactHorizonTime H t := by
      apply NNReal.eq
      change (r H:ℝ)*t.1 = ((H:ℝ)+1)*t.1
      rw [hR]
    rw [hR,he,← mul_assoc, show s * (Real.sqrt ((H:ℝ)+1))⁻¹ = 1 from
      mul_inv_cancel₀ (by unfold s; positivity),one_mul]
  change TendstoInDistribution (fun n p => s • vectorSkeletonPolygon ω (H+1) n p) atTop
    (fun w => s • brownianUnitVectorPath (M.rescaled (r H) (hr H)) w) _ _ at hh
  rw [show (fun n p => s • vectorSkeletonPolygon ω (H+1) n p) =
      (fun n p => compactRestriction (halfLineVectorPolygon ω n p) H) from
        funext fun n => funext (he n),
      show (fun w => s • brownianUnitVectorPath (M.rescaled (r H) (hr H)) w) =
        (fun w => compactRestriction (brownianHalfLine M w) H) from funext he'] at hh
  exact hh

end OrientedLines
