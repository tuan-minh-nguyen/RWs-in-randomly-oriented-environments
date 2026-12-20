module

public import OrientedLines.Model.OneDirectionJointFDD
public import OrientedLines.Whitt.FunctionalCLT

/-! # Joint quenched convergence of the three corrected skeleton polygons -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal OrientedLines.Whitt
namespace OrientedLines

/-- Continuous three-dimensional paths on the unit interval, with the uniform norm. -/
abbrev UnitVectorPath := C(UnitTime, Axis → ℝ)

scoped instance : MeasurableSpace UnitVectorPath := borel _
scoped instance : BorelSpace UnitVectorPath := ⟨rfl⟩

/-- The jointly normalised polygon of corrected skeleton martingales. -/
noncomputable def vectorSkeletonPolygon (ω : Environment 1) (H n : ℕ) (p : Skeleton) :
    UnitVectorPath :=
  ContinuousMap.pi fun a => Whitt.arrayPolygon (axialArrayLength H n)
    ((vectorMartingaleArray ω H a).d n) p

/-- The corresponding standard Brownian vector on the unit interval. -/
noncomputable def brownianUnitVectorPath (M : StandardBrownianModel) (w : M.Ω) :
    UnitVectorPath :=
  ContinuousMap.pi fun a => brownianUnitPath M a w

theorem continuous_unitVectorAssemble :
    Continuous (fun f : Axis → C(UnitTime, ℝ) => ContinuousMap.pi f) := by
  apply LipschitzWith.continuous (K := 1)
  apply LipschitzWith.of_dist_le_mul
  intro f g
  simp only [NNReal.coe_one, one_mul]
  apply (ContinuousMap.dist_le (by positivity)).2
  intro t
  apply (dist_pi_le_iff (by positivity)).2
  intro a
  exact (ContinuousMap.dist_apply_le_dist t).trans (dist_le_pi_dist f g a)

theorem measurable_vectorSkeletonPolygon (ω : Environment 1) (H n : ℕ) :
    Measurable (vectorSkeletonPolygon ω H n) :=
  continuous_unitVectorAssemble.measurable.comp (measurable_pi_lambda _ fun a =>
    Whitt.measurable_arrayPolygon _ _ ((vectorMartingaleArray ω H a).measurable_d n))

theorem aemeasurable_brownianUnitVectorPath (M : StandardBrownianModel) :
    AEMeasurable (brownianUnitVectorPath M) M.P :=
  continuous_unitVectorAssemble.measurable.comp_aemeasurable (aemeasurable_pi_lambda _ fun a =>
    aemeasurable_brownianUnitPath M a)

theorem vectorPolygon_tight (ω : Environment 1) (H : ℕ)
    (h : ∀ a : Axis, IsTightMeasureSet (Set.range fun n =>
      (skeletonLaw ω 0).map (Whitt.arrayPolygon (axialArrayLength H n)
        ((vectorMartingaleArray ω H a).d n)))) :
    IsTightMeasureSet (Set.range fun n =>
      (skeletonLaw ω 0).map (vectorSkeletonPolygon ω H n)) := by
  let P := skeletonLaw ω 0
  let Y (a : Axis) (n : ℕ) := Whitt.arrayPolygon (axialArrayLength H n)
    ((vectorMartingaleArray ω H a).d n)
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  let δ := ε / 3
  have hδ : 0 < δ := ENNReal.div_pos hε.ne' (by simp)
  choose K hK hbound using fun a : Axis =>
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 (h a) δ hδ
  let KV := (fun f : Axis → C(UnitTime, ℝ) => ContinuousMap.pi f) '' Set.pi Set.univ K
  have hKV : IsCompact KV :=
    (isCompact_univ_pi hK).image continuous_unitVectorAssemble
  refine ⟨KV, hKV, ?_⟩
  rintro _ ⟨n,rfl⟩
  rw [Measure.map_apply (measurable_vectorSkeletonPolygon ω H n) hKV.isClosed.measurableSet.compl]
  have hsub : (vectorSkeletonPolygon ω H n) ⁻¹' KVᶜ ⊆
      ⋃ a : Axis, (Y a n) ⁻¹' (K a)ᶜ := by
    intro p hp
    by_contra ht
    apply hp
    refine ⟨fun a => Y a n p, ?_, rfl⟩
    intro a ha
    by_contra hna
    exact ht (Set.mem_iUnion.2 ⟨a,hna⟩)
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  rw [tsum_fintype]
  calc
    _ ≤ ∑ _a : Axis, δ := Finset.sum_le_sum fun a _ => by
      have ha := hbound a _ (Set.mem_range_self n)
      change P.map (Y a n) (K a)ᶜ ≤ δ at ha
      rwa [Measure.map_apply (Whitt.measurable_arrayPolygon _ _
        ((vectorMartingaleArray ω H a).measurable_d n)) (hK a).isClosed.measurableSet.compl] at ha
    _ = ε := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat, δ]
      rw [mul_comm, ENNReal.div_mul_cancel (by simp) (by simp)]

private theorem vectorPolygon_fdd (M : StandardBrownianModel) (ω : Environment 1) (H : ℕ)
    (hF : ∀ (I : Finset (Axis × UnitTime)),
      TendstoInDistribution
        (fun n p (i : I) => ∑ k ∈ Finset.range (axialArrayPrefix H n i.1.2),
          (vectorMartingaleArray ω H i.1.1).d n k p)
        atTop (fun w (i : I) => brownianUnitPath M i.1.1 w i.1.2)
        (fun _ => skeletonLaw ω 0) M.P)
    (hj : ∀ a : Axis, ∀ ε > (0:ℝ), Tendsto (fun n =>
      (skeletonLaw ω 0) {p | ∃ k < axialArrayLength H n,
        ε < |(vectorMartingaleArray ω H a).d n k p|}) atTop (𝓝 0))
    (I : Finset UnitTime) :
    TendstoInDistribution
      (fun n p => I.restrict (fun t => vectorSkeletonPolygon ω H n p t))
      atTop (fun w => I.restrict (fun t => brownianUnitVectorPath M w t))
      (fun _ => skeletonLaw ω 0) M.P := by
  classical
  let J : Finset (Axis × UnitTime) := Finset.univ ×ˢ I
  let key (t : I) (a : Axis) : J := ⟨(a,t.1),Finset.mem_product.2 ⟨Finset.mem_univ _,t.2⟩⟩
  let f (x : J → ℝ) (t : I) (a : Axis) := x (key t a)
  have hc : Continuous f := continuous_pi fun t => continuous_pi fun a => continuous_apply (key t a)
  have h := (hF J).continuous_comp hc
  let P := skeletonLaw ω 0
  let Z (n : ℕ) (p : Skeleton) (t : I) (a : Axis) :=
    ∑ k ∈ Finset.range (axialArrayPrefix H n t.1), (vectorMartingaleArray ω H a).d n k p
  let V (n : ℕ) (p : Skeleton) (t : I) := vectorSkeletonPolygon ω H n p t
  have hZ : TendstoInDistribution Z atTop
      (fun w => I.restrict (fun t => brownianUnitVectorPath M w t)) (fun _ => P) M.P := h
  change TendstoInDistribution V _ _ _ _
  refine tendstoInDistribution_of_tendstoInMeasure_sub V _ hZ ?_ ?_
  · rw [tendstoInMeasure_iff_norm]
    intro ε hε
    let δ := ε / 2
    have hδ : 0 < δ := by dsimp [δ]; positivity
    let E (a : Axis) (n : ℕ) :=
      {p | ∃ k < axialArrayLength H n, δ < |(vectorMartingaleArray ω H a).d n k p|}
    have ht := tendsto_finsetSum (Finset.univ : Finset Axis) (fun a _ => hj a δ hδ)
    simp only [Finset.sum_const_zero] at ht
    have hsub (n : ℕ) : {p | ε ≤ ‖(V n - Z n) p - (0 : I → Axis → ℝ)‖} ⊆ ⋃ a : Axis, E a n := by
      intro p hp
      by_contra hf
      change ε ≤ ‖(V n - Z n) p - (0 : I → Axis → ℝ)‖ at hp
      apply (not_lt.mpr hp)
      rw [sub_zero]
      refine lt_of_le_of_lt ((pi_norm_le_iff_of_nonneg hδ.le).2 fun t => ?_) (half_lt_self hε)
      apply (pi_norm_le_iff_of_nonneg hδ.le).2
      intro a
      have ha (k : ℕ) (hk : k < axialArrayLength H n) :
          |(vectorMartingaleArray ω H a).d n k p| ≤ δ :=
        le_of_not_gt fun hb => hf (Set.mem_iUnion.2 ⟨a,⟨k,hk,hb⟩⟩)
      change |vectorSkeletonPolygon ω H n p t a - Z n p t a| ≤ δ
      change |Whitt.arrayPolygon (axialArrayLength H n) ((vectorMartingaleArray ω H a).d n) p t -
        Z n p t a| ≤ δ
      rw [abs_sub_comm]
      exact Whitt.abs_sum_sub_arrayPolygon_le _ _ _ hδ.le ha t
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le)
      (fun n => (measure_mono (hsub n)).trans ((measure_iUnion_le _).trans_eq (tsum_fintype _)))
  · intro n
    exact (measurable_pi_lambda _ fun t : I =>
      (continuous_eval_const t.1).measurable.comp (measurable_vectorSkeletonPolygon ω H n)).aemeasurable

/-- Joint quenched convergence of all three normalised corrected skeleton
polygons on the unit interval. The three limiting Brownian components
are independent, not only marginally Brownian. -/
theorem ae_quenched_vectorSkeletonPolygon (M : StandardBrownianModel) {H : ℕ} (hH : 0 < H) :
    ∀ᵐ ω ∂environmentLaw 1,
      TendstoInDistribution (vectorSkeletonPolygon ω H) atTop (brownianUnitVectorPath M)
        (fun _ => skeletonLaw ω 0) M.P := by
  filter_upwards [ae_quenched_vector_partialSums M hH, ae_quenched_vector_predictable_covariance hH,
    ae_quenched_vector_lindeberg hH] with ω hF hQ hL
  have hj (a : Axis) := (vectorMartingaleArray ω H a).smallSteps_of_lindeberg (hL a)
  have ht (a : Axis) := Whitt.isTightMeasureSet_arrayPolygon_of_martingaleDifference
    (tendsto_axialArrayLength hH) (vectorMartingaleArray ω H a).adapted
    (vectorMartingaleArray ω H a).mgdiff (vectorMartingaleArray ω H a).memLp
    (fun t ht => by simpa only [vectorCondCov_diag, if_true, axialArrayPrefix, Whitt.Scalar.MartDiffArray.condVar, vectorMartingaleArray, dyadicMartingaleArray] using hQ a a t ht.1) (hj a)
  exact Whitt.tendstoInDistribution_continuousPath
    (fun n => (measurable_vectorSkeletonPolygon ω H n).aemeasurable)
    (aemeasurable_brownianUnitVectorPath M) (vectorPolygon_tight ω H ht)
    (vectorPolygon_fdd M ω H hF hj)

end OrientedLines
