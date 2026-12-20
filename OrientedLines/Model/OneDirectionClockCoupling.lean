module

public import OrientedLines.Model.OneDirectionJointPolygon
import OrientedLines.Model.ClockUniformEvents

/-!
# The skeleton polygon approximates the original quenched walk

The comparison uses the true random clock. The clock-ratio error and
the two cutoff errors are controlled uniformly on compact physical
time intervals, and tightness gives a common modulus of continuity
on compact sets of polygons.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set Finset OrientedLines.Analysis
open scoped Topology NNReal ENNReal OrientedLines.Whitt
namespace OrientedLines

local instance clockCouplingPositivePeriod : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Projection onto the unit interval, used to define polygon evaluation
even before the eventual clock bound holds. -/
noncomputable def clampUnitTime (t : ℝ) : UnitTime :=
  ⟨max 0 (min t 1), le_max_left _ _, max_le (by norm_num) (min_le_right _ _)⟩

theorem continuous_clampUnitTime : Continuous clampUnitTime :=
  (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _

theorem clampUnitTime_of_mem {t : ℝ} (ht : t ∈ UnitTime) :
    clampUnitTime t = ⟨t,ht⟩ := by
  apply Subtype.ext
  exact (congrArg (max 0) (min_eq_left ht.2)).trans (max_eq_right ht.1)

private theorem polygon_at_grid {Ω : Type*} {K k : ℕ} (hK : 0 < K) (hk : k ≤ K)
    (d : ℕ → Ω → ℝ) (p : Ω) :
    Whitt.arrayPolygon K d p (clampUnitTime ((k:ℝ)/(K:ℝ))) =
      ∑ j ∈ Finset.range k, d j p := by
  have hK' : 0 < (K:ℝ) := by exact_mod_cast hK
  have hk' : (k:ℝ) ≤ K := by exact_mod_cast hk
  rw [clampUnitTime_of_mem ⟨by positivity,(div_le_one hK').2 hk'⟩, Whitt.arrayPolygon_apply]
  simp only
  rw [mul_div_cancel₀ _ hK'.ne', Nat.floor_natCast]
  split_ifs <;> simp

private theorem ae_free_original_eq_martingale :
    ∀ᵐ ω ∂environmentLaw 1, ∀ n k : ℕ, ∀ a : Axis, a ≠ 0 → ∀ p : Skeleton,
      axialDyadicMartingale n ω a k p = (walkState 0 p k a : ℝ) := by
  let i : OrientedAxis 1 := ⟨0, by decide⟩
  have h := ae_all_iff.2 fun n : ℕ =>
    ae_correctedSkeleton_decomposition i rfl (ballComplCutoff (T := 2 * Real.pi)
      (fun _ : {j : Axis // j ≠ 0} => by norm_num : ∀ _ : {j : Axis // j ≠ 0}, 0 < (1 / 2 : ℝ))
      (inv_pos.mpr (zero_lt_one.trans_le (axialDyadicRadius_ge_one n))))
  filter_upwards [h] with ω hω n k a ha p
  simpa only [axialDyadicMartingale, axialCorrectorAt, i, ha, if_false, add_zero] using hω n a k p

theorem dyadicMartingale_sum_at_prefix (ω : Environment 1) (H n k : ℕ)
    (a : Axis) (p : Skeleton) :
    ∑ j ∈ Finset.range k, (vectorMartingaleArray ω H a).d n j p =
      (vectorArrayScale H a n)⁻¹ * axialDyadicMartingale n ω a k p := by
  induction k with
  | zero =>
    simp only [axialDyadicMartingale, correctedSkeletonMartingale, skeletonRewardMartingale,
      Finset.range_zero, Finset.sum_empty, mul_zero]
  | succ k ih =>
    rw [Finset.sum_range_succ, ih]
    simp only [vectorMartingaleArray, dyadicMartingaleArray, dyadicMartingaleIncrement]
    ring

/-- Original walk, scaled by the divisors of the polygon with horizon (H). -/
noncomputable def originalWalkForPolygon (H n : ℕ) (p : WalkSpace) (t : ℝ) (a : Axis) : ℝ :=
  (vectorArrayScale H a n)⁻¹ * (continuousPath 0 p ((2:ℝ)^n*t) a : ℝ)

/-- Corrected polygon run at a deterministic physical time. -/
noncomputable def clockDetPolygon (ω : Environment 1) (H n : ℕ) (p : WalkSpace) (t : ℝ) :
    Axis → ℝ :=
  vectorSkeletonPolygon ω H n p.2 (clampUnitTime (t/(H:ℝ)))

/-- The same polygon evaluated at the original jump count (clipped at its
right endpoint only to define it for every path and every index). -/
noncomputable def clockRandomPolygon (ω : Environment 1) (H n : ℕ) (p : WalkSpace) (t : ℝ) :
    Axis → ℝ :=
  vectorSkeletonPolygon ω H n p.2
    (clampUnitTime (((realizedJumpClock p.1).count ((2:ℝ)^n*t) : ℝ) / (axialArrayLength H n:ℝ)))

private theorem ae_clock_grid_le {H : ℕ} {M : ℝ} (hM : 0 ≤ M) (hMH : M < (H:ℝ))
    (ω : Environment 1) :
    ∀ᵐ p ∂quenchedLaw ω 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 M,
      (realizedJumpClock p.1).count ((2:ℝ)^n*t) ≤ axialArrayLength H n := by
  have h := ae_quenched_clock_count_uniform ω 0
  have hT : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [h] with p hp
  have he := hT.eventually (hp M hM (3*((H:ℝ)-M)) (by positivity))
  filter_upwards [he] with n hn t ht
  have hh := (abs_lt.1 (hn t ht)).2
  have hc : ((realizedJumpClock p.1).count ((2:ℝ)^n*t) : ℝ) / (2:ℝ)^n ≤ 3*(H:ℝ) := by
    linarith only [hh, ht.2]
  have hh' := (div_le_iff₀ (by positivity : 0 < (2:ℝ)^n)).1 hc
  have hhh : ((realizedJumpClock p.1).count ((2:ℝ)^n*t) : ℝ) ≤ (axialArrayLength H n:ℝ) := by
    simpa only [axialArrayLength, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow] using hh'
  exact_mod_cast hhh

private theorem ae_clock_time_near {H : ℕ} (hH : 0 < H) {M : ℝ} (hM : 0 ≤ M)
    (hMH : M < (H:ℝ)) (ω : Environment 1) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᵐ p ∂quenchedLaw ω 0, ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 M,
      dist (clampUnitTime (((realizedJumpClock p.1).count ((2:ℝ)^n*t) : ℝ) /
        (axialArrayLength H n:ℝ))) (clampUnitTime (t/(H:ℝ))) < δ := by
  have hT : Tendsto (fun n : ℕ => (2:ℝ)^n) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [ae_quenched_clock_count_uniform ω 0, ae_clock_grid_le hM hMH ω] with p hp hg
  filter_upwards [hT.eventually (hp M hM (δ*(3*(H:ℝ))) (by positivity)),hg] with n hn hk t ht
  have hK : 0 < axialArrayLength H n := by unfold axialArrayLength; positivity
  have hK' : 0 < (axialArrayLength H n:ℝ) := by exact_mod_cast hK
  have hle : ((realizedJumpClock p.1).count ((2:ℝ)^n*t) : ℝ) ≤ axialArrayLength H n := by
    exact_mod_cast hk t ht
  have ht' : t ≤ (H:ℝ) := ht.2.trans hMH.le
  rw [clampUnitTime_of_mem ⟨by positivity, (div_le_one hK').2 hle⟩,
    clampUnitTime_of_mem ⟨by exact div_nonneg ht.1 (by positivity), (div_le_one (by positivity)).2 ht'⟩]
  change |((realizedJumpClock p.1).count ((2:ℝ)^n*t) : ℝ) / (axialArrayLength H n:ℝ) - t/(H:ℝ)| < δ
  have he : ((realizedJumpClock p.1).count ((2:ℝ)^n*t) : ℝ) / (axialArrayLength H n:ℝ) - t/(H:ℝ) =
      (((realizedJumpClock p.1).count ((2:ℝ)^n*t) : ℝ) / (2:ℝ)^n - 3*t) / (3*(H:ℝ)) := by
    simp only [axialArrayLength, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    field_simp [show (H:ℝ) ≠ 0 by positivity,show (2:ℝ)^n ≠ 0 by positivity]
  rw [he, abs_div, abs_of_nonneg (by positivity : 0 ≤ 3*(H:ℝ)), div_lt_iff₀ (by positivity)]
  exact hn t ht

private theorem ae_random_polygon_approx {H : ℕ} (hH : 0 < H) {M : ℝ} (hM : 0 ≤ M)
    (hMH : M < (H:ℝ)) :
    ∀ᵐ ω ∂environmentLaw 1, ∀ᵐ p ∂quenchedLaw ω 0, ∀ ε > (0:ℝ),
      ∀ᶠ n : ℕ in atTop, ∀ t ∈ Icc 0 M,
        dist (originalWalkForPolygon H n p t) (clockRandomPolygon ω H n p t) ≤ ε := by
  filter_upwards [ae_quenched_axial_walk_martingale_approx, ae_free_original_eq_martingale]
    with ω hax hfree
  filter_upwards [hax, ae_clock_grid_le hM hMH ω] with p hax' hg ε hε
  have hσ : 0 < Real.sqrt (axialVarianceFactor H) := Real.sqrt_pos.2 (axialVarianceFactor_pos hH)
  filter_upwards [hax' M hM (ε*Real.sqrt (axialVarianceFactor H)) (mul_pos hε hσ), hg]
    with n hn hk t ht
  let k := (realizedJumpClock p.1).count ((2:ℝ)^n*t)
  have hK : 0 < axialArrayLength H n := by unfold axialArrayLength; positivity
  apply (dist_pi_le_iff hε.le).2
  intro a
  unfold originalWalkForPolygon clockRandomPolygon vectorSkeletonPolygon
  change dist ((vectorArrayScale H a n)⁻¹ * (walkState 0 p.2 k a:ℝ))
    (Whitt.arrayPolygon (axialArrayLength H n) ((vectorMartingaleArray ω H a).d n) p.2
      (clampUnitTime ((k:ℝ)/(axialArrayLength H n:ℝ)))) ≤ ε
  rw [polygon_at_grid hK (hk t ht), dyadicMartingale_sum_at_prefix, Real.dist_eq, ← mul_sub, abs_mul]
  by_cases ha : a = 0
  · subst a
    simp only [vectorArrayScale, if_true]
    have hp := axialArrayScale_pos hH n
    rw [abs_of_pos (inv_pos.2 hp), ← div_eq_inv_mul, div_le_iff₀ hp]
    exact (hn t ht).le.trans_eq (by unfold axialArrayScale; ring)
  · rw [hfree n k a ha, sub_self, abs_zero, mul_zero]
    exact hε.le

private theorem compact_polygon_modulus {K : Set UnitVectorPath} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > (0:ℝ), ∀ y ∈ K, ∀ s t : UnitTime, dist s t < δ → dist (y s) (y t) < ε := by
  let f : UnitVectorPath × UnitTime → (Axis → ℝ) := fun p => p.1 p.2
  have hf : Continuous f := continuous_eval
  have hu := (hK.prod isCompact_univ).uniformContinuousOn_of_continuous hf.continuousOn
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.1 hu ε hε
  refine ⟨δ,hδ,fun y hy s t hst => ?_⟩
  apply h (y,s) ⟨hy,mem_univ _⟩ (y,t) ⟨hy,mem_univ _⟩
  change max (dist y y) (dist s t) < δ
  exact max_lt (by simpa only [dist_self] using hδ) hst

theorem measurable_clockDetPolygon_eval (ω : Environment 1) (H n : ℕ) (t : ℝ) :
    Measurable (fun p => clockDetPolygon ω H n p t) :=
  (continuous_eval_const (clampUnitTime (t/(H:ℝ)))).measurable.comp
    ((measurable_vectorSkeletonPolygon ω H n).comp measurable_snd)

theorem measurable_originalWalkForPolygon_eval (H n : ℕ) (t : ℝ) :
    Measurable (fun p => originalWalkForPolygon H n p t) := by
  apply measurable_pi_lambda
  intro a
  exact measurable_const.mul ((measurable_of_countable (fun x : Lattice => (x a : ℝ))).comp
    (measurable_continuousPath 0 ((2:ℝ)^n*t)))

private theorem measurableSet_clock_random_error (ω : Environment 1) (H n : ℕ) (M ε : ℝ) :
    MeasurableSet {p : WalkSpace | ∃ t ∈ Icc 0 M,
      ε < dist (originalWalkForPolygon H n p t) (clockRandomPolygon ω H n p t)} := by
  apply measurableSet_clock_uniform_test ((2:ℝ)^n) (by positivity) M ε
    (fun p k _ => dist (fun a => (vectorArrayScale H a n)⁻¹ * (walkState 0 p.2 k a:ℝ))
      (vectorSkeletonPolygon ω H n p.2 (clampUnitTime ((k:ℝ)/(axialArrayLength H n:ℝ)))))
  · intro k t
    apply Measurable.dist
    · apply measurable_pi_lambda
      intro a
      exact measurable_const.mul ((measurable_of_countable (fun x : Lattice => (x a:ℝ))).comp
        ((measurable_walkState 0 k).comp measurable_snd))
    · exact (continuous_eval_const _).measurable.comp
        ((measurable_vectorSkeletonPolygon ω H n).comp measurable_snd)
  · exact fun _ _ => continuous_const

private theorem measurableSet_clock_time_error (H n : ℕ) (M δ : ℝ) :
    MeasurableSet {p : WalkSpace | ∃ t ∈ Icc 0 M,
      δ < dist (clampUnitTime (((realizedJumpClock p.1).count ((2:ℝ)^n*t) : ℝ) /
        (axialArrayLength H n:ℝ))) (clampUnitTime (t/(H:ℝ)))} := by
  apply measurableSet_clock_uniform_test ((2:ℝ)^n) (by positivity) M δ
    (fun p k t => dist (clampUnitTime ((k:ℝ)/(axialArrayLength H n:ℝ))) (clampUnitTime (t/(H:ℝ))))
  · exact fun _ _ => measurable_const
  · intro p k
    exact continuous_const.dist (continuous_clampUnitTime.comp (continuous_id.div_const _))

theorem ae_vector_polygon_tight {H : ℕ} (hH : 0 < H) :
    ∀ᵐ ω ∂environmentLaw 1,
      IsTightMeasureSet (Set.range fun n => (skeletonLaw ω 0).map (vectorSkeletonPolygon ω H n)) := by
  filter_upwards [ae_quenched_vector_predictable_covariance hH,
    ae_quenched_vector_lindeberg hH] with ω hQ hL
  apply vectorPolygon_tight
  intro a
  refine Whitt.isTightMeasureSet_arrayPolygon_of_martingaleDifference
    (tendsto_axialArrayLength hH) (vectorMartingaleArray ω H a).adapted
    (vectorMartingaleArray ω H a).mgdiff (vectorMartingaleArray ω H a).memLp
    (fun t ht => ?_) ((vectorMartingaleArray ω H a).smallSteps_of_lindeberg (hL a))
  simpa only [vectorCondCov_diag, if_true, axialArrayPrefix, Whitt.Scalar.MartDiffArray.condVar,
    vectorMartingaleArray, dyadicMartingaleArray] using hQ a a t ht.1

/-- The actual rescaled walk and deterministically run skeleton polygon can be
coupled uniformly in probability on each compact interval before the end of
the polygon horizon. This is under the original product law of gaps and choices. -/
theorem ae_quenched_vector_clock_coupling {H : ℕ} (hH : 0 < H) {M : ℝ} (hM : 0 ≤ M)
    (hMH : M < (H:ℝ)) :
    ∀ᵐ ω ∂environmentLaw 1, ∀ ε > (0:ℝ),
      Tendsto (fun n => (quenchedLaw ω 0) {p | ∃ t ∈ Icc 0 M,
        ε < dist (originalWalkForPolygon H n p t) (clockDetPolygon ω H n p t)})
        atTop (𝓝 0) := by
  filter_upwards [ae_vector_polygon_tight hH, ae_random_polygon_approx hH hM hMH] with ω htight hR ε hε
  let P := quenchedLaw ω 0
  let Y n (p : WalkSpace) := vectorSkeletonPolygon ω H n p.2
  rw [tendsto_order]
  refine ⟨fun e he => (not_lt_of_ge zero_le he).elim, fun e he => ?_⟩
  by_cases htop : e = ∞
  · subst e
    exact Eventually.of_forall fun _ => measure_lt_top _ _
  have he' : 0 < e/2 := ENNReal.div_pos he.ne' (by simp)
  obtain ⟨K,hK,hprob⟩ := isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 htight (e/2) he'
  obtain ⟨δ,hδ,hm⟩ := compact_polygon_modulus hK (show 0 < ε/3 by positivity)
  let E₁ n := {p : WalkSpace | ∃ t ∈ Icc 0 M,
    ε/3 < dist (originalWalkForPolygon H n p t) (clockRandomPolygon ω H n p t)}
  let E₂ n := {p : WalkSpace | ∃ t ∈ Icc 0 M,
    δ/2 < dist (clampUnitTime (((realizedJumpClock p.1).count ((2:ℝ)^n*t) : ℝ) /
      (axialArrayLength H n:ℝ))) (clampUnitTime (t/(H:ℝ)))}
  have h₁ := tendsto_measure_of_ae_eventually_notMem P E₁
    (fun n => measurableSet_clock_random_error ω H n M _) (by
      filter_upwards [hR] with p hp
      filter_upwards [hp (ε/3) (by positivity)] with n hn h
      obtain ⟨t,ht,he⟩ := h
      exact (not_lt_of_ge (hn t ht)) he)
  have h₂ := tendsto_measure_of_ae_eventually_notMem P E₂
    (fun n => measurableSet_clock_time_error H n M _) (by
      filter_upwards [ae_clock_time_near hH hM hMH ω (δ := δ/2) (by positivity)] with p hp
      filter_upwards [hp] with n hn h
      obtain ⟨t,ht,he⟩ := h
      exact (not_lt_of_ge (hn t ht).le) he)
  have h₃ (n : ℕ) : P (Y n ⁻¹' Kᶜ) ≤ e/2 := by
    have hmp := measurePreserving_snd (μ := gapLaw) (ν := skeletonLaw ω 0)
    have hm' : Measurable (Y n) := (measurable_vectorSkeletonPolygon ω H n).comp measurable_snd
    have hEq : P.map (Y n) = (skeletonLaw ω 0).map (vectorSkeletonPolygon ω H n) := by
      change (gapLaw.prod (skeletonLaw ω 0)).map (vectorSkeletonPolygon ω H n ∘ Prod.snd) = _
      rw [← Measure.map_map (measurable_vectorSkeletonPolygon ω H n) measurable_snd, hmp.map_eq]
    rw [← Measure.map_apply hm' hK.isClosed.measurableSet.compl, hEq]
    exact hprob _ (Set.mem_range_self n)
  have hsub (n : ℕ) : {p : WalkSpace | ∃ t ∈ Icc 0 M,
      ε < dist (originalWalkForPolygon H n p t) (clockDetPolygon ω H n p t)} ⊆
        E₁ n ∪ E₂ n ∪ Y n ⁻¹' Kᶜ := by
    rintro p ⟨t,ht,hbad⟩
    by_contra h
    simp only [Set.mem_union, Set.mem_preimage, Set.mem_compl_iff, not_or, not_not] at h
    have he₁ : dist (originalWalkForPolygon H n p t) (clockRandomPolygon ω H n p t) ≤ ε/3 :=
      le_of_not_gt fun hh => h.1.1 ⟨t,ht,hh⟩
    have he₂ : dist (clockRandomPolygon ω H n p t) (clockDetPolygon ω H n p t) < ε/3 :=
      hm (Y n p) h.2 _ _ (lt_of_le_of_lt (le_of_not_gt fun hh => h.1.2 ⟨t,ht,hh⟩) (half_lt_self hδ))
    have hu := (dist_triangle (originalWalkForPolygon H n p t) (clockRandomPolygon ω H n p t)
      (clockDetPolygon ω H n p t)).trans (add_le_add he₁ he₂.le)
    linarith only [hu,hbad,hε]
  have hehalf : e/2 < e := (ENNReal.div_lt_iff (Or.inl (by norm_num)) (Or.inl (by simp))).2 (by
    simpa only [one_mul, mul_comm (2:ℝ≥0∞) e] using ENNReal.mul_lt_mul_left he.ne' htop (show (1:ℝ≥0∞)<2 by norm_num))
  have hh : Tendsto (fun n => P (E₁ n) + P (E₂ n) + e/2) atTop (𝓝 (e/2)) := by
    simpa only [zero_add] using (h₁.add h₂).add_const (e/2)
  filter_upwards [(tendsto_order.1 hh).2 e hehalf] with n hn
  exact lt_of_le_of_lt ((measure_mono (hsub n)).trans ((measure_union_le _ _).trans
    (add_le_add (measure_union_le _ _) (h₃ n)))) hn

end OrientedLines
