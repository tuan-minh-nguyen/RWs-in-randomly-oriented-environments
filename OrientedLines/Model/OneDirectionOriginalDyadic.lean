module

public import OrientedLines.Model.OneDirectionHalfLinePolygon
import OrientedLines.Model.ClockUniformEvents

/-! # The original walk at dyadic physical time -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology NNReal ENNReal OrientedLines.Whitt
namespace OrientedLines

/-- The vector walk with the unit-variance dyadic divisors used in the proof. -/
noncomputable def originalDyadicPath (n : ℕ) (p : WalkSpace) : SkorokhodSpace (Axis → ℝ) :=
  SkorokhodSpace.ofCadlag (fun t a =>
    (vectorArrayScale 1 a n)⁻¹ * (continuousPath 0 p t a:ℝ))
    ((isCadlagPath_continuousPath 0 p).map_of_discrete
      (fun x a => (vectorArrayScale 1 a n)⁻¹ * (x a:ℝ))) ((2:ℝ≥0)^n)

@[simp]
theorem originalDyadicPath_apply (n : ℕ) (p : WalkSpace) (t : ℝ≥0) :
    originalDyadicPath n p t = originalWalkForPolygon 1 n p t := rfl

theorem measurable_originalDyadicPath_eval (n : ℕ) (t : ℝ≥0) :
    Measurable (fun p : WalkSpace => originalDyadicPath n p t) :=
  measurable_originalWalkForPolygon_eval 1 n t

theorem measurableSet_original_dyadic_coupling (ω : Environment 1) (H n : ℕ) (δ : ℝ) :
    MeasurableSet {p : WalkSpace | ∃ t ≤ (H:ℝ≥0), δ < dist (originalDyadicPath n p t)
      (halfLineVectorPolygon ω n p.2 t)} := by
  have hh := measurableSet_clock_uniform_test ((2:ℝ)^n) (by positivity) (H:ℝ) δ
    (fun p k t => dist (fun a => (vectorArrayScale 1 a n)⁻¹ * (walkState 0 p.2 k a:ℝ))
      (halfLineVectorPolygon ω n p.2 t.toNNReal))
    (fun k t => by
      apply Measurable.dist
      · apply measurable_pi_lambda
        intro a
        exact measurable_const.mul ((measurable_of_countable fun x : Lattice => (x a:ℝ)).comp
          ((measurable_walkState 0 k).comp measurable_snd))
      · exact (continuous_eval_const _).measurable.comp
          ((measurable_halfLineVectorPolygon ω n).comp measurable_snd))
    (fun p k => continuous_const.dist ((halfLineVectorPolygon ω n p.2).continuous.comp
      continuous_real_toNNReal))
  convert hh using 1
  ext p
  constructor
  · rintro ⟨t,ht,hd⟩
    exact ⟨t, ⟨NNReal.coe_nonneg _, by exact_mod_cast ht⟩, by
      rw [Real.toNNReal_coe]
      exact hd⟩
  · rintro ⟨t,ht,hd⟩
    refine ⟨⟨t,ht.1⟩, ?_, ?_⟩
    · exact_mod_cast ht.2
    · rw [show t.toNNReal = (⟨t,ht.1⟩ : ℝ≥0) from NNReal.eq (Real.coe_toNNReal _ ht.1)] at hd
      exact hd

private theorem originalWalkForPolygon_factor {H : ℕ} (hH : 0 < H) (n : ℕ)
    (p : WalkSpace) (t : ℝ) :
    originalWalkForPolygon 1 n p t = Real.sqrt (H:ℝ) • originalWalkForPolygon H n p t := by
  funext a
  unfold originalWalkForPolygon
  rw [Pi.smul_apply,smul_eq_mul,vectorArrayScale_factor H a n,mul_inv]
  have h : Real.sqrt (H:ℝ) * (Real.sqrt (H:ℝ))⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
  linear_combination (vectorArrayScale 1 a n)⁻¹ * (continuousPath 0 p ((2:ℝ)^n*t) a:ℝ) * (-h)

theorem ae_originalDyadic_uniform_coupling :
    ∀ᵐ ω ∂environmentLaw 1, ∀ H : ℕ, ∀ δ > (0:ℝ),
      Tendsto (fun n => (quenchedLaw ω 0) {p | ∃ t ≤ (H:ℝ≥0), δ <
        dist (originalDyadicPath n p t) (halfLineVectorPolygon ω n p.2 t)}) atTop (𝓝 0) := by
  have h := ae_all_iff.2 fun H : ℕ => ae_quenched_vector_clock_coupling (Nat.succ_pos H)
    (M := (H:ℝ)) (by positivity) (by push_cast; linarith)
  filter_upwards [h] with ω hω H δ hδ
  let a := Real.sqrt ((H+1:ℕ):ℝ)
  have ha : 0 < a := by dsimp [a]; positivity
  have hl := hω H (δ/a) (div_pos hδ ha)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hl
    (fun _ => zero_le) fun n => measure_mono ?_
  rintro p ⟨t,ht,he⟩
  have ht' : (t:ℝ) ≤ (H:ℝ) := by exact_mod_cast ht
  refine ⟨t, ⟨by positivity,ht'⟩, ?_⟩
  have hh : halfLineVectorPolygon ω n p.2 t = a • clockDetPolygon ω (H+1) n p t := by
    funext b
    exact halfLinePolygonEval_eq (Nat.succ_pos H) ω n p.2 t (by push_cast; linarith only [ht']) b
  rw [originalDyadicPath_apply,originalWalkForPolygon_factor (Nat.succ_pos H),hh,
    dist_smul₀, Real.norm_of_nonneg ha.le] at he
  exact (div_lt_iff₀ ha).2 (mul_comm a _ ▸ he)

set_option backward.isDefEq.respectTransparency.types false in
theorem ae_quenched_halfLineVectorPolygon_under_walk (M : StandardBrownianModel) :
    ∀ᵐ ω ∂environmentLaw 1,
      TendstoInDistribution (fun n (p : WalkSpace) => halfLineVectorPolygon ω n p.2)
        atTop (brownianHalfLine M) (fun _ => quenchedLaw ω 0) M.P := by
  filter_upwards [ae_quenched_halfLineVectorPolygon M] with ω hω
  have hm := measurePreserving_snd (μ := gapLaw) (ν := skeletonLaw ω 0)
  have hY (n : ℕ) : Measurable (fun p : WalkSpace => halfLineVectorPolygon ω n p.2) :=
    (measurable_halfLineVectorPolygon ω n).comp measurable_snd
  refine ⟨fun n => (hY n).aemeasurable,hω.aemeasurable_limit,?_⟩
  have he (n : ℕ) : (quenchedLaw ω 0).map (fun p : WalkSpace => halfLineVectorPolygon ω n p.2) =
      (skeletonLaw ω 0).map (halfLineVectorPolygon ω n) := by
    change (gapLaw.prod (skeletonLaw ω 0)).map (halfLineVectorPolygon ω n ∘ Prod.snd) = _
    rw [← Measure.map_map (measurable_halfLineVectorPolygon ω n) measurable_snd,hm.map_eq]
  convert! hω.tendsto using 2 with n
  exact ProbabilityMeasure.toMeasure_injective (he n)

/-- Joint finite-dimensional convergence of the actual oriented walk, with
the original clock under its quenched law. -/
theorem ae_quenched_originalDyadic_fdd (M : StandardBrownianModel) :
    ∀ᵐ ω ∂environmentLaw 1, ∀ I : Finset ℝ≥0,
      TendstoInDistribution (fun n p (t : I) => originalDyadicPath n p t)
        atTop (fun w (t : I) => brownianHalfLine M w t) (fun _ => quenchedLaw ω 0) M.P := by
  filter_upwards [ae_originalDyadic_uniform_coupling,
    ae_quenched_halfLineVectorPolygon_under_walk M] with ω hnear hY I
  let f (p : C(ℝ≥0,Axis → ℝ)) (t : I) := p t
  have hc : Continuous f := continuous_pi fun t => continuous_eval_const (t:ℝ≥0)
  let X n (p : WalkSpace) (t : I) := originalDyadicPath n p t
  let Y n (p : WalkSpace) (t : I) := halfLineVectorPolygon ω n p.2 t
  change TendstoInDistribution X _ _ _ _
  refine tendstoInDistribution_of_tendstoInMeasure_sub X _ (hY.continuous_comp hc) ?_ ?_
  · rw [tendstoInMeasure_iff_norm]
    intro ε hε
    obtain ⟨H,hH⟩ := exists_nat_gt (((I.sup id : ℝ≥0) : ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hnear H (ε/2) (by positivity)) (fun _ => zero_le) fun n => measure_mono ?_
    intro p hp
    by_contra h
    change ε ≤ ‖(X n - Y n) p - (0 : I → Axis → ℝ)‖ at hp
    rw [sub_zero] at hp
    apply (not_lt_of_ge hp)
    refine ((pi_norm_le_iff_of_nonneg (by positivity)).2 fun t => ?_).trans_lt (half_lt_self hε)
    have ht : (t:ℝ≥0) ≤ H := (Finset.le_sup (f := id) t.2).trans (by exact_mod_cast hH.le)
    have hh : dist (originalDyadicPath n p t) (halfLineVectorPolygon ω n p.2 t) ≤ ε/2 :=
      le_of_not_gt fun he => h ⟨t,ht,he⟩
    simpa only [X,Y,Pi.sub_apply,dist_eq_norm] using hh
  · intro n
    exact (measurable_pi_lambda _ fun t : I => measurable_originalDyadicPath_eval n t).aemeasurable

end OrientedLines
