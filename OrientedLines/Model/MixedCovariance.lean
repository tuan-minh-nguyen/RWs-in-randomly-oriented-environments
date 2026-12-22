module
public import OrientedLines.Model.CurrentTheorem
public import OrientedLines.Model.WalkReflection

/-! # Covariance convergence for the two- and three-direction models -/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology
namespace OrientedLines

theorem covariance_annealed_scaled (m : LineModel) (T : ℝ≥0) (i j : Axis) :
    cov[fun p : Environment m.dfix×WalkSpace=>scaledPath (spatialScale m.dfix m.logExponent T) T p.2 1 i,
        fun p : Environment m.dfix×WalkSpace=>scaledPath (spatialScale m.dfix m.logExponent T) T p.2 1 j;
        annealedLaw m.dfix 0] =
      (spatialScale m.dfix m.logExponent T i)⁻¹ *
        ((spatialScale m.dfix m.logExponent T j)⁻¹ *
        (∫ p : Environment m.dfix×WalkSpace,
          (continuousPath 0 p.2 T i:ℝ)*(continuousPath 0 p.2 T j:ℝ) ∂annealedLaw m.dfix 0)) := by
  simp only [scaledPath_apply,NNReal.coe_one,mul_one]
  rw [covariance_const_mul_left,covariance_const_mul_right,covariance]
  simp only [integral_annealed_continuousPath T.coe_nonneg,sub_zero]

theorem covariance_scaledBrownian (B : StandardBrownianModel) (σ : Axis→ℝ) (i j : Axis) :
    cov[fun w=>B.scaledPath σ w 1 i,fun w=>B.scaledPath σ w 1 j; B.P] =
      if i=j then (σ i)^2 else 0 := by
  simp only [StandardBrownianModel.scaledPath_apply]
  rw [covariance_const_mul_left,covariance_const_mul_right,B.isStandard.covariance,min_self]
  by_cases h : i=j
  · subst j; simp [pow_two]
  · simp [h]

theorem mixed_annealed_scaled_covariance_tendsto (m : LineModel) (hm : m=LineModel.two∨m=LineModel.three)
    (B : StandardBrownianModel) (i j : Axis) :
    Tendsto (fun T : ℝ≥0=>
      cov[fun p : Environment m.dfix×WalkSpace=>scaledPath (spatialScale m.dfix m.logExponent T) T p.2 1 i,
          fun p : Environment m.dfix×WalkSpace=>scaledPath (spatialScale m.dfix m.logExponent T) T p.2 1 j;
          annealedLaw m.dfix 0]) atTop
      (𝓝 cov[fun w=>B.scaledPath m.limitCoeff w 1 i,
             fun w=>B.scaledPath m.limitCoeff w 1 j;B.P]) := by
  rw [covariance_scaledBrownian]
  by_cases hij : i=j
  · subst j
    simp only [if_true]
    have hd : m.dfix=2∨m.dfix=3 := by rcases hm with rfl|rfl <;> simp [LineModel.dfix]
    have hg : m.logExponent=1/iterationPower m.dfix := by rcases hm with rfl|rfl <;> norm_num [LineModel.dfix,LineModel.logExponent,iterationPower]
    have hσ : m.limitCoeff=mixedLimitDeviation m.dfix := by
      rcases hm with rfl|rfl
      · exact mixedLimitDeviation_two.symm
      · exact mixedLimitDeviation_three.symm
    rw [hσ]
    have hσ₂ : (mixedLimitDeviation m.dfix i)^2=mixedLimitCovariance m.dfix i i := by
      simpa only [if_true] using mixedLimitDeviation_sq m.dfix i i
    rw [hσ₂, mixedLimitCovariance,if_pos rfl]
    by_cases hi : i.val<m.dfix
    · rw [if_pos hi]
      have hh := (tendsto_mixed_normalized_walk_coordinate_sq hd 107 le_rfl i hi).comp
        (NNReal.tendsto_coe_atTop.2 (show Tendsto id atTop atTop from tendsto_id))
      refine hh.congr' ?_
      filter_upwards [eventually_gt_atTop (1:ℝ≥0)] with T hT
      have hT' : (1:ℝ)<T := by exact_mod_cast hT
      rw [covariance_annealed_scaled,spatialScale,if_pos hi,hg,←mul_assoc,←pow_two,inv_pow,
        Real.sq_sqrt (mul_nonneg T.coe_nonneg (Real.rpow_nonneg (Real.log_nonneg hT'.le) _))]
      simp only [Function.comp_apply,id_eq,pow_two,div_eq_mul_inv]
      ring
    · rw [if_neg hi]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_gt_atTop (1:ℝ≥0)] with T hT
      have hT' : (0:ℝ)<T := by exact_mod_cast zero_lt_one.trans hT
      rw [covariance_annealed_scaled,spatialScale,if_neg hi,←mul_assoc,←pow_two,inv_pow,Real.sq_sqrt hT'.le]
      simp_rw [←pow_two]
      rw [integral_freeCoordinate_sq i (Nat.le_of_not_gt hi) hT'.le,inv_mul_cancel₀ hT'.ne']
  · rw [if_neg hij]
    refine tendsto_const_nhds.congr (fun T=>?_ )
    rw [covariance_annealed_scaled,integral_walk_cross_eq_zero i j hij T.coe_nonneg,mul_zero,mul_zero]

theorem annealed_scaled_covariance_tendsto (m : LineModel) (B : StandardBrownianModel) (i j : Axis) :
    Tendsto (fun T : ℝ≥0=>
      cov[fun p : Environment m.dfix×WalkSpace=>scaledPath (spatialScale m.dfix m.logExponent T) T p.2 1 i,
          fun p : Environment m.dfix×WalkSpace=>scaledPath (spatialScale m.dfix m.logExponent T) T p.2 1 j;
          annealedLaw m.dfix 0]) atTop
      (𝓝 cov[fun w=>B.scaledPath m.limitCoeff w 1 i,
             fun w=>B.scaledPath m.limitCoeff w 1 j;B.P]) := by
  cases m
  · exact oneDirection_annealed_scaled_covariance_tendsto B i j
  · exact mixed_annealed_scaled_covariance_tendsto _ (Or.inl rfl) B i j
  · exact mixed_annealed_scaled_covariance_tendsto _ (Or.inr rfl) B i j

/-- The path limits together with the stronger covariance conclusion of the
earlier version of Theorem 1.1. Covariance convergence itself is unconditional. -/
theorem invariance_principle_with_covariance (W : ContinuousTimeWhitt) (m : LineModel)
    (B : StandardBrownianModel) :
    (∀ᵐ ω ∂environmentLaw m.dfix,
      TendstoInDistribution (fun T : ℝ≥0=>scaledPath (spatialScale m.dfix m.logExponent T) T)
        atTop (B.scaledPath m.limitCoeff) (fun _=>quenchedLaw ω 0) B.P) ∧
    TendstoInDistribution
      (fun T : ℝ≥0=>fun p : Environment m.dfix×WalkSpace=>scaledPath (spatialScale m.dfix m.logExponent T) T p.2)
      atTop (B.scaledPath m.limitCoeff) (fun _=>annealedLaw m.dfix 0) B.P ∧
    (∀ (T : ℝ≥0) (i : Axis),MemLp
      (fun p : Environment m.dfix×WalkSpace=>scaledPath (spatialScale m.dfix m.logExponent T) T p.2 1 i)
      2 (annealedLaw m.dfix 0)) ∧
    ∀ i j : Axis,Tendsto (fun T : ℝ≥0=>
      cov[fun p : Environment m.dfix×WalkSpace=>scaledPath (spatialScale m.dfix m.logExponent T) T p.2 1 i,
          fun p : Environment m.dfix×WalkSpace=>scaledPath (spatialScale m.dfix m.logExponent T) T p.2 1 j;
          annealedLaw m.dfix 0]) atTop
      (𝓝 cov[fun w=>B.scaledPath m.limitCoeff w 1 i,
             fun w=>B.scaledPath m.limitCoeff w 1 j;B.P]) :=
  ⟨ae_quenched_invariance_principle W m B,annealed_invariance_principle W m B,
    memLp_two_scaledPath_statement m,annealed_scaled_covariance_tendsto m B⟩

end OrientedLines
