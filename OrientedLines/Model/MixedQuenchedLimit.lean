module
public import OrientedLines.Model.ContinuousTimeWhitt
public import OrientedLines.Model.QuenchedUniformApproximation

/-! # Dyadic quenched path convergence conditional on the cited continuous-time FCLT -/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Set Finset WithLp
open scoped ENNReal NNReal Topology OrientedLines
namespace OrientedLines
open Discrete Analysis
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}

noncomputable def mixedLimitDeviation (dfix : ℕ) (i : Axis) : ℝ :=
  Real.sqrt (mixedLimitCovariance dfix i i)

theorem mixedLimitDeviation_sq (dfix : ℕ) (i j : Axis) :
    (if i=j then (mixedLimitDeviation dfix i)^2 else 0)=mixedLimitCovariance dfix i j := by
  by_cases hij : i=j
  · subst j
    have h : 0≤mixedLimitCovariance dfix i i := by unfold mixedLimitCovariance;split_ifs <;> positivity
    simp [mixedLimitDeviation,Real.sq_sqrt h]
  · simp [mixedLimitCovariance,hij]

theorem dyadicMixedCovariation_finiteVariation (hd : dfix=2∨dfix=3) (A n : ℕ)
    (ω : Environment dfix) (θ : DyadicShiftFamily) (i j : Axis) (z : WalkSpace) :
    dyadicMixedCovariation hd A n ω θ i j 0 z=0 ∧
      ∃ f g : ℝ≥0→ℝ,Monotone f ∧ Monotone g ∧ ∀ t,dyadicMixedCovariation hd A n ω θ i j t z=f t-g t := by
  unfold dyadicMixedCovariation mixedCovariation
  dsimp only
  constructor
  · exact walkOccupation_zero _ _
  · let h : Lattice→ℝ :=
      rewardRate ω (fun x c=>mixedNormalizedReward
        (multiplierPlaquette (dyadicMultipliers dfix
          (dyadicDiffusivity_pos (show 0<dfix by omega) zero_lt_one (mixedCutoffIndex A ((2:ℝ)^n))) zero_lt_one (mixedCutoffIndex A ((2:ℝ)^n))))
        (dyadicDiffusivity (show 0<dfix by omega) zero_lt_one (mixedCutoffIndex A ((2:ℝ)^n)))
        (Real.sqrt ((2:ℝ)^n*(Real.log ((2:ℝ)^n))^(1/iterationPower dfix))) ((2:ℝ)^n)
        (shiftedTranslate x (ω,θ (mixedCutoffIndex A ((2:ℝ)^n)))) c i*
        mixedNormalizedReward
        (multiplierPlaquette (dyadicMultipliers dfix
          (dyadicDiffusivity_pos (show 0<dfix by omega) zero_lt_one (mixedCutoffIndex A ((2:ℝ)^n))) zero_lt_one (mixedCutoffIndex A ((2:ℝ)^n))))
        (dyadicDiffusivity (show 0<dfix by omega) zero_lt_one (mixedCutoffIndex A ((2:ℝ)^n)))
        (Real.sqrt ((2:ℝ)^n*(Real.log ((2:ℝ)^n))^(1/iterationPower dfix))) ((2:ℝ)^n)
        (shiftedTranslate x (ω,θ (mixedCutoffIndex A ((2:ℝ)^n)))) c j)
    let f := fun x=>max (h x) 0
    let g := fun x=>max (-h x) 0
    refine ⟨fun t=>walkOccupation f t z,fun t=>walkOccupation g t z,
      fun _ _ hst=>walkOccupation_mono f (fun _=>le_max_right _ _) hst z,
      fun _ _ hst=>walkOccupation_mono g (fun _=>le_max_right _ _) hst z,?_⟩
    intro t
    change walkOccupation h t z=_
    have he : h=fun x=>f x+(-1)*g x := by
      funext x
      dsimp [f,g]
      by_cases hx : 0≤h x
      · rw [max_eq_left hx,max_eq_right (by linarith)];ring
      · rw [max_eq_right (le_of_not_ge hx),max_eq_left (by linarith)];ring
    rw [he,walkOccupation_add_fun,walkOccupation_const_mul_fun]
    ring

set_option maxHeartbeats 1000000 in
theorem ae_dyadic_mixed_smooth_and_walk (W : ContinuousTimeWhitt)
    (hd : dfix=2∨dfix=3) (A : ℕ) (hA : 107≤A) (B : StandardBrownianModel) :
    ∀ᵐ ω ∂environmentLaw dfix,∃ θ : DyadicShiftFamily,
      TendstoInDistribution (fun n=>dyadicSmoothMartingale hd A n ω θ)
        atTop (scaledBrownianContinuous B (mixedLimitDeviation dfix)) (fun _=>quenchedLaw ω 0) B.P ∧
      IsTightMeasureSet (Set.range fun n=>(quenchedLaw ω 0).map (dyadicSmoothMartingale hd A n ω θ)) ∧
      (∀ H : ℕ,∀ δ>0,Tendsto (fun n=>(quenchedLaw ω 0)
        {z | ∃ t≤(H:ℝ≥0),δ<dist (dyadicMixedWalk dfix n z t) (dyadicSmoothMartingale hd A n ω θ z t)}) atTop (𝓝 0)) := by
  obtain ⟨N,hM⟩ := ae_dyadicMixedMartingale_covariations hd A
  have hDr : ∀ᵐ ω ∂environmentLaw dfix,∀ᵐ θ ∂dyadicShiftLaw,∀ (H : ℕ) (ε : ℚ),0<ε→∀ i,
      Tendsto (fun n=>(quenchedLaw ω 0) (dyadicDriftEvent hd A n ω θ i (H+1:ℕ) ε)) atTop (𝓝 0) := by
    have h (H : ℕ) (ε : ℚ) (i : Axis) : ∀ᵐ ω ∂environmentLaw dfix,∀ᵐ θ ∂dyadicShiftLaw,0<ε→
        Tendsto (fun n=>(quenchedLaw ω 0) (dyadicDriftEvent hd A n ω θ i (H+1:ℕ) ε)) atTop (𝓝 0) := by
      by_cases he : 0<ε
      · filter_upwards [ae_dyadicDriftEvent_zero hd A hA i (H+1:ℕ) (by exact_mod_cast Nat.succ_pos H) (show 0<(ε:ℝ) by exact_mod_cast he)] with ω hω
        filter_upwards [hω] with θ hθ; exact fun _=>hθ
      · filter_upwards with ω
        filter_upwards with θ
        exact fun h=>False.elim (he h)
    have hh := ae_all_iff.2 (fun H=>ae_all_iff.2 (fun ε=>ae_all_iff.2 (fun i=>h H ε i)))
    filter_upwards [hh] with ω hω
    have hθ := ae_all_iff.2 (fun H=>ae_all_iff.2 (fun ε=>ae_all_iff.2 (fun i=>hω H ε i)))
    filter_upwards [hθ] with θ hθ
    exact fun H ε he i=>hθ H ε i he
  have hSp : ∀ᵐ ω ∂environmentLaw dfix,∀ᵐ θ ∂dyadicShiftLaw,∀ (L : ℕ) (ε : ℚ),0<ε→∀ i,
      ∀ᶠ n in atTop,¬dyadicSpatialEvent hd A n ω θ i (L+1:ℕ) ε := by
    have h (L : ℕ) (ε : ℚ) (i : Axis) : ∀ᵐ ω ∂environmentLaw dfix,∀ᵐ θ ∂dyadicShiftLaw,0<ε→
        ∀ᶠ n in atTop,¬dyadicSpatialEvent hd A n ω θ i (L+1:ℕ) ε := by
      by_cases he : 0<ε
      · filter_upwards [ae_dyadicSpatialEvent_eventually_not hd A hA i (L:=(L+1:ℕ)) (by positivity)
          (show 0<(ε:ℝ) by exact_mod_cast he)] with ω hω
        filter_upwards [hω] with θ hθ; exact fun _=>hθ
      · filter_upwards with ω
        filter_upwards with θ
        exact fun h=>False.elim (he h)
    have hh := ae_all_iff.2 (fun L=>ae_all_iff.2 (fun ε=>ae_all_iff.2 (fun i=>h L ε i)))
    filter_upwards [hh] with ω hω
    have hθ := ae_all_iff.2 (fun L=>ae_all_iff.2 (fun ε=>ae_all_iff.2 (fun i=>hω L ε i)))
    filter_upwards [hθ] with θ hθ
    exact fun L ε he i=>hθ L ε i he
  have hJ : ∀ᵐ ω ∂environmentLaw dfix,∀ᵐ θ ∂dyadicShiftLaw,∀ H : ℕ,
      Tendsto (fun n=>∫⁻ z,dyadicJumpFourth hd A n (H+1:ℕ) ω θ z ∂quenchedLaw ω 0) atTop (𝓝 0) := by
    have hh := ae_all_iff.2 (fun H : ℕ=>ae_shiftFamily_mixedVectorJumpFourth_zero hd A hA (H+1:ℕ))
    filter_upwards [hh] with ω hω
    exact ae_all_iff.2 hω
  have hC : ∀ᵐ ω ∂environmentLaw dfix,∀ᵐ θ ∂dyadicShiftLaw,∀ (H : ℕ) (ε : ℚ),0<ε→∀ i j,
      Tendsto (fun n=>(quenchedLaw ω 0) {z | ∃ t≤((2:ℝ)^n).toNNReal*(H+1:ℕ),
        (ε:ℝ)< |dyadicMixedCovariation hd A n ω θ i j t z-(t:ℝ)/(2:ℝ)^n*mixedLimitCovariance dfix i j|})
        atTop (𝓝 0) := by
    have h (H : ℕ) (ε : ℚ) (i j : Axis) : ∀ᵐ ω ∂environmentLaw dfix,∀ᵐ θ ∂dyadicShiftLaw,0<ε→
        Tendsto (fun n=>(quenchedLaw ω 0) {z | ∃ t≤((2:ℝ)^n).toNNReal*(H+1:ℕ),
          (ε:ℝ)< |dyadicMixedCovariation hd A n ω θ i j t z-(t:ℝ)/(2:ℝ)^n*mixedLimitCovariance dfix i j|}) atTop (𝓝 0) := by
      by_cases he : 0<ε
      · filter_upwards [ae_dyadicMixedCovariation_tail_zero hd A hA (H+1:ℕ) (by exact_mod_cast Nat.succ_pos H)
          (show 0<(ε:ℝ) by exact_mod_cast he) i j] with ω hω
        filter_upwards [hω] with θ hθ; exact fun _=>hθ
      · filter_upwards with ω
        filter_upwards with θ
        exact fun h=>False.elim (he h)
    have hh := ae_all_iff.2 (fun H=>ae_all_iff.2 (fun ε=>ae_all_iff.2 (fun i=>ae_all_iff.2 (fun j=>h H ε i j))))
    filter_upwards [hh] with ω hω
    have hθ := ae_all_iff.2 (fun H=>ae_all_iff.2 (fun ε=>ae_all_iff.2 (fun i=>ae_all_iff.2 (fun j=>hω H ε i j))))
    filter_upwards [hθ] with θ hθ
    exact fun H ε he i j=>hθ H ε i j he
  filter_upwards [hM,hDr,hSp,hJ,hC] with ω hωM hωD hωS hωJ hωC
  have hθ : ∀ᵐ θ ∂dyadicShiftLaw,
      (∀ (H : ℕ) (ε : ℚ),0<ε→∀ i,Tendsto (fun n=>(quenchedLaw ω 0) (dyadicDriftEvent hd A n ω θ i (H+1:ℕ) ε)) atTop (𝓝 0)) ∧
      (∀ (L : ℕ) (ε : ℚ),0<ε→∀ i,∀ᶠ n in atTop,¬dyadicSpatialEvent hd A n ω θ i (L+1:ℕ) ε) ∧
      (∀ H : ℕ,Tendsto (fun n=>∫⁻ z,dyadicJumpFourth hd A n (H+1:ℕ) ω θ z ∂quenchedLaw ω 0) atTop (𝓝 0)) ∧
      (∀ (H : ℕ) (ε : ℚ),0<ε→∀ i j,
        Tendsto (fun n=>(quenchedLaw ω 0) {z | ∃ t≤((2:ℝ)^n).toNNReal*(H+1:ℕ),
          (ε:ℝ)< |dyadicMixedCovariation hd A n ω θ i j t z-(t:ℝ)/(2:ℝ)^n*mixedLimitCovariance dfix i j|}) atTop (𝓝 0)) := by
    filter_upwards [hωD,hωS,hωJ,hωC] with θ hD hS hJ hC
    exact ⟨hD,hS,hJ,hC⟩
  obtain ⟨θ,hD,hS,hJ,hC⟩ := hθ.exists
  let r := fun n : ℕ=>((2:ℝ)^n).toNNReal
  have hr (n : ℕ) : 0<r n := Real.toNNReal_pos.2 (by positivity)
  have hrc (n : ℕ) : (r n:ℝ)=(2:ℝ)^n := Real.coe_toNNReal _ (by positivity)
  obtain ⟨hY,hT⟩ := W WalkSpace (quenchedLaw ω 0) B (mixedLimitDeviation dfix) walkHistoryFiltration r N
    (fun n=>dyadicMixedMartingale hd A n ω θ) (fun n=>dyadicMixedCovariation hd A n ω θ)
    (fun n=>dyadicSmoothMartingale hd A n ω θ) (fun n m=>dyadicJumpFourth hd A n m ω θ)
    hr (fun n hn=>(hωM θ n hn).1)
    (by
      intro n hn i j
      have h := (hωM θ n hn).2 i j
      exact ⟨h.1,fun z=>⟨h.2.1 z,dyadicMixedCovariation_finiteVariation hd A n ω θ i j z⟩,h.2.2⟩)
    (by
      intro n hn i z t
      exact ⟨rightContinuous_compensatedReward _ _ _ _,exists_leftLimit_compensatedReward _ _ _ _⟩)
    (by
      intro H ε he i j
      simpa only [r,hrc,mixedLimitDeviation_sq] using hC H ε he i j)
    (fun n m=>measurable_dyadicJumpFourth hd A n m ω θ) hJ
    (by
      intro n H
      filter_upwards [ae_goodGaps_quenchedLaw ω 0] with z hz
      intro t ht₀ ht
      exact mixedMartingale_jump_four_le _ _ _ _ _ ((ω,z),_) hz t ht₀ ht)
    (fun n=>measurable_dyadicSmoothMartingale hd A n ω θ)
    (by
      intro n H
      filter_upwards [ae_goodGaps_quenchedLaw ω 0] with z hz
      intro t ht
      exact dyadicSmoothMartingale_error_four_le hd A n _ ω θ z hz t ht)
  exact ⟨θ,hY,hT,tendsto_quenched_dyadic_approximation hd A ω θ hD hS hJ hT⟩

theorem ae_quenched_mixed_dyadic (W : ContinuousTimeWhitt)
    (hd : dfix=2∨dfix=3) (A : ℕ) (hA : 107≤A) (B : StandardBrownianModel) :
    ∀ᵐ ω ∂environmentLaw dfix,TendstoInDistribution (fun n=>dyadicMixedWalk dfix n) atTop
      (B.scaledPath (mixedLimitDeviation dfix)) (fun _=>quenchedLaw ω 0) B.P := by
  filter_upwards [ae_dyadic_mixed_smooth_and_walk W hd A hA B] with ω hω
  obtain ⟨θ,hY,hT,hnear⟩ := hω
  exact tendstoInDistribution_skorokhod_of_uniform_approx hY
    (fun n=>measurable_dyadicSmoothMartingale hd A n ω θ) hT
    (fun n=>(measurable_scaledPath _ _).aemeasurable)
    (fun H δ hδ=>⟨fun n=>measurableSet_dyadicMixedWalk_error hd A n ω θ H δ,hnear H δ hδ⟩)

end OrientedLines
