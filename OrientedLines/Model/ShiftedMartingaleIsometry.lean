module
public import OrientedLines.Model.MixedAnnealedBracket
public import OrientedLines.Model.MixedVectorJumps

/-! # Annealed martingale isometry with the independent uniform shift -/
@[expose] public section
open MeasureTheory Filter Finset
open scoped ENNReal NNReal
namespace OrientedLines
open Discrete Analysis
variable {dfix R : ℕ} [NeZero R]

theorem measurable_shifted_compensatedReward (r : ShiftedEnvironment dfix R→Choice→ℝ)
    (hr : ∀ c,Measurable (fun w=>r w c)) (S : ℝ≥0) :
    Measurable (fun q : ShiftedWalkSpace dfix R=>compensatedReward q.1.1
      (fun x c=>r (shiftedTranslate x (q.1.1,q.2)) c) S q.1.2) := by
  unfold compensatedReward
  have he (q : ShiftedWalkSpace dfix R) : rewardRate q.1.1 (fun x c=>r (shiftedTranslate x (q.1.1,q.2)) c)=
      fun x=>shiftedRewardRate r (shiftedTranslate x (q.1.1,q.2)) :=
    funext fun x=>shiftedRewardRate_translate r (q.1.1,q.2) x
  simp_rw [he]
  exact (measurable_shifted_rewardSum r hr S).sub
    (measurable_shifted_stationaryOccupation _ (measurable_shiftedRewardRate r hr) S)

theorem lintegral_shifted_compensatedReward_sq_eq
    (r : ShiftedEnvironment dfix R→Choice→ℝ)
    (hr : ∀ c,Measurable (fun w=>r w c))
    (hI : ∀ c,MemLp (fun w=>r w c) 2 (shiftedEnvironmentLaw R dfix)) (S : ℝ≥0) :
    (∫⁻ q : ShiftedWalkSpace dfix R,ENNReal.ofReal ((compensatedReward q.1.1
      (fun x c=>r (shiftedTranslate x (q.1.1,q.2)) c) S q.1.2)^2) ∂shiftedAnnealedLaw dfix R)=
      (∫⁻ q : ShiftedWalkSpace dfix R,ENNReal.ofReal (walkOccupation
      (fun x=>shiftedRewardRate (fun w c=>r w c^2) (shiftedTranslate x (q.1.1,q.2))) S q.1.2)
        ∂shiftedAnnealedLaw dfix R) := by
  let f := shiftedRewardRate (fun w c=>r w c^2)
  let A := fun q : ShiftedWalkSpace dfix R=>ENNReal.ofReal ((compensatedReward q.1.1
      (fun x c=>r (shiftedTranslate x (q.1.1,q.2)) c) S q.1.2)^2)
  let B := fun q : ShiftedWalkSpace dfix R=>ENNReal.ofReal (walkOccupation
      (fun x=>f (shiftedTranslate x (q.1.1,q.2))) S q.1.2)
  have hA : Measurable A := ENNReal.measurable_ofReal.comp ((measurable_shifted_compensatedReward r hr S).pow_const 2)
  have hB : Measurable B := ENNReal.measurable_ofReal.comp
    (measurable_shifted_stationaryOccupation _ (measurable_shiftedRewardRate _ (fun c=>(hr c).pow_const 2)) S)
  change (∫⁻ q,A q ∂shiftedAnnealedLaw dfix R)=(∫⁻ q,B q ∂shiftedAnnealedLaw dfix R)
  rw [shiftedAnnealedLaw,lintegral_prod_symm _ hA.aemeasurable,lintegral_prod_symm _ hB.aemeasurable]
  apply lintegral_congr
  intro θ
  have hAθ : Measurable (fun q : Environment dfix × WalkSpace => A (q,θ)) :=
    hA.comp (measurable_id.prodMk measurable_const)
  have hBθ : Measurable (fun q : Environment dfix × WalkSpace => B (q,θ)) :=
    hB.comp (measurable_id.prodMk measurable_const)
  rw [lintegral_annealedLaw 0 _ hAθ,lintegral_annealedLaw 0 _ hBθ]
  apply lintegral_congr_ae
  filter_upwards [ae_shiftedReward_martingales r hr hI] with ω hw
  obtain ⟨hM,hMI,hHI,hQ⟩ := hw θ
  let p : Lattice→Choice→ℝ := fun x c=>r (shiftedTranslate x (ω,θ)) c
  have hn : 0 ≤ᵐ[quenchedLaw ω 0] walkOccupation (rewardRate ω (fun x c=>(p x c)^2)) S :=
    Eventually.of_forall fun z=>by
      change (0:ℝ)≤walkOccupation (rewardRate ω (fun x c=>(p x c)^2)) S z
      simpa only [walkOccupation_zero] using walkOccupation_mono _
        (rewardRate_nonneg ω _ (fun x c=>sq_nonneg _)) (show (0:ℝ≥0)≤S from bot_le) z
  -- The conversion is made on the equality of nonnegative expectations.
  have hh := congrArg ENNReal.ofReal (integral_compensatedReward_sq_eq ω p hQ hMI hHI S)
  rw [ofReal_integral_eq_lintegral_ofReal (hMI S).integrable_sq (Eventually.of_forall fun _=>sq_nonneg _),
    ofReal_integral_eq_lintegral_ofReal (hHI S) hn,
    show rewardRate ω (fun x c=>(p x c)^2)=fun x=>f (shiftedTranslate x (ω,θ)) from
      funext fun x=>shiftedRewardRate_translate (fun η c=>(r η c)^2) (ω,θ) x] at hh
  exact hh

theorem integral_shifted_compensatedReward_sq_eq
    (r : ShiftedEnvironment dfix R→Choice→ℝ)
    (hr : ∀ c,Measurable (fun w=>r w c))
    (hI : ∀ c,MemLp (fun w=>r w c) 2 (shiftedEnvironmentLaw R dfix)) (S : ℝ≥0) :
    let M := fun q : ShiftedWalkSpace dfix R=>compensatedReward q.1.1
      (fun x c=>r (shiftedTranslate x (q.1.1,q.2)) c) S q.1.2
    let f := shiftedRewardRate (fun w c=>r w c^2)
    MemLp M 2 (shiftedAnnealedLaw dfix R) ∧
      (∫ q,M q^2 ∂shiftedAnnealedLaw dfix R)=(S:ℝ)*(∫ w,f w ∂shiftedEnvironmentLaw R dfix) := by
  dsimp only
  let M := fun q : ShiftedWalkSpace dfix R=>compensatedReward q.1.1
    (fun x c=>r (shiftedTranslate x (q.1.1,q.2)) c) S q.1.2
  let f := shiftedRewardRate (fun w c=>r w c^2)
  have hf : Measurable f := measurable_shiftedRewardRate _ (fun c=>(hr c).pow_const 2)
  have hn (w : ShiftedEnvironment dfix R) : 0≤f w :=
    sum_nonneg fun c _=>mul_nonneg (jumpRate_nonneg _ _ _) (sq_nonneg _)
  have hfI : Integrable f (shiftedEnvironmentLaw R dfix) := by
    unfold f shiftedRewardRate
    apply integrable_finsetSum
    intro c hc
    apply (hI c).integrable_sq.mono' (((measurable_jumpRate 0 c).comp measurable_fst).mul ((hr c).pow_const 2)).aestronglyMeasurable
    exact Eventually.of_forall fun w=>by
      change |jumpRate w.1 0 c*r w c^2|≤r w c^2
      rw [abs_of_nonneg (mul_nonneg (jumpRate_nonneg _ _ _) (sq_nonneg _))]
      exact mul_le_of_le_one_left (sq_nonneg _) (jumpRate_le_one _ _ _)
  have he := lintegral_shifted_compensatedReward_sq_eq r hr hI S
  rw [lintegral_shifted_stationaryOccupation f hf hn S,
    ←ofReal_integral_eq_lintegral_ofReal hfI (Eventually.of_forall hn),←ENNReal.ofReal_coe_nnreal,
    ←ENNReal.ofReal_mul S.coe_nonneg] at he
  have hm : Measurable M := measurable_shifted_compensatedReward r hr S
  have hMI : Integrable (fun q=>M q^2) (shiftedAnnealedLaw dfix R) := ⟨(hm.pow_const 2).aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _=>sq_nonneg _)).2 (he ▸ ENNReal.ofReal_lt_top)⟩
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hMI,?_⟩
  rw [←ofReal_integral_eq_lintegral_ofReal hMI (Eventually.of_forall fun _=>sq_nonneg _)] at he
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _=>sq_nonneg _)
    (mul_nonneg S.coe_nonneg (integral_nonneg hn))).1 he

end OrientedLines
