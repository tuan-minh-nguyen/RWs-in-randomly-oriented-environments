module
public import OrientedLines.Model.ShiftedCorrectedWalk
public import OrientedLines.Model.ShiftedBracketMoments

/-! # Stationary compensation of jump rewards with the uniform shift -/
@[expose] public section
open MeasureTheory Set Finset Filter
open scoped ENNReal NNReal
namespace OrientedLines
open Discrete
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {dfix R : ℕ} [NeZero R]

theorem lintegral_shifted_stationaryReward (r : ShiftedEnvironment dfix R→Choice→ℝ)
    (hr : ∀ w c,0≤r w c) (hm : ∀ c,Measurable (fun w=>r w c)) (S : ℝ≥0) :
    (∫⁻ q : ShiftedWalkSpace dfix R,∑' n,
      ENNReal.ofReal (r (shiftedEnvAtJump n q) (q.1.2.2 n))*jumpDuring 0 S n q.1.2.1
       ∂shiftedAnnealedLaw dfix R) =
      (S:ℝ≥0∞)*(∫⁻ w,ENNReal.ofReal (shiftedRewardRate r w) ∂shiftedEnvironmentLaw R dfix) := by
  let J := fun q : ShiftedWalkSpace dfix R=>∑' n,
    ENNReal.ofReal (r (shiftedEnvAtJump n q) (q.1.2.2 n))*jumpDuring 0 S n q.1.2.1
  let f := shiftedRewardRate r
  let H := fun q : ShiftedWalkSpace dfix R=>∑' n,
    holdDuring 0 S n q.1.2.1*ENNReal.ofReal (f (shiftedEnvAtJump n q))
  have hf : Measurable f := measurable_shiftedRewardRate r hm
  have hfn (w : ShiftedEnvironment dfix R) : 0≤f w :=
    Finset.sum_nonneg fun c _=>mul_nonneg (jumpRate_nonneg _ _ _) (hr _ _)
  have hr' : Measurable (fun p : ShiftedEnvironment dfix R×Choice=>r p.1 p.2) :=
    measurable_from_prod_countable_left hm
  have hJ : Measurable J := Measurable.tsum fun n=>
    (ENNReal.measurable_ofReal.comp (hr'.comp ((measurable_shiftedEnvAtJump n).prodMk
      ((measurable_pi_apply n).comp (measurable_snd.comp (measurable_snd.comp measurable_fst)))))).mul
      (((measurable_jumpDuring 0 S n).comp measurable_fst).comp (measurable_snd.comp measurable_fst))
  have hH : Measurable H := Measurable.tsum fun n=>
    (((measurable_holdDuring 0 S n).comp measurable_fst).comp (measurable_snd.comp measurable_fst)).mul
      ((ENNReal.measurable_ofReal.comp hf).comp (measurable_shiftedEnvAtJump n))
  have he : (∫⁻ q,J q ∂shiftedAnnealedLaw dfix R)=∫⁻ q,H q ∂shiftedAnnealedLaw dfix R := by
    rw [shiftedAnnealedLaw,lintegral_prod_symm _ hJ.aemeasurable,lintegral_prod_symm _ hH.aemeasurable]
    apply lintegral_congr
    intro θ
    have hJθ : Measurable (fun q : Environment dfix×WalkSpace=>J (q,θ)) :=
      hJ.comp (measurable_id.prodMk measurable_const)
    have hHθ : Measurable (fun q : Environment dfix×WalkSpace=>H (q,θ)) :=
      hH.comp (measurable_id.prodMk measurable_const)
    change (∫⁻ q,J (q,θ) ∂annealedLaw dfix 0)=∫⁻ q,H (q,θ) ∂annealedLaw dfix 0
    rw [lintegral_annealedLaw 0 _ hJθ,lintegral_annealedLaw 0 _ hHθ]
    apply lintegral_congr
    intro ω
    have h := lintegral_jumpReward_eq_rateHolds_history ω
      (fun x c=>r (shiftedTranslate x (ω,θ)) c) (fun x c=>hr _ _) (s:=0) (t:=S) bot_le
      (A:=Set.univ) MeasurableSet.univ
    simp only [Measure.restrict_univ,skeletonReward,NNReal.coe_zero] at h
    change (∫⁻ z,∑' n,ENNReal.ofReal (r (shiftedTranslate (walkState 0 z.2 n) (ω,θ)) (z.2 n))*
      jumpDuring 0 S n z.1 ∂quenchedLaw ω 0)=_
    rw [h]
    apply lintegral_congr
    intro z
    refine tsum_congr fun n=>?_
    dsimp only [H,shiftedEnvAtJump,f]
    rw [mul_comm]
    congr 2
    exact shiftedRewardRate_translate r (ω,θ) (walkState 0 z.2 n)
  change (∫⁻ q,J q ∂shiftedAnnealedLaw dfix R)=_
  rw [he,←lintegral_shifted_stationaryOccupation f hf hfn S]
  apply lintegral_congr_ae
  filter_upwards [ae_good_shiftedAnnealed (dfix:=dfix) (R:=R)] with q hq
  have h := ofReal_walkOccupation_sub (fun x=>f (shiftedTranslate x (q.1.1,q.2)))
    (fun x=>hfn _) (s:=0) (t:=S) bot_le q.1.2 hq
  rw [walkOccupation_zero,sub_zero] at h
  rw [h]
  exact tsum_congr fun n=>mul_comm _ _

/-- The two jump rates through an edge add to one after translation
of the incoming rate. Consequently the stationary fourth moment of a
corrected jump is the stationary sum of forward gradient fourth powers. -/
theorem lintegral_shifted_correctedReward_four (u : ShiftedEnvironment dfix R→ℝ)
    (p : Axis→ℝ) (hu : Measurable u) :
    (∫⁻ w,ENNReal.ofReal (shiftedRewardRate
      (fun w c=>(shiftedProjectedCorrectedReward p u w c)^4) w) ∂shiftedEnvironmentLaw R dfix)=
      ∫⁻ w,∑ j : Axis,ENNReal.ofReal ((p j+u (shiftedTranslate (unitVec j) w)-u w)^4)
        ∂shiftedEnvironmentLaw R dfix := by
  let F := fun (j : Axis) (w : ShiftedEnvironment dfix R)=>p j+u (shiftedTranslate (unitVec j) w)-u w
  let ν := shiftedEnvironmentLaw R dfix
  have hF j : Measurable (F j) := ((hu.comp (measurePreserving_shiftedTranslate _).measurable).const_add _).sub hu
  let G := fun (j : Axis) (w : ShiftedEnvironment dfix R)=>ENNReal.ofReal
    (jumpRate w.1 0 (j,true)*(F j w)^4)
  let H := fun (j : Axis) (w : ShiftedEnvironment dfix R)=>ENNReal.ofReal
    (jumpRate w.1 0 (j,false)*(F j (shiftedTranslate (-unitVec j) w))^4)
  have hG j : Measurable (G j) := ENNReal.measurable_ofReal.comp
    (((measurable_jumpRate 0 (j,true)).comp measurable_fst).mul ((hF j).pow_const 4))
  have hH j : Measurable (H j) := ENNReal.measurable_ofReal.comp
    (((measurable_jumpRate 0 (j,false)).comp measurable_fst).mul
      (((hF j).comp (measurePreserving_shiftedTranslate _).measurable).pow_const 4))
  have hsplit (w : ShiftedEnvironment dfix R) :
      ENNReal.ofReal (shiftedRewardRate (fun w c=>(shiftedProjectedCorrectedReward p u w c)^4) w)=
        ∑ j : Axis,(G j w+H j w) := by
    unfold shiftedRewardRate
    rw [Fintype.sum_prod_type,ENNReal.ofReal_sum_of_nonneg
      (fun j _=>Finset.sum_nonneg fun c _=>mul_nonneg (jumpRate_nonneg _ _ _) (by positivity))]
    apply Finset.sum_congr rfl
    intro j hj
    rw [Fintype.sum_bool,ENNReal.ofReal_add (mul_nonneg (jumpRate_nonneg w.1 0 (j,true)) (by positivity)) (mul_nonneg (jumpRate_nonneg w.1 0 (j,false)) (by positivity))]
    have hp : shiftedProjectedCorrectedReward p u w (j,true)=F j w := by
      unfold shiftedProjectedCorrectedReward
      rw [projectedDisplacement_jump]
      simp [F,spatialJump,sgn]
    have hn : shiftedProjectedCorrectedReward p u w (j,false)=-F j (shiftedTranslate (-unitVec j) w) := by
      unfold shiftedProjectedCorrectedReward
      rw [projectedDisplacement_jump]
      simp [F,spatialJump,sgn,shiftedTranslate_comp]
      ring
    dsimp only
    rw [hp,hn,show (-F j (shiftedTranslate (-unitVec j) w))^4=(F j (shiftedTranslate (-unitVec j) w))^4 by ring]
  simp_rw [hsplit]
  let L := fun (j : Axis) (w : ShiftedEnvironment dfix R)=>ENNReal.ofReal ((F j w)^4)
  have hL (j : Axis) : Measurable (L j) := ENNReal.measurable_ofReal.comp ((hF j).pow_const 4)
  change (∫⁻ w,∑ j : Axis,(G j+H j) w ∂ν)=∫⁻ w,∑ j : Axis,L j w ∂ν
  rw [lintegral_finsetSum _ (fun j _=>(hG j).add (hH j)),
      lintegral_finsetSum _ (fun j _=>hL j)]
  apply Finset.sum_congr rfl
  intro j hj
  change (∫⁻ w,G j w+H j w ∂ν)=∫⁻ w,L j w ∂ν
  rw [lintegral_add_left (hG j)]
  have htr := (measurePreserving_shiftedTranslate (R:=R) (dfix:=dfix) (unitVec j)).lintegral_comp (hH j)
  rw [←htr,←lintegral_add_left (hG j)]
  refine lintegral_congr fun w=>?_
  have hrate : jumpRate w.1 0 (j,true)+jumpRate (shiftedTranslate (unitVec j) w).1 0 (j,false)=1 := by
    have hd : drift w.1 (unitVec j) j=drift w.1 0 j := by
      simpa only [zero_add,one_zsmul] using drift_add_zsmul_unitVec w.1 0 j (1:ℤ)
    simp [jumpRate,shiftedTranslate,drift_translate,sgn,hd]
    ring
  dsimp [G,H]
  rw [shiftedTranslate_comp,neg_add_cancel,shiftedTranslate_zero,
    ←ENNReal.ofReal_add (mul_nonneg (jumpRate_nonneg _ _ _) (by positivity))
      (mul_nonneg (jumpRate_nonneg _ _ _) (by positivity)),←add_mul,hrate,one_mul]

theorem measurable_shiftedVertexField (u : Environment dfix→Site 3→ℝ)
    (hu : ∀ x,Measurable fun ω=>u ω x) :
    Measurable (shiftedVertexField (R:=R) u) := by
  change Measurable (fun w : ShiftedEnvironment dfix R=>shiftedVertexField u w)
  simp only [shiftedVertexField,shiftVertexSet,Finset.sum_filter]
  refine Finset.measurable_sum _ fun x _=>?_
  have hS : MeasurableSet {w : ShiftedEnvironment dfix R | cellResidue R x=w.2} := by
    simpa only [Set.preimage,Set.mem_singleton_iff,eq_comm] using
      (measurableSet_singleton (cellResidue R x)).preimage measurable_snd
  exact Measurable.ite hS (measurable_const.mul ((hu x).comp ((measurable_translate (-x)).comp measurable_fst))) measurable_const

theorem measurable_shiftedCorrector (κ : Environment dfix→Site 3→Axis→Axis→ℝ)
    (hκ : ∀ x i j,Measurable fun ω=>κ ω x i j) (P : Datum 3) :
    Measurable (shiftedCorrector (R:=R) κ P) :=
  measurable_shiftedVertexField _ ((Box.originCube R).measurable_minimisingPotential_apply
    ((Box.originCube R).volume_pos_iff.mpr fun _=>NeZero.pos R) (fun _ _=>zero_lt_one) hκ P)

/-- Compensation gives exactly the predicted fourth-power sum for
the scalar corrected walk. -/
theorem lintegral_shifted_correctedJumps_four
    (κ : Environment dfix→Site 3→Axis→Axis→ℝ)
    (hκ : ∀ x i j,Measurable fun ω=>κ ω x i j) (P : Datum 3) (S : ℝ≥0) :
    (∫⁻ q : ShiftedWalkSpace dfix R,∑' n,
      ENNReal.ofReal ((shiftedProjectedCorrectedReward P.1 (shiftedCorrector κ P)
        (shiftedEnvAtJump n q) (q.1.2.2 n))^4)*jumpDuring 0 S n q.1.2.1
      ∂shiftedAnnealedLaw dfix R) =
      (S:ℝ≥0∞)*(∫⁻ w,ENNReal.ofReal (∑ i : Axis,(shiftedCorrectedGradient κ P w i)^4)
        ∂shiftedEnvironmentLaw R dfix) := by
  let u := shiftedCorrector (R:=R) κ P
  have hu := measurable_shiftedCorrector (R:=R) κ hκ P
  rw [lintegral_shifted_stationaryReward (fun w c=>(shiftedProjectedCorrectedReward P.1 u w c)^4)
    (fun _ _=>by positivity) (fun c=>(measurable_shiftedProjectedCorrectedReward P.1 u hu c).pow_const 4),
    lintegral_shifted_correctedReward_four u P.1 hu]
  congr 1
  apply lintegral_congr
  intro w
  rw [ENNReal.ofReal_sum_of_nonneg (fun _ _=>by positivity)]
  rfl

omit [NeZero R] in
theorem exists_dyadic_correctedJumps_four_bound (hd : dfix=2∨dfix=3) :
    ∃ C>0, ∀ᶠ l : ℕ in atTop,
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      ∀ p : Axis→ℝ,(∑ i,p i^2)≤4 → (∀ i : Axis,dfix ≤ i.val → p i=0) →
        let P : Datum 3 := (p,s • p)
        ∀ (S : ℝ≥0) (a : ℝ),0<a →
        (∫⁻ q : ShiftedWalkSpace dfix R,∑' n,
          ENNReal.ofReal ((shiftedProjectedCorrectedReward p (shiftedCorrector κ P)
            (shiftedEnvAtJump n q) (q.1.2.2 n)/a)^4)*jumpDuring 0 S n q.1.2.1
            ∂shiftedAnnealedLaw dfix R) ≤
          ENNReal.ofReal (C*(S:ℝ)*(R:ℝ)^2*s^6/a^4) := by
  obtain ⟨C,hC,h⟩ := exists_shifted_corrected_gradient_and_residual_four hd
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with l hl
  dsimp only at hl ⊢
  let R := 2^l
  letI : NeZero R := ⟨by dsimp [R];positivity⟩
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  let m := dyadicMultipliers dfix (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l
  let κ := multiplierPlaquette m
  intro p hp hp₀
  let P : Datum 3 := (p,s • p)
  let F := shiftedCorrectedGradient (R:=R) κ P
  intro S a ha
  have he (x : ℝ) : ENNReal.ofReal ((x/a)^4)=ENNReal.ofReal (a⁻¹^4)*ENNReal.ofReal (x^4) := by
    rw [←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  simp_rw [he,mul_assoc,ENNReal.tsum_mul_left]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_shifted_correctedJumps_four κ
    (measurable_multiplierPlaquette m) P S]
  have hI := (hl p hp hp₀).1
  rw [←ofReal_integral_eq_lintegral_ofReal hI.1 (Eventually.of_forall fun _=>Finset.sum_nonneg fun _ _=>by positivity)]
  refine (mul_le_mul_right (mul_le_mul_right (ENNReal.ofReal_le_ofReal hI.2) (S:ℝ≥0∞)) _).trans_eq ?_
  rw [show (S:ℝ≥0∞)=ENNReal.ofReal (S:ℝ) by simp,←ENNReal.ofReal_mul S.coe_nonneg,
    ←ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

end OrientedLines
