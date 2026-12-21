module
public import OrientedLines.Model.MixedTimeScales

/-! # Fourth moments of normalised jumps at physical times -/
@[expose] public section
open Filter MeasureTheory
open scoped Topology ENNReal NNReal
namespace OrientedLines
open Discrete Analysis
set_option maxHeartbeats 2000000

theorem exists_mixed_correctedJumps_four_bound {dfix : ℕ} (hd : dfix=2∨dfix=3) (A : ℕ) :
    ∃ C>0, ∀ᶠ T : ℝ in atTop,
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      ∀ p : Axis→ℝ,(∑ i,p i^2)≤4 → (∀ i : Axis,dfix ≤ i.val → p i=0) →
        let P : Datum 3 := (p,s • p)
        ∀ m : ℝ≥0,
        (∫⁻ q : ShiftedWalkSpace dfix R,∑' n,
          ENNReal.ofReal ((shiftedProjectedCorrectedReward p (shiftedCorrector κ P)
            (shiftedEnvAtJump n q) (q.1.2.2 n)/a)^4)*jumpDuring 0 (T.toNNReal*m) n q.1.2.1
            ∂shiftedAnnealedLaw dfix R) ≤
          ENNReal.ofReal (C*(m:ℝ)*(R:ℝ)^2/T*s^4) := by
  obtain ⟨C,hC,h⟩ := exists_dyadic_correctedJumps_four_bound hd
  obtain ⟨D,hD,h'⟩ := exists_mixed_normalization_bounds hd A
  refine ⟨C*D^2,by positivity,?_⟩
  filter_upwards [(tendsto_mixedCutoffIndex A).eventually h,h',eventually_gt_atTop (1:ℝ)] with T hT hs hT₁
  dsimp only at hT hs ⊢
  let l := mixedCutoffIndex A T
  let R := 2^l
  letI : NeZero R := ⟨by dsimp [R];positivity⟩
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  let κ := multiplierPlaquette (dyadicMultipliers dfix
    (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
  let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
  have hT₀ : 0<T := by linarith
  have ha : 0<a := Real.sqrt_pos.2 (mul_pos hT₀ (Real.rpow_pos_of_pos (Real.log_pos hT₁) _))
  have hs₀ : 0<s := dyadicDiffusivity_pos _ _ _
  intro p hp hp₀ m
  refine (hT p hp hp₀ (T.toNNReal*m) a ha).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [NNReal.coe_mul,Real.coe_toNNReal T hT₀.le]
  have hsq : (T*s)^2≤(D*a^2)^2 := pow_le_pow_left₀ (by positivity) hs.1 2
  have hh : T^2*s^2≤D^2*a^4 := by nlinarith only [hsq]
  have hfactor : C*(T*(m:ℝ))*(R:ℝ)^2*s^6/a^4≤C*D^2*(m:ℝ)*(R:ℝ)^2/T*s^4 := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hT₀,div_mul_eq_mul_div,div_le_iff₀ (pow_pos ha _)]
    have hmul := mul_le_mul_of_nonneg_left hh (show 0≤C*(m:ℝ)*(R:ℝ)^2*s^4 by positivity)
    nlinarith only [hmul]
  exact hfactor
/-- For an uncorrected coordinate the normalized fourth-jump sum is
exactly `m/T` (in particular, for each free coordinate). -/
theorem lintegral_normalized_uncorrectedJumps_four {dfix R : ℕ} [NeZero R]
    (i : Axis) {T : ℝ} (hT : 0<T) (m : ℝ≥0) :
    (∫⁻ q : ShiftedWalkSpace dfix R,∑' n,
      ENNReal.ofReal ((shiftedProjectedCorrectedReward (Pi.single i 1) (fun _=>0)
        (shiftedEnvAtJump n q) (q.1.2.2 n)/Real.sqrt T)^4)*jumpDuring 0 (T.toNNReal*m) n q.1.2.1
        ∂shiftedAnnealedLaw dfix R)=ENNReal.ofReal ((m:ℝ)/T) := by
  let a := Real.sqrt T
  have ha : 0<a := Real.sqrt_pos.2 hT
  let p : Axis→ℝ := Pi.single i 1
  let u : ShiftedEnvironment dfix R→ℝ := fun _=>0
  have he (x : ℝ) : ENNReal.ofReal ((x/a)^4)=ENNReal.ofReal (a⁻¹^4)*ENNReal.ofReal (x^4) := by
    rw [←ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  change (∫⁻ q : ShiftedWalkSpace dfix R,∑' n,
      ENNReal.ofReal ((shiftedProjectedCorrectedReward p u
        (shiftedEnvAtJump n q) (q.1.2.2 n)/a)^4)*jumpDuring 0 (T.toNNReal*m) n q.1.2.1
        ∂shiftedAnnealedLaw dfix R)=_
  simp_rw [he,mul_assoc,ENNReal.tsum_mul_left,←NNReal.coe_mul]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_shifted_stationaryReward (fun w c=>(shiftedProjectedCorrectedReward p u w c)^4)
      (fun _ _=>by positivity) (fun c=>(measurable_shiftedProjectedCorrectedReward p u measurable_const c).pow_const 4) (T.toNNReal*m),
    lintegral_shifted_correctedReward_four u p measurable_const]
  have hsum (w : ShiftedEnvironment dfix R) :
    (∑ j : Axis,ENNReal.ofReal ((p j+u (shiftedTranslate (unitVec j) w)-u w)^4))=1 := by
    simp only [u,add_zero,sub_zero,p]
    classical
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      simp [Pi.single_eq_of_ne hj]
    · simp
  simp_rw [hsum,lintegral_const,measure_univ,mul_one]
  rw [show ((T.toNNReal*m:ℝ≥0):ℝ≥0∞)=ENNReal.ofReal (T*(m:ℝ)) by
      rw [←ENNReal.ofReal_coe_nnreal,NNReal.coe_mul,Real.coe_toNNReal T hT.le],
    ←ENNReal.ofReal_mul (by positivity)]
  congr 1
  dsimp [a]
  rw [inv_pow,show (Real.sqrt T)^4=T^2 by rw [show (4:ℕ)=2*2 by decide,pow_mul,Real.sq_sqrt hT.le]]
  field_simp

end OrientedLines
