module
public import OrientedLines.Model.MixedJumps
public import OrientedLines.Model.MixedSummability

/-! # Summability of the fourth powers of the vector martingale jumps -/
@[expose] public section
open MeasureTheory Filter Finset
open scoped ENNReal NNReal
namespace OrientedLines
open Discrete Analysis
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {dfix R : ℕ} [NeZero R]

noncomputable def mixedCoordinatePotential (κ : Environment dfix→Site 3→Axis→Axis→ℝ)
    (s : ℝ) (i : Axis) : ShiftedEnvironment dfix R→ℝ :=
  if i.val<dfix then shiftedCorrector κ (Pi.single i 1,s • Pi.single i 1) else fun _=>0

noncomputable def mixedNormalizedReward (κ : Environment dfix→Site 3→Axis→Axis→ℝ)
    (s a T : ℝ) (w : ShiftedEnvironment dfix R) (c : Choice) (i : Axis) : ℝ :=
  shiftedProjectedCorrectedReward (Pi.single i 1) (mixedCoordinatePotential κ s i) w c /
    (if i.val<dfix then a else Real.sqrt T)

noncomputable def mixedVectorJumpFourth (κ : Environment dfix→Site 3→Axis→Axis→ℝ)
    (s a T : ℝ) (S : ℝ≥0) (q : ShiftedWalkSpace dfix R) : ℝ≥0∞ :=
  ∑' n,ENNReal.ofReal ((∑ i : Axis,(mixedNormalizedReward κ s a T (shiftedEnvAtJump n q) (q.1.2.2 n) i)^2)^2)*
    jumpDuring 0 S n q.1.2.1

theorem measurable_mixedNormalizedReward
    (κ : Environment dfix→Site 3→Axis→Axis→ℝ)
    (hκ : ∀ x i j,Measurable (fun ω=>κ ω x i j)) (s a T : ℝ) (c : Choice) (i : Axis) :
    Measurable (fun w : ShiftedEnvironment dfix R=>mixedNormalizedReward κ s a T w c i) := by
  have h : Measurable (mixedCoordinatePotential (R:=R) κ s i) := by
    unfold mixedCoordinatePotential
    split_ifs
    · exact measurable_shiftedCorrector κ hκ _
    · exact measurable_const
  exact (measurable_shiftedProjectedCorrectedReward _ _ h c).div_const _

theorem measurable_mixedCoordinateJumpFourth
    (κ : Environment dfix→Site 3→Axis→Axis→ℝ)
    (hκ : ∀ x i j,Measurable (fun ω=>κ ω x i j)) (s a T : ℝ) (S : ℝ≥0) (i : Axis) :
    Measurable (fun q : ShiftedWalkSpace dfix R=>∑' n,
      ENNReal.ofReal ((mixedNormalizedReward κ s a T (shiftedEnvAtJump n q) (q.1.2.2 n) i)^4)*
        jumpDuring 0 S n q.1.2.1) := by
  apply Measurable.tsum
  intro n
  have hn : Measurable (fun p : ShiftedEnvironment dfix R×Choice=>mixedNormalizedReward κ s a T p.1 p.2 i) :=
    measurable_from_prod_countable_left fun c=>measurable_mixedNormalizedReward κ hκ s a T c i
  have hc : Measurable (fun q : ShiftedWalkSpace dfix R=>q.1.2.2 n) :=
    (measurable_pi_apply n).comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  exact (ENNReal.measurable_ofReal.comp ((hn.comp ((measurable_shiftedEnvAtJump n).prodMk hc)).pow_const 4)).mul
    ((measurable_jumpDuring 0 S n).comp (measurable_fst.comp (measurable_snd.comp measurable_fst)))

theorem lintegral_mixedVectorJumpFourth_le
    (κ : Environment dfix→Site 3→Axis→Axis→ℝ)
    (hκ : ∀ x i j,Measurable (fun ω=>κ ω x i j)) (s a T : ℝ) (S : ℝ≥0) :
    (∫⁻ q,mixedVectorJumpFourth (R:=R) κ s a T S q ∂shiftedAnnealedLaw dfix R)≤
      3*∑ i : Axis,∫⁻ q : ShiftedWalkSpace dfix R,∑' n,
        ENNReal.ofReal ((mixedNormalizedReward κ s a T (shiftedEnvAtJump n q) (q.1.2.2 n) i)^4)*
          jumpDuring 0 S n q.1.2.1 ∂shiftedAnnealedLaw dfix R := by
  let F := fun i (q : ShiftedWalkSpace dfix R)=>∑' n,
    ENNReal.ofReal ((mixedNormalizedReward κ s a T (shiftedEnvAtJump n q) (q.1.2.2 n) i)^4)*
      jumpDuring 0 S n q.1.2.1
  have hF i : Measurable (F i) := measurable_mixedCoordinateJumpFourth κ hκ s a T S i
  calc
    _ ≤ ∫⁻ q : ShiftedWalkSpace dfix R,3*(∑ i : Axis,F i q) ∂shiftedAnnealedLaw dfix R := by
      apply lintegral_mono
      intro q
      unfold mixedVectorJumpFourth
      change _≤3*(∑ i : Axis,∑' n,ENNReal.ofReal ((mixedNormalizedReward κ s a T (shiftedEnvAtJump n q) (q.1.2.2 n) i)^4)*jumpDuring 0 S n q.1.2.1)
      rw [←Summable.tsum_finsetSum (fun _ _=>ENNReal.summable),←ENNReal.tsum_mul_left]
      apply ENNReal.tsum_le_tsum
      intro n
      let v := mixedNormalizedReward κ s a T (shiftedEnvAtJump n q) (q.1.2.2 n)
      have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Axis=>(1:ℝ)) (fun i=>v i^2)
      simp only [one_mul,one_pow,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,←pow_mul] at h
      norm_num [Axis] at h
      have h' := ENNReal.ofReal_le_ofReal h
      rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤3),ENNReal.ofReal_sum_of_nonneg (fun i _=>by positivity)] at h'
      norm_num at h'
      rw [←Finset.sum_mul,←mul_assoc]
      exact mul_le_mul' h' le_rfl
    _ = _ := by rw [lintegral_const_mul' _ _ (by norm_num),lintegral_finsetSum _ (fun i _=>hF i)]

theorem exists_mixedVectorJumpFourth_bound (hd : dfix=2∨dfix=3)
    (A : ℕ) (hA : 107≤A) (m : ℝ≥0) :
    ∃ C>0,∀ᶠ T : ℝ in atTop,
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      (∫⁻ q,mixedVectorJumpFourth (R:=R) κ s a T (T.toNNReal*m) q ∂shiftedAnnealedLaw dfix R)≤
        ENNReal.ofReal (C*((s^12)⁻¹+T⁻¹)) := by
  obtain ⟨B,hB,h⟩ := exists_mixed_correctedJumps_four_bound hd A
  refine ⟨9*(B+1)*((m:ℝ)+1),by positivity,?_⟩
  filter_upwards [h,eventually_mixedCutoff_occupation_scale (show 0<dfix by omega) A hA,eventually_gt_atTop (1:ℝ)] with T hT hcut hT₁
  dsimp only at hT ⊢
  let l := mixedCutoffIndex A T
  let R := 2^l
  let : NeZero R := ⟨by dsimp [R];positivity⟩
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  let k := dyadicMultipliers dfix (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l
  let κ := multiplierPlaquette k
  let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
  have hs : 1≤s := dyadicDiffusivity_ge _ _ _
  have hT₀ : 0<T := by linarith
  have hcut' : (R:ℝ)^2/T≤(s^204)⁻¹ := by dsimp only [R];push_cast;exact hcut
  have hpow : (R:ℝ)^2/T*s^4≤(s^12)⁻¹ := by
    calc
      _ ≤ (s^204)⁻¹*s^4 := mul_le_mul_of_nonneg_right hcut' (by positivity)
      _ = (s^200)⁻¹ := by field_simp
      _ ≤ (s^12)⁻¹ := inv_anti₀ (by positivity) (pow_le_pow_right₀ hs (by decide))
  refine (lintegral_mixedVectorJumpFourth_le κ (measurable_multiplierPlaquette k) s a T (T.toNNReal*m)).trans ?_
  have hi (i : Axis) : (∫⁻ q : ShiftedWalkSpace dfix R,∑' n,
      ENNReal.ofReal ((mixedNormalizedReward κ s a T (shiftedEnvAtJump n q) (q.1.2.2 n) i)^4)*
        jumpDuring 0 (T.toNNReal*m) n q.1.2.1 ∂shiftedAnnealedLaw dfix R)≤
        ENNReal.ofReal ((B+1)*((m:ℝ)+1)*((s^12)⁻¹+T⁻¹)) := by
    by_cases hi : i.val<dfix
    · have hp : (∑ j : Axis,(Pi.single i 1 : Axis→ℝ) j^2)≤4 := by
        rw [sum_eq_single i]
        · simp
        · intro j _ hj; simp [Pi.single_eq_of_ne hj]
        · simp
      have hp₀ (j : Axis) (hj : dfix≤j.val) : (Pi.single i 1 : Axis→ℝ) j=0 :=
        Pi.single_eq_of_ne (i:=i) (i':=j) (by intro h;subst j;omega) 1
      have hh := hT (Pi.single i 1) hp hp₀ m
      simp only [mixedNormalizedReward,mixedCoordinatePotential,if_pos hi]
      refine hh.trans (ENNReal.ofReal_le_ofReal ?_)
      change B*(m:ℝ)*(R:ℝ)^2/T*s^4≤_
      have hM := mul_le_mul_of_nonneg_left hpow (show 0≤B*(m:ℝ) by positivity)
      calc
        _ = B*(m:ℝ)*((R:ℝ)^2/T*s^4) := by ring
        _ ≤ B*(m:ℝ)*(s^12)⁻¹ := hM
        _ ≤ _ := by nlinarith only [show 0≤(B+1)*((m:ℝ)+1)*T⁻¹ by positivity,
          show 0≤(B+(m:ℝ)+1)*(s^12)⁻¹ by positivity]
    · simp only [mixedNormalizedReward,mixedCoordinatePotential,if_neg hi]
      rw [lintegral_normalized_uncorrectedJumps_four i hT₀ m]
      apply ENNReal.ofReal_le_ofReal
      rw [div_eq_mul_inv]
      nlinarith only [show 0≤(B+1)*((m:ℝ)+1)*(s^12)⁻¹ by positivity,
        show 0≤(B*(m:ℝ)+B+1)*T⁻¹ by positivity]
  refine (mul_le_mul' le_rfl (sum_le_sum fun i _=>hi i)).trans ?_
  rw [sum_const,card_univ]
  norm_num [Axis, nsmul_eq_mul]
  rw [show (3:ℝ≥0∞)=ENNReal.ofReal 3 by norm_num,←ENNReal.ofReal_mul (by positivity),
    ←ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change 3*(3*((B+1)*((m:ℝ)+1)*((s^12)⁻¹+T⁻¹)))≤9*(B+1)*((m:ℝ)+1)*((s^12)⁻¹+T⁻¹)
  ring_nf
  exact le_rfl


theorem tsum_mixedVectorJumpFourth_lt_top (hd : dfix=2∨dfix=3)
    (A : ℕ) (hA : 107≤A) (m : ℝ≥0) :
    ∃ N : ℕ,(∑' n : ℕ,
      let T := (2:ℝ)^(n+N)
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      ∫⁻ q,mixedVectorJumpFourth (R:=R) κ s a T (T.toNNReal*m) q ∂shiftedAnnealedLaw dfix R)<∞ := by
  obtain ⟨C,hC,h⟩ := exists_mixedVectorJumpFourth_bound hd A hA m
  have hdy := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hdy.eventually h)
  let s (n : ℕ) := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one (mixedCutoffIndex A ((2:ℝ)^n))
  have hgeom : Summable (fun n : ℕ=>((2:ℝ)^n)⁻¹) := by
    simp_rw [←inv_pow]
    exact summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hs : Summable (fun n : ℕ=>C*((s n^12)⁻¹+((2:ℝ)^n)⁻¹)) :=
    ((summable_mixed_dyadic_inv_pow_twelve hd A).add hgeom).mul_left C
  have hsum := ((summable_nat_add_iff N).2 hs).tsum_ofReal_lt_top
  refine ⟨N,lt_of_le_of_lt (ENNReal.tsum_le_tsum fun n=>?_ ) hsum⟩
  exact hN (n+N) (by omega)

end OrientedLines
