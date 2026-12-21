module
public import OrientedLines.Model.ShiftFamily
public import OrientedLines.Model.ShiftedTimeStationarity

/-! # Almost sure corrector bounds on growing cubes -/
@[expose] public section
open MeasureTheory Filter Set Finset
open scoped ENNReal NNReal Topology
namespace OrientedLines
open Discrete Analysis ProbabilityTheory
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

variable {dfix R : ℕ} [NeZero R]

theorem measurableSet_shifted_spatial_tail
    (u : ShiftedEnvironment dfix R→ℝ) (hu : Measurable u) (b a : ℝ) :
    MeasurableSet {w : ShiftedEnvironment dfix R | ∃ x : Site 3,
      (∀ j, |(x j:ℝ)|≤b) ∧ a< |u (shiftedTranslate x w)|} := by
  have h : {w : ShiftedEnvironment dfix R | ∃ x : Site 3,
      (∀ j, |(x j:ℝ)|≤b) ∧ a< |u (shiftedTranslate x w)|} =
      ⋃ x : {x : Site 3 // ∀ j, |(x j:ℝ)|≤b}, {w | a< |u (shiftedTranslate x.val w)|} := by
    ext w
    simp only [mem_setOf_eq,mem_iUnion,Subtype.exists]
    constructor
    · rintro ⟨x,hx,ha⟩; exact ⟨x,hx,ha⟩
    · rintro ⟨x,hx,ha⟩; exact ⟨x,hx,ha⟩
  rw [h]
  exact MeasurableSet.iUnion fun x=>measurableSet_lt measurable_const
    (hu.comp (measurePreserving_shiftedTranslate x.val).measurable).abs

theorem shiftedAnnealedLaw_initial_preimage (E : Set (ShiftedEnvironment dfix R))
    (hE : MeasurableSet E) :
    shiftedAnnealedLaw dfix R {q : ShiftedWalkSpace dfix R | (q.1.1,q.2)∈E} =
      shiftedEnvironmentLaw R dfix E := by
  let F := E.indicator (fun _=> (1:ℝ≥0∞))
  have hF : Measurable F := measurable_const.indicator hE
  have h := lintegral_shiftedEnvAtTime_eq (dfix:=dfix) (R:=R) 0 F hF
  have hzero (z : WalkSpace) : continuousPath 0 z 0 = 0 := continuousPath_zero 0 z
  simp_rw [hzero,shiftedTranslate_zero] at h
  have hr : (∫⁻ w,F w ∂shiftedEnvironmentLaw R dfix) = shiftedEnvironmentLaw R dfix E :=
    lintegral_indicator_one hE
  rw [hr] at h
  have he : (fun q : ShiftedWalkSpace dfix R=>F (q.1.1,q.2)) =
      ({q : ShiftedWalkSpace dfix R | (q.1.1,q.2)∈E}).indicator (fun _=> (1:ℝ≥0∞)) := by
    funext q; simp [F,Set.indicator]
  rw [he] at h
  have hm : MeasurableSet {q : ShiftedWalkSpace dfix R | (q.1.1,q.2)∈E} :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd) hE
  exact (lintegral_indicator_one (μ:=shiftedAnnealedLaw dfix R) hm).symm.trans h

omit [NeZero R] in
theorem ae_shiftFamily_mixed_spatial_eventually (hd : dfix=2∨dfix=3) (A : ℕ) (hA : 107≤A)
    {L ε : ℝ} (hL : 0<L) (he : 0<ε)
    (p : Axis→ℝ) (hp : (∑ j,p j^2)≤4) (hp₀ : ∀ j : Axis,dfix ≤ j.val→p j=0) :
    ∀ᵐ ω ∂environmentLaw dfix,∀ᵐ θ ∂dyadicShiftLaw,∀ᶠ n : ℕ in atTop,
      let T := (2:ℝ)^n
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      ¬ (∃ x : Site 3,
        (∀ j, |(x j:ℝ)|≤L*a+1) ∧ ε*a< |shiftedCorrector κ (p,s • p) (shiftedTranslate x (ω,θ l))|) := by
  let l (n : ℕ) := mixedCutoffIndex A ((2:ℝ)^n)
  let B (n : ℕ) : Set (ShiftedEnvironment dfix (2^l n)) :=
      let T := (2:ℝ)^n
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      {w : ShiftedEnvironment dfix R | ∃ x : Site 3,
        (∀ j, |(x j:ℝ)|≤L*a+1) ∧ ε*a< |shiftedCorrector κ (p,s • p) (shiftedTranslate x w)|}
  let E (n : ℕ) : Set (ShiftedWalkSpace dfix (2^l n)) :=
    {q | (q.1.1,q.2)∈B n}
  have hB (n : ℕ) : MeasurableSet (B n) := by
    let T := (2:ℝ)^n
    let l := mixedCutoffIndex A T
    let R := 2^l
    letI : NeZero R := ⟨by dsimp [R];positivity⟩
    let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
    let κ := multiplierPlaquette (dyadicMultipliers dfix
      (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
    let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
    
    exact measurableSet_shifted_spatial_tail _ (measurable_shiftedCorrector κ (measurable_multiplierPlaquette _) _) _ _
  have hE (n : ℕ) : MeasurableSet (E n) :=
    ((measurable_fst.comp measurable_fst).prodMk measurable_snd) (hB n)
  have hS : (∑' n,letI : NeZero (2^l n) := ⟨by positivity⟩;
      shiftedAnnealedLaw dfix (2^l n) (E n))<∞ := by
    simp_rw [show ∀ n, (letI : NeZero (2^l n) := ⟨by positivity⟩;
      shiftedAnnealedLaw dfix (2^l n) (E n)) = (letI : NeZero (2^l n) := ⟨by positivity⟩;
      shiftedEnvironmentLaw (2^l n) dfix (B n)) from
        fun n=>shiftedAnnealedLaw_initial_preimage _ (hB n)]
    exact tsum_mixed_spatial_tail_lt_top hd A hA hL he p hp hp₀
  filter_upwards [ae_shiftFamily_quenchedEvent_zero l E hE hS] with ω hω
  filter_upwards [hω] with θ hθ
  filter_upwards [hθ.eventually (gt_mem_nhds (by norm_num : (0:ℝ≥0∞)<1))] with n hn
  change ¬ ((ω,θ (l n))∈B n)
  intro h
  have huniv : {z : WalkSpace | ((ω,z),θ (l n))∈E n}=Set.univ := by
    ext z; simp [E,h]
  rw [huniv,measure_univ] at hn
  exact lt_irrefl _ hn

end OrientedLines
