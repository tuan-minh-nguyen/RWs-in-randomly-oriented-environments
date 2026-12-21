module
public import OrientedLines.Model.ShiftedCompletedPath
public import OrientedLines.Model.MixedVectorJumps
public import OrientedLines.Model.MixedDriftSummability
public import OrientedLines.Model.MixedSpatialMaximum
public import OrientedLines.Model.MixedBracketSummability
public import OrientedLines.Model.MixedAnnealedBracket

/-! # Disintegration of dyadic summability over the initial environment -/
@[expose] public section
open MeasureTheory Filter Set Finset
open scoped ENNReal NNReal Topology
namespace OrientedLines
open ProbabilityTheory Discrete Analysis
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

noncomputable def shiftedQuenchedExpectation {dfix R : ℕ} [NeZero R]
    (F : ShiftedWalkSpace dfix R→ℝ≥0∞) (ω : Environment dfix) : ℝ≥0∞ :=
  ∫⁻ z,∫⁻ θ,F ((ω,z),θ) ∂cellShiftLaw R ∂quenchedLaw ω 0

theorem measurable_shiftedQuenchedExpectation {dfix R : ℕ} [NeZero R]
    (F : ShiftedWalkSpace dfix R→ℝ≥0∞) (hF : Measurable F) :
    Measurable (shiftedQuenchedExpectation F) := by
  unfold shiftedQuenchedExpectation
  have hm : Measurable (fun p : Environment dfix×WalkSpace=>∫⁻ θ,F (p,θ) ∂cellShiftLaw R) :=
    hF.lintegral_prod_right'
  simp_rw [←quenchedKernel_apply]
  exact hm.lintegral_kernel_prod_right

theorem lintegral_shiftedQuenchedExpectation {dfix R : ℕ} [NeZero R]
    (F : ShiftedWalkSpace dfix R→ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ ω,shiftedQuenchedExpectation F ω ∂environmentLaw dfix)=
      ∫⁻ q,F q ∂shiftedAnnealedLaw dfix R := by
  rw [shiftedAnnealedLaw,lintegral_prod _ hF.aemeasurable,lintegral_annealedLaw 0 _ hF.lintegral_prod_right']
  rfl

theorem ae_shiftedQuenchedExpectation_tsum_lt_top {dfix : ℕ}
    (R : ℕ→ℕ) (hR : ∀ n,NeZero (R n))
    (F : ∀ n,ShiftedWalkSpace dfix (R n)→ℝ≥0∞)
    (hF : ∀ n,Measurable (F n))
    (hS : (∑' n,letI := hR n; ∫⁻ q,F n q ∂shiftedAnnealedLaw dfix (R n))<∞) :
    ∀ᵐ ω ∂environmentLaw dfix,(∑' n,letI := hR n;shiftedQuenchedExpectation (F n) ω)<∞ := by
  let G (n : ℕ) (ω : Environment dfix) : ℝ≥0∞ := letI := hR n; shiftedQuenchedExpectation (F n) ω
  have hG (n : ℕ) : Measurable (G n) := by
    letI := hR n
    exact measurable_shiftedQuenchedExpectation (F n) (hF n)
  have hI : (∫⁻ ω,∑' n,G n ω ∂environmentLaw dfix)<∞ := by
    rw [lintegral_tsum fun n=>(hG n).aemeasurable]
    convert hS using 1
    congr 1
    funext n
    letI := hR n
    exact lintegral_shiftedQuenchedExpectation (F n) (hF n)
  exact ae_lt_top (Measurable.tsum hG) hI.ne

theorem ae_tendsto_shiftedQuenchedExpectation_zero {dfix : ℕ}
    (R : ℕ→ℕ) (hR : ∀ n,NeZero (R n))
    (F : ∀ n,ShiftedWalkSpace dfix (R n)→ℝ≥0∞)
    (hF : ∀ n,Measurable (F n))
    (hS : (∑' n,letI := hR n; ∫⁻ q,F n q ∂shiftedAnnealedLaw dfix (R n))<∞) :
    ∀ᵐ ω ∂environmentLaw dfix,Tendsto (fun n=>letI := hR n;shiftedQuenchedExpectation (F n) ω) atTop (𝓝 0) := by
  filter_upwards [ae_shiftedQuenchedExpectation_tsum_lt_top R hR F hF hS] with ω hω
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hω.ne


theorem ae_tendsto_shiftedQuenchedEvent_zero {dfix : ℕ}
    (R : ℕ→ℕ) (hR : ∀ n,NeZero (R n))
    (E : ∀ n,Set (ShiftedWalkSpace dfix (R n)))
    (hE : ∀ n,MeasurableSet (E n))
    (hS : (∑' n,letI := hR n; shiftedAnnealedLaw dfix (R n) (E n))<∞) :
    ∀ᵐ ω ∂environmentLaw dfix,Tendsto
      (fun n=>letI := hR n; ((quenchedLaw ω 0).prod (cellShiftLaw (R n))) {z | ((ω,z.1),z.2)∈E n})
      atTop (𝓝 0) := by
  let F (n : ℕ) := (E n).indicator (fun _=> (1:ℝ≥0∞))
  have hF n : Measurable (F n) := measurable_const.indicator (hE n)
  have hI : (∑' n,letI := hR n; ∫⁻ q,F n q ∂shiftedAnnealedLaw dfix (R n))<∞ := by
    convert hS using 1
    congr 1
    funext n
    letI := hR n
    exact lintegral_indicator_one (hE n)
  filter_upwards [ae_tendsto_shiftedQuenchedExpectation_zero R hR F hF hI] with ω hω
  refine hω.congr fun n=>?_
  letI := hR n
  let G := fun z : WalkSpace×CellShift (R n)=>((ω,z.1),z.2)
  have hG : Measurable G := (measurable_const.prodMk measurable_fst).prodMk measurable_snd
  have hm : MeasurableSet (G ⁻¹' E n) := hG (hE n)
  have he : (F n ∘ G)=(G ⁻¹' E n).indicator (fun _=> (1:ℝ≥0∞)) := by
    funext z; simp [F,Set.indicator,Set.preimage]
  change shiftedQuenchedExpectation (F n) ω = _
  rw [shiftedQuenchedExpectation]
  change (∫⁻ z,∫⁻ θ,(F n ∘ G) (z,θ) ∂cellShiftLaw (R n) ∂quenchedLaw ω 0)=_
  rw [←lintegral_prod _ ((hF n).comp hG).aemeasurable,he]
  exact lintegral_indicator_one hm

variable {dfix R : ℕ} [NeZero R]

theorem measurableSet_shifted_occupation_tail (f : ShiftedEnvironment dfix R→ℝ)
    (hf : Measurable f) (S : ℝ≥0) {a : ℝ} (ha : 0≤a) :
    MeasurableSet {q : ShiftedWalkSpace dfix R | ∃ t≤S,
      a< |walkOccupation (fun z=>f (shiftedTranslate z (q.1.1,q.2))) t q.1.2|} := by
  let F := fun q : ShiftedWalkSpace dfix R=>occupationRunningSquare (fun z=>f (shiftedTranslate z (q.1.1,q.2))) S q.1.2
  have he : {q : ShiftedWalkSpace dfix R | ∃ t≤S,a< |walkOccupation (fun z=>f (shiftedTranslate z (q.1.1,q.2))) t q.1.2|}=
      {q | ENNReal.ofReal (a^2)<F q} := by
    ext q
    change (∃ t≤S,a< |walkOccupation (fun z=>f (shiftedTranslate z (q.1.1,q.2))) t q.1.2|) ↔ ENNReal.ofReal (a^2)<F q
    unfold F occupationRunningSquare
    rw [lt_iSup_iff]
    constructor
    · rintro ⟨t,ht,h⟩
      refine ⟨⟨t,Set.mem_Iic.mpr ht⟩,?_⟩
      apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sq_nonneg _)).2
      rw [←sq_abs (walkOccupation _ t _)]
      exact pow_lt_pow_left₀ h ha (by decide)
    · rintro ⟨t,ht⟩
      refine ⟨t.val,t.property,?_⟩
      have h := (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sq_nonneg _)).1 ht
      by_contra hn
      have hh := pow_le_pow_left₀ (abs_nonneg _) (le_of_not_gt hn) 2
      rw [sq_abs] at hh
      exact (not_lt_of_ge hh) h
  rw [he]
  exact measurableSet_lt measurable_const (measurable_shifted_occupationRunningSquare f hf S)

theorem measurable_shiftedGenerator (u : ShiftedEnvironment dfix R→ℝ) (hu : Measurable u) :
    Measurable (shiftedGenerator u) := by
  unfold shiftedGenerator
  exact Finset.measurable_sum _ fun c _=>((measurable_jumpRate 0 c).comp measurable_fst).mul
    ((hu.comp (measurePreserving_shiftedTranslate (spatialJump c)).measurable).sub hu)

omit [NeZero R] in
theorem ae_mixed_corrected_drift_tail_zero (hd : dfix=2∨dfix=3)
    (A : ℕ) (hA : 107≤A) (m : ℝ≥0) (hm : 1≤m) {ε : ℝ} (he : 0<ε)
    (i : Axis) (hi : i.val<dfix) :
    ∀ᵐ ω ∂environmentLaw dfix,Tendsto (fun n : ℕ=>
      let T := (2:ℝ)^n
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      let u := shiftedCorrector (R:=R) κ (Pi.single i 1,s • Pi.single i 1)
      ((quenchedLaw ω 0).prod (cellShiftLaw R)) {q : WalkSpace×CellShift R | ∃ t≤T.toNNReal*m,
        ε*a< |walkOccupation (fun z=>drift (shiftedTranslate z (ω,q.2)).1 0 i+
          shiftedGenerator u (shiftedTranslate z (ω,q.2))) t q.1|}) atTop (𝓝 0) := by
  let R (n : ℕ) := 2^mixedCutoffIndex A ((2:ℝ)^n)
  have hR n : NeZero (R n) := ⟨by dsimp [R]; positivity⟩
  let E (n : ℕ) : Set (ShiftedWalkSpace dfix (R n)) :=
    let T := (2:ℝ)^n
    let l := mixedCutoffIndex A T
    letI := hR n
    let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
    let κ := multiplierPlaquette (dyadicMultipliers dfix (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
    let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
    let u := shiftedCorrector (R:=R n) κ (Pi.single i 1,s • Pi.single i 1)
    {q | ∃ t≤T.toNNReal*m,ε*a< |walkOccupation (fun z=>drift (shiftedTranslate z (q.1.1,q.2)).1 0 i+
      shiftedGenerator u (shiftedTranslate z (q.1.1,q.2))) t q.1.2|}
  have hE (n : ℕ) : MeasurableSet (E n) := by
    letI := hR n
    let l := mixedCutoffIndex A ((2:ℝ)^n)
    let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
    let κ := multiplierPlaquette (dyadicMultipliers dfix (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
    let u := shiftedCorrector (R:=R n) κ (Pi.single i 1,s • Pi.single i 1)
    let f := fun w : ShiftedEnvironment dfix (R n)=>(drift w.1 0 i:ℝ)+shiftedGenerator u w
    exact measurableSet_shifted_occupation_tail f
      (((Int.cast_continuous.measurable.comp (measurable_drift 0 i)).comp measurable_fst).add
        (measurable_shiftedGenerator u (measurable_shiftedCorrector κ (measurable_multiplierPlaquette _) _)))
      (((2:ℝ)^n).toNNReal*m) (a:=ε*Real.sqrt ((2:ℝ)^n*(Real.log ((2:ℝ)^n))^(1/iterationPower dfix))) (by positivity)
  exact ae_tendsto_shiftedQuenchedEvent_zero R hR E hE (tsum_mixed_corrected_drift_tail_lt_top hd A hA m hm he i hi)

end OrientedLines
