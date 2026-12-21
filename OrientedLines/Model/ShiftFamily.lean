module
public import OrientedLines.Model.ShiftedQuenchedSummability
public import Mathlib.Probability.Independence.InfinitePi

/-! # Independent uniform shifts at all dyadic lengths -/
@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace OrientedLines
open Discrete ProbabilityTheory Analysis
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

abbrev DyadicShiftFamily := ∀ l : ℕ,CellShift (2^l)

noncomputable def dyadicShiftLaw : Measure DyadicShiftFamily :=
  Measure.infinitePi fun l : ℕ=>letI : NeZero (2^l) := ⟨by positivity⟩;cellShiftLaw (2^l)

instance : IsProbabilityMeasure dyadicShiftLaw := by
  unfold dyadicShiftLaw
  letI (l : ℕ) : NeZero (2^l) := ⟨by positivity⟩
  infer_instance

theorem measurePreserving_dyadicShift_eval (l : ℕ) :
    letI : NeZero (2^l) := ⟨by positivity⟩
    MeasurePreserving (fun θ : DyadicShiftFamily=>θ l) dyadicShiftLaw (cellShiftLaw (2^l)) := by
  refine ⟨measurable_pi_apply _,?_⟩
  exact Measure.infinitePi_map_eval _ l

theorem lintegral_shiftedAnnealedLaw_family {dfix : ℕ} (l : ℕ)
    (F : ShiftedWalkSpace dfix (2^l)→ℝ≥0∞) (hF : Measurable F) :
    letI : NeZero (2^l) := ⟨by positivity⟩
    (∫⁻ q : (Environment dfix×WalkSpace)×DyadicShiftFamily,F (q.1,q.2 l)
      ∂(annealedLaw dfix 0).prod dyadicShiftLaw)=
      ∫⁻ q,F q ∂shiftedAnnealedLaw dfix (2^l) := by
  letI : NeZero (2^l) := ⟨by positivity⟩
  have hm : Measurable (fun q : (Environment dfix×WalkSpace)×DyadicShiftFamily=>F (q.1,q.2 l)) :=
    hF.comp (measurable_fst.prodMk ((measurable_pi_apply l).comp measurable_snd))
  rw [lintegral_prod _ hm.aemeasurable,shiftedAnnealedLaw,lintegral_prod _ hF.aemeasurable]
  apply lintegral_congr
  intro q
  exact (measurePreserving_dyadicShift_eval l).lintegral_comp (hF.comp (measurable_const.prodMk measurable_id))

theorem ae_shiftFamily_quenchedExpectation_tsum_lt_top {dfix : ℕ}
    (l : ℕ→ℕ) (F : ∀ n,ShiftedWalkSpace dfix (2^l n)→ℝ≥0∞)
    (hF : ∀ n,Measurable (F n))
    (hS : (∑' n,letI : NeZero (2^l n) := ⟨by positivity⟩; ∫⁻ q,F n q ∂shiftedAnnealedLaw dfix (2^l n))<∞) :
    ∀ᵐ ω ∂environmentLaw dfix,∀ᵐ θ ∂dyadicShiftLaw,
      (∑' n,∫⁻ z,F n ((ω,z),θ (l n)) ∂quenchedLaw ω 0)<∞ := by
  let G (n : ℕ) (p : (Environment dfix×WalkSpace)×DyadicShiftFamily) := F n (p.1,p.2 (l n))
  have hG n : Measurable (G n) := (hF n).comp (measurable_fst.prodMk ((measurable_pi_apply _).comp measurable_snd))
  have hI : (∫⁻ p,∑' n,G n p ∂(annealedLaw dfix 0).prod dyadicShiftLaw)<∞ := by
    rw [lintegral_tsum fun n=>(hG n).aemeasurable]
    convert hS using 1
    congr 1
    funext n
    exact lintegral_shiftedAnnealedLaw_family (l n) (F n) (hF n)
  rw [lintegral_prod_symm _ (Measurable.tsum hG).aemeasurable] at hI
  have hm : Measurable (fun θ=>∫⁻ p : Environment dfix×WalkSpace,∑' n,G n (p,θ) ∂annealedLaw dfix 0) :=
    (Measurable.tsum hG).lintegral_prod_left'
  have ha := ae_lt_top hm hI.ne
  have htheta : ∀ᵐ θ ∂dyadicShiftLaw,∀ᵐ ω ∂environmentLaw dfix,
      (∑' n,∫⁻ z,F n ((ω,z),θ (l n)) ∂quenchedLaw ω 0)<∞ := by
    filter_upwards [ha] with θ hθ
    have hmeas : Measurable (fun p : Environment dfix×WalkSpace=>∑' n,G n (p,θ)) :=
      (Measurable.tsum hG).comp (measurable_id.prodMk measurable_const)
    rw [lintegral_annealedLaw 0 _ hmeas] at hθ
    have hωm : Measurable (fun ω=>∫⁻ z,∑' n,G n ((ω,z),θ) ∂quenchedLaw ω 0) := by
      simp_rw [←quenchedKernel_apply]
      exact hmeas.lintegral_kernel_prod_right
    filter_upwards [ae_lt_top hωm hθ.ne] with ω hω
    have hGn (n : ℕ) : AEMeasurable (fun z=>G n ((ω,z),θ)) (quenchedLaw ω 0) :=
      ((hG n).comp ((measurable_const.prodMk measurable_id).prodMk measurable_const)).aemeasurable
    rw [lintegral_tsum hGn] at hω
    exact hω
  -- Fubini interchanges the two initial sources of randomness.
  have hM (n : ℕ) : Measurable (fun p : Environment dfix×DyadicShiftFamily=>
      ∫⁻ z,F n ((p.1,z),p.2 (l n)) ∂quenchedLaw p.1 0) := by
    have h := (hF n).comp (show Measurable (fun p : (Environment dfix×DyadicShiftFamily)×WalkSpace=>
      ((p.1.1,p.2),p.1.2 (l n))) from
        ((measurable_fst.comp measurable_fst).prodMk measurable_snd).prodMk
          ((measurable_pi_apply _).comp (measurable_snd.comp measurable_fst)))
    let K : Kernel (Environment dfix×DyadicShiftFamily) WalkSpace := (quenchedKernel dfix 0).comap (Prod.fst : Environment dfix×DyadicShiftFamily→Environment dfix) measurable_fst
    have hh : Measurable (fun p : Environment dfix×DyadicShiftFamily=>∫⁻ z,F n ((p.1,z),p.2 (l n)) ∂K p) :=
      (show Measurable (Function.uncurry (fun (p : Environment dfix×DyadicShiftFamily) (z : WalkSpace)=>F n ((p.1,z),p.2 (l n)))) from h).lintegral_kernel_prod_right
    simpa [K,Kernel.comap_apply,quenchedKernel_apply] using hh
  have hset : MeasurableSet {p : Environment dfix×DyadicShiftFamily |
      (∑' n,∫⁻ z,F n ((p.1,z),p.2 (l n)) ∂quenchedLaw p.1 0)<∞} :=
    measurableSet_lt (Measurable.tsum hM) measurable_const
  exact (Measure.ae_ae_comm hset).2 htheta

theorem ae_shiftFamily_quenchedEvent_zero {dfix : ℕ}
    (l : ℕ→ℕ) (E : ∀ n,Set (ShiftedWalkSpace dfix (2^l n)))
    (hE : ∀ n,MeasurableSet (E n))
    (hS : (∑' n,letI : NeZero (2^l n) := ⟨by positivity⟩;
      shiftedAnnealedLaw dfix (2^l n) (E n))<∞) :
    ∀ᵐ ω ∂environmentLaw dfix,∀ᵐ θ ∂dyadicShiftLaw,
      Tendsto (fun n=>(quenchedLaw ω 0) {z | ((ω,z),θ (l n))∈E n}) atTop (𝓝 0) := by
  let F (n : ℕ) := (E n).indicator (fun _=> (1:ℝ≥0∞))
  have hF n : Measurable (F n) := measurable_const.indicator (hE n)
  have hI : (∑' n,letI : NeZero (2^l n) := ⟨by positivity⟩;
      ∫⁻ q,F n q ∂shiftedAnnealedLaw dfix (2^l n))<∞ := by
    convert hS using 1
    congr 1
    funext n
    letI : NeZero (2^l n) := ⟨by positivity⟩
    exact lintegral_indicator_one (hE n)
  filter_upwards [ae_shiftFamily_quenchedExpectation_tsum_lt_top l F hF hI] with ω hω
  filter_upwards [hω] with θ hθ
  refine (ENNReal.tendsto_atTop_zero_of_tsum_ne_top hθ.ne).congr fun n=>?_
  let G := fun z : WalkSpace=>((ω,z),θ (l n))
  have hG : Measurable G := (measurable_const.prodMk measurable_id).prodMk measurable_const
  have he : (F n ∘ G)=(G ⁻¹' E n).indicator (fun _=> (1:ℝ≥0∞)) := by
    funext z; simp [F,Set.indicator,Set.preimage]
  change (∫⁻ z,(F n ∘ G) z ∂quenchedLaw ω 0)=_
  rw [he]
  exact lintegral_indicator_one (hG (hE n))

theorem ae_shiftFamily_mixed_corrected_drift_tail_zero {dfix : ℕ} (hd : dfix=2∨dfix=3)
    (A : ℕ) (hA : 107≤A) (m : ℝ≥0) (hm : 1≤m) {ε : ℝ} (he : 0<ε)
    (i : Axis) (hi : i.val<dfix) :
    ∀ᵐ ω ∂environmentLaw dfix,∀ᵐ θ ∂dyadicShiftLaw,Tendsto (fun n : ℕ=>
      let T := (2:ℝ)^n
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      let u := shiftedCorrector (R:=R) κ (Pi.single i 1,s • Pi.single i 1)
      (quenchedLaw ω 0) {q : WalkSpace | ∃ t≤T.toNNReal*m,
        ε*a< |walkOccupation (fun z=>drift (shiftedTranslate z (ω,θ l)).1 0 i+
          shiftedGenerator u (shiftedTranslate z (ω,θ l))) t q|}) atTop (𝓝 0) := by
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
  exact ae_shiftFamily_quenchedEvent_zero (fun n=>mixedCutoffIndex A ((2:ℝ)^n)) E hE (tsum_mixed_corrected_drift_tail_lt_top hd A hA m hm he i hi)

end OrientedLines
