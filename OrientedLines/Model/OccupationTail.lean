module
public import OrientedLines.Model.FiniteLineMaximal

/-! # Occupation probabilities from finite-line approximation -/
@[expose] public section
open MeasureTheory Set Finset
open scoped ENNReal NNReal
namespace OrientedLines
open Discrete
variable {dfix R : ℕ} [NeZero R]

theorem walkOccupation_add_fun (f g : Lattice→ℝ) (t : ℝ≥0) (z : WalkSpace) :
    walkOccupation (fun x=>f x+g x) t z=walkOccupation f t z+walkOccupation g t z := by
  unfold walkOccupation
  exact intervalIntegral.integral_add
    ((realizedJumpClock z.1).intervalIntegrable_subordinate (f ∘ walkState 0 z.2) 0 t)
    ((realizedJumpClock z.1).intervalIntegrable_subordinate (g ∘ walkState 0 z.2) 0 t)

theorem abs_walkOccupation_le_abs_fun (f : Lattice→ℝ) (t : ℝ≥0) (z : WalkSpace) :
    |walkOccupation f t z|≤walkOccupation (fun x=>|f x|) t z := by
  unfold walkOccupation
  rw [← Real.norm_eq_abs]
  exact intervalIntegral.norm_integral_le_integral_norm t.coe_nonneg

theorem measure_shifted_occupation_tail_le (f : ShiftedEnvironment dfix R→ℝ)
    (hf : Measurable f) (S : ℝ≥0) {a : ℝ} (ha : 0<a) :
    shiftedAnnealedLaw dfix R {q : ShiftedWalkSpace dfix R | ∃ t≤S,
      a < |walkOccupation (fun x=>f (shiftedTranslate x (q.1.1,q.2))) t q.1.2|} ≤
      (∫⁻ q : ShiftedWalkSpace dfix R,occupationRunningSquare
        (fun x=>f (shiftedTranslate x (q.1.1,q.2))) S q.1.2
        ∂shiftedAnnealedLaw dfix R)/ENNReal.ofReal (a^2) := by
  let F := fun q : ShiftedWalkSpace dfix R=>occupationRunningSquare
    (fun x=>f (shiftedTranslate x (q.1.1,q.2))) S q.1.2
  have hF : Measurable F := measurable_shifted_occupationRunningSquare f hf S
  refine (measure_mono (t:= {q | ENNReal.ofReal (a^2)≤F q}) ?_).trans
    (meas_ge_le_lintegral_div hF.aemeasurable (by positivity) ENNReal.ofReal_ne_top)
  rintro q ⟨t,ht,h⟩
  change ENNReal.ofReal (a^2)≤F q
  refine le_trans ?_ (le_iSup (fun u : Iic S=>ENNReal.ofReal
    ((walkOccupation (fun x=>f (shiftedTranslate x (q.1.1,q.2))) u.1 q.1.2)^2)) ⟨t,ht⟩)
  exact ENNReal.ofReal_le_ofReal (by rw [←sq_abs (walkOccupation _ t _)];exact pow_le_pow_left₀ ha.le h.le 2)

theorem measure_shifted_occupation_tail_L1_le (f : ShiftedEnvironment dfix R→ℝ)
    (hf : Measurable f) (S : ℝ≥0) {a : ℝ} (ha : 0<a) :
    shiftedAnnealedLaw dfix R {q : ShiftedWalkSpace dfix R | ∃ t≤S,
      a < |walkOccupation (fun x=>f (shiftedTranslate x (q.1.1,q.2))) t q.1.2|}≤
      (S:ℝ≥0∞)*(∫⁻ w,ENNReal.ofReal |f w| ∂shiftedEnvironmentLaw R dfix)/ENNReal.ofReal a := by
  let F := fun q : ShiftedWalkSpace dfix R=>ENNReal.ofReal
    (walkOccupation (fun x=>|f (shiftedTranslate x (q.1.1,q.2))|) S q.1.2)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp
    (measurable_shifted_stationaryOccupation (fun w=>|f w|) hf.abs S)
  rw [←lintegral_shifted_stationaryOccupation (fun w=>|f w|) hf.abs (fun _=>abs_nonneg _) S]
  refine (measure_mono (t:={q | ENNReal.ofReal a≤F q}) ?_).trans
    (meas_ge_le_lintegral_div hF.aemeasurable (by positivity) ENNReal.ofReal_ne_top)
  rintro q ⟨t,ht,h⟩
  apply ENNReal.ofReal_le_ofReal
  exact h.le.trans ((abs_walkOccupation_le_abs_fun _ t _).trans
    (walkOccupation_mono _ (fun _=>abs_nonneg _) ht _))

/-- The three-term occupation probability estimate in the proof of Lemma 6.2.
The finite-line part, current, and remainder are observables of the actual
shifted environment process. -/
theorem measure_shifted_occupation_decomposition_le
    (b e : ShiftedEnvironment dfix R→ℝ) (V : Axis→ShiftedEnvironment dfix R→ℝ)
    (D : ℝ) (hD : (R:ℝ)≤D)
    (hb : Measurable[finiteLineSigma dfix R D] b)
    (hb₂ : MemLp b 2 (shiftedEnvironmentLaw R dfix))
    (he : Measurable e) (hV : ∀ j,Measurable (V j))
    (hV₂ : ∀ j,MemLp (V j) 2 (shiftedEnvironmentLaw R dfix))
    (S : ℝ≥0) (hS : 0<S) {a : ℝ} (ha : 0<a) :
    shiftedAnnealedLaw dfix R {q : ShiftedWalkSpace dfix R | ∃ t≤S,
      3*a < |walkOccupation (fun x=>
        b (shiftedTranslate x (q.1.1,q.2))-(∫ w,b w ∂shiftedEnvironmentLaw R dfix)+
        shiftedCurrentDivergence V (shiftedTranslate x (q.1.1,q.2))+
        e (shiftedTranslate x (q.1.1,q.2))) t q.1.2|} ≤
      ENNReal.ofReal (107136*(S:ℝ)*D^2*(1+Real.log (1+(S:ℝ)/D^2))*‖hb₂.toLp b‖^2)/
        ENNReal.ofReal (a^2)+
      (72*(S:ℝ≥0∞)*∑ j : Axis,∫⁻ w,ENNReal.ofReal ((V j w)^2)
        ∂shiftedEnvironmentLaw R dfix)/ENNReal.ofReal (a^2)+
      (S:ℝ≥0∞)*(∫⁻ w,ENNReal.ofReal |e w| ∂shiftedEnvironmentLaw R dfix)/ENNReal.ofReal a := by
  let f := fun w=>b w-(∫ w,b w ∂shiftedEnvironmentLaw R dfix)
  let g := shiftedCurrentDivergence V
  let A (v : ShiftedEnvironment dfix R→ℝ) :=
    {q : ShiftedWalkSpace dfix R | ∃ t≤S,
      a < |walkOccupation (fun x=>v (shiftedTranslate x (q.1.1,q.2))) t q.1.2|}
  have hf : Measurable f := (hb.mono (finiteLineSigma_le R D) le_rfl).sub_const _
  have hg : Measurable g := Finset.measurable_sum _ (fun j _ => ((hV j).comp (measurePreserving_shiftedTranslate _).measurable).sub (hV j))
  have h₁ := (measure_shifted_occupation_tail_le f hf S ha).trans
    (ENNReal.div_le_div_right (lintegral_shifted_finiteLine_max_le D hD b hb hb₂ S hS) _)
  have h₂ := (measure_shifted_occupation_tail_le g hg S ha).trans
    (ENNReal.div_le_div_right (lintegral_shifted_currentDivergenceRunningSquare_le V hV hV₂ S) _)
  have h₃ := measure_shifted_occupation_tail_L1_le e he S ha
  have hsub : {q : ShiftedWalkSpace dfix R | ∃ t≤S,3*a <
      |walkOccupation (fun x=>f (shiftedTranslate x (q.1.1,q.2))+
        g (shiftedTranslate x (q.1.1,q.2))+e (shiftedTranslate x (q.1.1,q.2))) t q.1.2|}
      ⊆ A f ∪ A g ∪ A e := by
    rintro q ⟨t,ht,h⟩
    by_contra hn
    simp only [Set.mem_union,not_or] at hn
    have h₁ : |walkOccupation (fun x=>f (shiftedTranslate x (q.1.1,q.2))) t q.1.2|≤a :=
      le_of_not_gt fun h=>hn.1.1 ⟨t,ht,h⟩
    have h₂ : |walkOccupation (fun x=>g (shiftedTranslate x (q.1.1,q.2))) t q.1.2|≤a :=
      le_of_not_gt fun h=>hn.1.2 ⟨t,ht,h⟩
    have h₃ : |walkOccupation (fun x=>e (shiftedTranslate x (q.1.1,q.2))) t q.1.2|≤a :=
      le_of_not_gt fun h=>hn.2 ⟨t,ht,h⟩
    rw [walkOccupation_add_fun,walkOccupation_add_fun] at h
    let x := walkOccupation (fun x=>f (shiftedTranslate x (q.1.1,q.2))) t q.1.2
    let y := walkOccupation (fun x=>g (shiftedTranslate x (q.1.1,q.2))) t q.1.2
    let z := walkOccupation (fun x=>e (shiftedTranslate x (q.1.1,q.2))) t q.1.2
    have hh := (abs_add_le (x+y) z).trans (add_le_add (abs_add_le x y) (le_refl |z|))
    change 3*a < |x+y+z| at h
    change |x|≤a at h₁
    change |y|≤a at h₂
    change |z|≤a at h₃
    linarith
  exact (measure_mono hsub).trans ((measure_union_le _ _).trans
    (add_le_add ((measure_union_le _ _).trans (add_le_add h₁ h₂)) h₃))

end OrientedLines
