module

public import OrientedLines.Model.ClockCompensator
public import Mathlib.Probability.Process.Predictable

/-! # Predictable covariation of the free components (§2.4)

We pass to the natural path filtration, verify square integrability and
predictability, and identify the product compensator with the integral
of the actual jump rates. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal
namespace OrientedLines
variable {dfix : ℕ}

/-- The actual predictable quadratic covariation is t on the diagonal
and zero off the diagonal, in the compensated-product characterization. -/
theorem martingale_free_product_continuous (ω : Environment dfix) (i j : Axis)
    (hi : dfix ≤ (i : ℕ)) (hj : dfix ≤ (j : ℕ)) :
    Martingale (fun (t : ℝ≥0) z => (continuousPath 0 z t i:ℝ)*(continuousPath 0 z t j:ℝ) -
      (if i=j then (t:ℝ) else 0)) walkHistoryFiltration (quenchedLaw ω 0) := by
  have h := martingale_free_product_history_clock ω i j hi hj
  by_cases hij : i=j
  · subst j
    have hc := (martingale_count_compensated ω).smul (1/3:ℝ)
    have hadd := h.add hc
    convert hadd using 1
    funext t z
    simp only [Pi.add_apply,Pi.smul_apply,smul_eq_mul,if_true]
    ring
  · simpa only [hij,if_false] using h


theorem memLp_two_continuousPath_quenched (ω : Environment dfix) (i : Axis) (t : ℝ≥0) :
    MemLp (fun z => (continuousPath 0 z t i:ℝ)) 2 (quenchedLaw ω 0) := by
  have hm : Measurable (fun z : WalkSpace => (continuousPath 0 z t i:ℝ)) :=
    (Measurable.of_discrete (f:=fun p : Lattice => (p i:ℝ))).comp (measurable_continuousPath 0 t)
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  simpa only [pow_two] using integrable_continuousPath_product_quenched ω i i t.coe_nonneg

theorem predictable_free_covariation (F : Filtration ℝ≥0 (inferInstance : MeasurableSpace WalkSpace))
    (i j : Axis) :
    IsStronglyPredictable F (fun (t : ℝ≥0) (_ : WalkSpace) => if i=j then (t:ℝ) else 0) := by
  have hm : Measurable[F.predictable] (Prod.fst : ℝ≥0 × WalkSpace → ℝ≥0) := by
    rw [BorelSpace.measurable_eq (α:=ℝ≥0),borel_eq_generateFrom_Ioi ℝ≥0]
    refine @measurable_generateFrom _ _ F.predictable _ _ ?_
    rintro _ ⟨a,rfl⟩
    rw [show (Prod.fst : ℝ≥0 × WalkSpace → ℝ≥0) ⁻¹' Ioi a = Ioi a ×ˢ Set.univ from by ext p; simp]
    exact measurableSet_predictable_Ioi_prod (𝓕:=F) MeasurableSet.univ
  apply Measurable.stronglyMeasurable
  change Measurable[F.predictable] ((fun t : ℝ≥0 => if i=j then (t:ℝ) else 0) ∘ Prod.fst)
  apply Measurable.comp _ hm
  by_cases hij : i=j
  · simpa only [hij,if_true] using (NNReal.continuous_coe : Continuous (fun t : ℝ≥0 => (t:ℝ))).measurable
  · simpa only [hij,if_false] using (measurable_const : Measurable (fun _ : ℝ≥0 => (0:ℝ)))

noncomputable def pathHistoryFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace WalkSpace) :=
  Filtration.natural (fun t : ℝ≥0 => fun z => continuousPath 0 z t)
    (fun t => (measurable_continuousPath 0 t).stronglyMeasurable)

theorem measurable_continuousPath_history (t : ℝ≥0) :
    Measurable[pathHistoryFiltration t] (fun z => continuousPath 0 z t) :=
  (Filtration.stronglyAdapted_natural (u:=fun (t : ℝ≥0) z => continuousPath 0 z t)
    (fun t => (measurable_continuousPath 0 t).stronglyMeasurable) t).measurable

theorem pathHistoryFiltration_le_walkHistory (t : ℝ≥0) :
    pathHistoryFiltration t≤walkHistoryFiltration t := by
  change (⨆ s≤t, MeasurableSpace.comap (fun z => continuousPath 0 z s) inferInstance)≤_
  refine iSup₂_le fun s hst => ?_
  have h : Measurable[walkHistoryFiltration s] (fun z => continuousPath 0 z s) :=
    measurable_snd.comp (measurable_walkObservation_history s)
  exact h.comap_le.trans (walkHistoryFiltration.mono hst)

theorem martingale_of_pathHistory (ω : Environment dfix) (Z : ℝ≥0 → WalkSpace → ℝ)
    (hZ : Martingale Z walkHistoryFiltration (quenchedLaw ω 0))
    (hZa : StronglyAdapted pathHistoryFiltration Z) :
    Martingale Z pathHistoryFiltration (quenchedLaw ω 0) := by
  refine ⟨hZa,fun s t hst => ?_⟩
  refine (condExp_condExp_of_le (pathHistoryFiltration_le_walkHistory s) (walkHistoryFiltration.le s)).symm.trans ?_
  refine (condExp_congr_ae (hZ.condExp_ae_eq hst)).trans ?_
  rw [condExp_of_stronglyMeasurable (pathHistoryFiltration.le s) (hZa s) (hZ.integrable s)]

/-- Section 2.4: square-integrable free components and their predictable
quadratic covariation under the actual quenched walk law and its natural
path filtration. The covariation is expressed by a predictable continuous
compensator of the product martingale. -/
theorem free_components_predictable_covariation (ω : Environment dfix) (i j : Axis)
    (hi : dfix ≤ (i : ℕ)) (hj : dfix ≤ (j : ℕ)) :
    (∀ t : ℝ≥0, MemLp (fun z => (continuousPath 0 z t i:ℝ)) 2 (quenchedLaw ω 0)) ∧
    Martingale (fun (t : ℝ≥0) z => (continuousPath 0 z t i:ℝ)) pathHistoryFiltration (quenchedLaw ω 0) ∧
    Martingale (fun (t : ℝ≥0) z => (continuousPath 0 z t j:ℝ)) pathHistoryFiltration (quenchedLaw ω 0) ∧
    IsStronglyPredictable pathHistoryFiltration (fun (t : ℝ≥0) (_ : WalkSpace) => if i=j then (t:ℝ) else 0) ∧
    Continuous (fun t : ℝ≥0 => if i=j then (t:ℝ) else 0) ∧
    Martingale (fun (t : ℝ≥0) z => (continuousPath 0 z t i:ℝ)*(continuousPath 0 z t j:ℝ) -
      (if i=j then (t:ℝ) else 0)) pathHistoryFiltration (quenchedLaw ω 0) := by
  have hadp (k : Axis) : StronglyAdapted pathHistoryFiltration
      (fun (t : ℝ≥0) z => (continuousPath 0 z t k:ℝ)) := by
    intro t
    exact ((Measurable.of_discrete (f:=fun p : Lattice => (p k:ℝ))).comp
      (measurable_continuousPath_history t)).stronglyMeasurable
  refine ⟨memLp_two_continuousPath_quenched ω i,
    martingale_of_pathHistory ω _ (martingale_free_continuousPath ω i hi) (hadp i),
    martingale_of_pathHistory ω _ (martingale_free_continuousPath ω j hj) (hadp j),
    predictable_free_covariation _ i j,?_,?_⟩
  · by_cases hij : i=j
    · simpa only [hij,if_true] using (NNReal.continuous_coe : Continuous (fun t : ℝ≥0 => (t:ℝ)))
    · simpa only [hij,if_false] using (continuous_const : Continuous (fun _ : ℝ≥0 => (0:ℝ)))
  · apply martingale_of_pathHistory ω _ (martingale_free_product_continuous ω i j hi hj)
    intro t
    exact ((hadp i t).mul (hadp j t)).sub stronglyMeasurable_const


theorem sum_rate_jump_mul (ω : Environment dfix) (x : Lattice) (i j : Axis) :
    ∑ c : Choice, jumpRate ω x c*((spatialJump c i:ℝ)*(spatialJump c j:ℝ)) =
      if i=j then 1 else 0 := by
  have he := sum_choice_jump_mul ω x i j
  have hh : (∑ c : Choice, jumpRate ω x c*((spatialJump c i:ℝ)*(spatialJump c j:ℝ))) =
      3*∑ c : Choice, (jumpRate ω x c/3)*((spatialJump c i:ℝ)*(spatialJump c j:ℝ)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun c _ => by ring
  rw [hh,he]
  by_cases hij : i=j <;> simp [hij]

theorem integral_rate_free_covariation (ω : Environment dfix) (z : WalkSpace)
    (i j : Axis) (t : ℝ≥0) :
    (∫ r in (0:ℝ)..(t:ℝ), ∑ c : Choice, jumpRate ω (continuousPath 0 z r) c *
      ((spatialJump c i:ℝ)*(spatialJump c j:ℝ))) = if i=j then (t:ℝ) else 0 := by
  simp_rw [sum_rate_jump_mul]
  rw [intervalIntegral.integral_const]
  by_cases hij : i=j <;> simp [hij]

end OrientedLines
