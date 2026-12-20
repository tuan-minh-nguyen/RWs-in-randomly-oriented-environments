module

public import OrientedLines.Model.PathMean
public import OrientedLines.Model.SkeletonRewards

/-! # The free components at continuous times

We pass the quenched jump-chain martingales through the independent
exponential clock. We then restrict the filtration to the observed
positions and jump counts. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter Preorder
open scoped NNReal ENNReal
namespace OrientedLines
variable {dfix : ℕ}

/-- At time t the entire clock and only the choices already made are visible.
This filtration is larger than the actual history of the walk. -/
def clockSkeletonFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace WalkSpace) where
  seq t := {
    MeasurableSet' := fun A => MeasurableSet A ∧ ∀ g : ClockSpace,
      MeasurableSet[skeletonFiltration ((realizedJumpClock g).count t)] ((fun C : Skeleton => (g,C)) ⁻¹' A)
    measurableSet_empty := ⟨MeasurableSet.empty,fun g => @MeasurableSet.empty _ (skeletonFiltration ((realizedJumpClock g).count t))⟩
    measurableSet_compl := fun A hA => ⟨hA.1.compl,fun g => (hA.2 g).compl⟩
    measurableSet_iUnion := fun A hA => ⟨MeasurableSet.iUnion (fun n => (hA n).1),fun g => by
      rw [preimage_iUnion]
      exact MeasurableSet.iUnion fun n => (hA n).2 g⟩ }
  mono' := by
    intro s t hst A hA
    refine ⟨hA.1,fun g => ?_⟩
    exact skeletonFiltration.mono ((realizedJumpClock g).monotone_count (by exact_mod_cast hst)) _ (hA.2 g)
  le' := fun _ _ hA => hA.1

noncomputable def clockSubordinate (Z : ℕ → Skeleton → ℝ) (t : ℝ≥0) (z : WalkSpace) : ℝ :=
  Z ((realizedJumpClock z.1).count t) z.2

theorem stronglyAdapted_clockSubordinate (Z : ℕ → Skeleton → ℝ)
    (hZ : StronglyAdapted skeletonFiltration Z) :
    StronglyAdapted clockSkeletonFiltration (clockSubordinate Z) := by
  intro t
  apply Measurable.stronglyMeasurable
  intro A hA
  constructor
  · have hm : Measurable (fun p : Skeleton × ℕ => Z p.2 p.1) :=
      measurable_from_prod_countable_left (fun n => ((hZ n).mono (skeletonFiltration.le n)).measurable)
    exact (hm.comp (measurable_snd.prodMk ((measurable_count t).comp measurable_fst))) hA
  · intro g
    exact (hZ ((realizedJumpClock g).count t)).measurable hA

theorem martingale_clockSubordinate (ω : Environment dfix)
    (Z : ℕ → Skeleton → ℝ) (hZ : Martingale Z skeletonFiltration (skeletonLaw ω 0))
    (hI : ∀ t, Integrable (clockSubordinate Z t) (quenchedLaw ω 0)) :
    Martingale (clockSubordinate Z) clockSkeletonFiltration (quenchedLaw ω 0) := by
  let f := clockSubordinate Z
  let μ := quenchedLaw ω 0
  have hadp := stronglyAdapted_clockSubordinate Z hZ.stronglyAdapted
  refine ⟨hadp,fun s t hst => ?_⟩
  refine (ae_eq_condExp_of_forall_setIntegral_eq (clockSkeletonFiltration.le s) (hI t)
    (fun A hA _ => (hI s).integrableOn) (fun A hA _ => ?_) (hadp s).aestronglyMeasurable).symm
  have hA' : MeasurableSet A := hA.1
  have hsec (g : ClockSpace) :
      MeasurableSet[skeletonFiltration ((realizedJumpClock g).count s)] ((fun C : Skeleton => (g,C)) ⁻¹' A) :=
    hA.2 g
  have he (r : ℝ≥0) :
      (∫ z in A, f r z ∂μ) = ∫ g, ∫ C in ((fun C : Skeleton => (g,C)) ⁻¹' A),
      Z ((realizedJumpClock g).count r) C ∂skeletonLaw ω 0 ∂gapLaw := by
    rw [← integral_indicator hA']
    have hInt := (hI r).indicator hA'
    change Integrable (A.indicator (f r)) (gapLaw.prod (skeletonLaw ω 0)) at hInt
    change (∫ z, A.indicator (f r) z ∂gapLaw.prod (skeletonLaw ω 0)) = _
    rw [integral_prod _ hInt]
    apply integral_congr_ae
    filter_upwards with g
    rw [← integral_indicator ((measurable_prodMk_left hA'))]
    congr 1
  rw [he s,he t]
  apply integral_congr_ae
  filter_upwards with g
  exact hZ.setIntegral_eq ((realizedJumpClock g).monotone_count (by exact_mod_cast hst)) (hsec g)

theorem martingale_free_continuousPath_enlarged (ω : Environment dfix) (i : Axis)
    (hi : dfix ≤ (i : ℕ)) :
    Martingale (fun (t : ℝ≥0) z => (continuousPath 0 z t i : ℝ))
      clockSkeletonFiltration (quenchedLaw ω 0) := by
  exact martingale_clockSubordinate ω _ (martingale_free_skeleton ω i hi)
    (fun t => integrable_continuousPath_quenched ω t.coe_nonneg i)

theorem martingale_free_product_clock (ω : Environment dfix) (i j : Axis)
    (hi : dfix ≤ (i : ℕ)) (hj : dfix ≤ (j : ℕ)) :
    Martingale (fun (t : ℝ≥0) z => (continuousPath 0 z t i : ℝ)*(continuousPath 0 z t j : ℝ) -
      (if i=j then ((realizedJumpClock z.1).count t : ℝ)/3 else 0))
      clockSkeletonFiltration (quenchedLaw ω 0) := by
  apply martingale_clockSubordinate ω _ (martingale_free_skeleton_product ω i j hi hj)
  intro t
  have h := integrable_continuousPath_product_quenched ω i j t.coe_nonneg
  have hc := integrable_count_quenched ω t.coe_nonneg
  change Integrable (fun z => (continuousPath 0 z t i : ℝ)*(continuousPath 0 z t j : ℝ) -
      (if i=j then ((realizedJumpClock z.1).count t : ℝ)/3 else 0)) (quenchedLaw ω 0)
  by_cases hij : i=j
  · subst j
    simp only [if_true]
    exact h.sub (hc.div_const 3)
  · simpa only [hij,if_false,sub_zero] using h


/-- The position and jump count observed up to time t. -/
noncomputable def walkObservation (t : ℝ≥0) (z : WalkSpace) : ℕ × Lattice :=
  ((realizedJumpClock z.1).count t,continuousPath 0 z t)

theorem measurable_walkObservation (t : ℝ≥0) : Measurable (walkObservation t) :=
  ((measurable_count t).comp measurable_fst).prodMk (measurable_continuousPath 0 t)

noncomputable def walkHistoryFiltration : Filtration ℝ≥0 (inferInstance : MeasurableSpace WalkSpace) :=
  Filtration.natural walkObservation (fun t => (measurable_walkObservation t).stronglyMeasurable)

theorem measurable_walkState_skeletonFiltration (n : ℕ) :
    Measurable[skeletonFiltration n] (fun C : Skeleton => walkState 0 C n) := by
  cases n with
  | zero =>
      simp only [walkState_zero]
      exact measurable_const
  | succ n =>
      rw [show (fun C : Skeleton => walkState 0 C (n+1)) =
        prefixState 0 ∘ frestrictLe n from funext fun C => (prefixState_frestrictLe 0 C n).symm]
      exact (Measurable.of_discrete (f:=prefixState 0)).comp (fun A hA => ⟨A,hA,rfl⟩)

theorem measurable_walkObservation_clockSkeleton (t : ℝ≥0) :
    Measurable[clockSkeletonFiltration t] (walkObservation t) := by
  intro A hA
  refine ⟨measurable_walkObservation t hA,fun g => ?_⟩
  let n := (realizedJumpClock g).count t
  exact (show Measurable[skeletonFiltration n] (fun C => (n,walkState 0 C n)) from
    measurable_const.prodMk (measurable_walkState_skeletonFiltration n)) hA

theorem walkHistoryFiltration_le_clockSkeleton (t : ℝ≥0) :
    walkHistoryFiltration t ≤ clockSkeletonFiltration t := by
  change (⨆ s ≤ t, MeasurableSpace.comap (walkObservation s) inferInstance)≤_
  refine iSup₂_le fun s hst => ?_
  exact (measurable_walkObservation_clockSkeleton s).comap_le.trans (clockSkeletonFiltration.mono hst)

theorem measurable_walkObservation_history (t : ℝ≥0) :
    Measurable[walkHistoryFiltration t] (walkObservation t) := by
  exact (Filtration.stronglyAdapted_natural (u:=walkObservation)
    (fun t => (measurable_walkObservation t).stronglyMeasurable) t).measurable

theorem martingale_of_smaller_walkFiltration (ω : Environment dfix) (Z : ℝ≥0 → WalkSpace → ℝ)
    (hZ : Martingale Z clockSkeletonFiltration (quenchedLaw ω 0))
    (hZa : StronglyAdapted walkHistoryFiltration Z) :
    Martingale Z walkHistoryFiltration (quenchedLaw ω 0) := by
  let μ := quenchedLaw ω 0
  refine ⟨hZa,fun s t hst => ?_⟩
  refine (condExp_condExp_of_le (walkHistoryFiltration_le_clockSkeleton s) (clockSkeletonFiltration.le s)).symm.trans ?_
  refine (condExp_congr_ae (hZ.condExp_ae_eq hst)).trans ?_
  rw [condExp_of_stronglyMeasurable (walkHistoryFiltration.le s) (hZa s) (hZ.integrable s)]

theorem martingale_free_continuousPath (ω : Environment dfix) (i : Axis)
    (hi : dfix ≤ (i : ℕ)) :
    Martingale (fun (t : ℝ≥0) z => (continuousPath 0 z t i : ℝ))
      walkHistoryFiltration (quenchedLaw ω 0) := by
  apply martingale_of_smaller_walkFiltration ω _ (martingale_free_continuousPath_enlarged ω i hi)
  intro t
  exact ((Measurable.of_discrete (f:=fun p : ℕ × Lattice => (p.2 i:ℝ))).comp
    (measurable_walkObservation_history t)).stronglyMeasurable

theorem martingale_free_product_history_clock (ω : Environment dfix) (i j : Axis)
    (hi : dfix ≤ (i : ℕ)) (hj : dfix ≤ (j : ℕ)) :
    Martingale (fun (t : ℝ≥0) z => (continuousPath 0 z t i : ℝ)*(continuousPath 0 z t j : ℝ) -
      (if i=j then ((realizedJumpClock z.1).count t : ℝ)/3 else 0))
      walkHistoryFiltration (quenchedLaw ω 0) := by
  apply martingale_of_smaller_walkFiltration ω _ (martingale_free_product_clock ω i j hi hj)
  intro t
  exact ((Measurable.of_discrete (f:=fun p : ℕ × Lattice => (p.2 i:ℝ)*(p.2 j:ℝ) -
        (if i=j then (p.1:ℝ)/3 else 0))).comp (measurable_walkObservation_history t)).stronglyMeasurable

end OrientedLines
