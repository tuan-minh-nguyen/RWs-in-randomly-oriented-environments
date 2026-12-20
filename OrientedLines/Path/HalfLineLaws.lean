module

public import OrientedLines.Path.HalfLineCompact
public import OrientedLines.Whitt.ContinuousLimit

/-! # Convergence of continuous half-line path laws from compact restrictions -/

@[expose] public section
open MeasureTheory Filter Set Topology
open scoped Topology ENNReal NNReal
namespace OrientedLines

variable {E : Type*} [MetricSpace E] [SecondCountableTopology E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E]

scoped instance : MeasurableSpace C(PathUnitInterval,E) := borel _
scoped instance : BorelSpace C(PathUnitInterval,E) := ⟨rfl⟩
scoped instance : MeasurableSpace C(ℝ≥0,E) := borel _
scoped instance : BorelSpace C(ℝ≥0,E) := ⟨rfl⟩

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem measurableEmbedding_compactRestriction :
    MeasurableEmbedding (compactRestriction : C(ℝ≥0,E) → ℕ → C(PathUnitInterval,E)) :=
  isClosedEmbedding_compactRestriction.measurableEmbedding

theorem aemeasurable_halfLine_of_eval {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {Y : Ω → C(ℝ≥0,E)} (hY : ∀ t, AEMeasurable (fun p => Y p t) P) :
    AEMeasurable Y P := by
  apply measurableEmbedding_compactRestriction.aemeasurable_comp_iff.1
  apply aemeasurable_pi_lambda
  intro H
  apply Whitt.aemeasurable_continuousPath
  intro t
  exact hY (compactHorizonTime H t)

theorem measurable_halfLine_of_eval {Ω : Type*} [MeasurableSpace Ω] {Y : Ω → C(ℝ≥0,E)}
    (hY : ∀ t, Measurable (fun p => Y p t)) : Measurable Y := by
  apply measurableEmbedding_compactRestriction.measurable_comp_iff.1
  apply measurable_pi_lambda
  intro H
  apply Whitt.measurable_continuousPath
  intro t
  exact hY (compactHorizonTime H t)

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
theorem halfLine_measure_ext (P Q : Measure C(ℝ≥0,E)) [IsFiniteMeasure P]
    (h : ∀ H, P.map (fun f => compactRestriction f H) = Q.map (fun f => compactRestriction f H)) :
    P = Q := by
  classical
  apply measurableEmbedding_compactRestriction.map_injective
  let P₀ := P.map compactRestriction
  let ν (I : Finset ℕ) := P₀.map I.restrict
  let _ (I : Finset ℕ) : IsFiniteMeasure (ν I) := by dsimp [ν,P₀]; infer_instance
  have hP : IsProjectiveLimit P₀ ν := fun _ => rfl
  apply hP.unique
  intro I
  let H := I.sup id
  let r (f : C(PathUnitInterval,E)) (i : I) :=
    f.comp ((compactHorizonInverse H).comp (compactHorizonTime i.1))
  have hr : Measurable r := measurable_pi_lambda _ fun i => (ContinuousMap.continuous_precomp _).measurable
  have he : I.restrict ∘ compactRestriction = r ∘ (fun f : C(ℝ≥0,E) => compactRestriction f H) := by
    funext f i
    ext t
    change f (compactHorizonTime i t) = f (compactHorizonTime H (compactHorizonInverse H (compactHorizonTime i t)))
    have hle : (i:ℕ) ≤ H := Finset.le_sup (f := id) i.2
    have hi := compactHorizonTime_le i t
    have hi' : (compactHorizonTime i t : ℝ) ≤ (H:ℝ)+1 := by
      have hle' : (i:ℝ) ≤ H := by exact_mod_cast hle
      linarith only [hi,hle']
    rw [compactHorizonTime_inverse _ _ hi']
  unfold ν P₀
  rw [Measure.map_map I.measurable_restrict measurableEmbedding_compactRestriction.measurable,
    Measure.map_map I.measurable_restrict measurableEmbedding_compactRestriction.measurable, he,
    ← Measure.map_map hr (continuous_compactRestriction H).measurable,
    ← Measure.map_map hr (continuous_compactRestriction H).measurable, h]

omit [SecondCountableTopology E] [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
/-- Countably many compact restrictions are tight jointly, since their
compatible inverse image of a product of compact sets is compact. -/
theorem isTightMeasureSet_halfLine (S : Set (Measure C(ℝ≥0,E)))
    (h : ∀ H, IsTightMeasureSet (Measure.map (fun f => compactRestriction f H) '' S)) :
    IsTightMeasureSet S := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
  intro ε hε
  let d (H : ℕ) : ℝ≥0∞ := ε * (2⁻¹ : ℝ≥0∞)^(H+1)
  have hd (H : ℕ) : 0 < d H := by
    unfold d
    exact ENNReal.mul_pos hε.ne' (by simp)
  choose K hK hprob using fun H =>
    isTightMeasureSet_iff_exists_isCompact_measure_compl_le.1 (h H) (d H) (hd H)
  let KP := compactRestriction ⁻¹' Set.pi Set.univ K
  have hKP : IsCompact KP :=
    isClosedEmbedding_compactRestriction.isCompact_preimage (isCompact_univ_pi hK)
  refine ⟨KP,hKP,fun P hp => ?_⟩
  have hsub : KPᶜ ⊆ ⋃ H : ℕ, (fun f => compactRestriction f H) ⁻¹' (K H)ᶜ := by
    intro f hf
    by_contra hf'
    apply hf
    intro H _
    by_contra h'
    exact hf' (Set.mem_iUnion.2 ⟨H,h'⟩)
  refine (measure_mono hsub).trans ((measure_iUnion_le _).trans ?_)
  calc
    _ ≤ ∑' H, d H := ENNReal.tsum_le_tsum fun H => by
      have hh := hprob H _ ⟨P,hp,rfl⟩
      rwa [Measure.map_apply (continuous_compactRestriction H).measurable
        (hK H).isClosed.measurableSet.compl] at hh
    _ = ε := by
      unfold d
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv]
      rw [ENNReal.inv_mul_cancel (by simp) (by simp), mul_one]

omit [CompleteSpace E] [MeasurableSpace E] [BorelSpace E] in
/-- The compact restrictions determine the half-line weak limit once
the path laws are tight. -/
theorem tendstoInDistribution_halfLine {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {Y : ℕ → Ω → C(ℝ≥0,E)} {Z : Ω' → C(ℝ≥0,E)}
    (hY : ∀ n, AEMeasurable (Y n) P) (hZ : AEMeasurable Z Q)
    (htight : IsTightMeasureSet (Set.range fun n => P.map (Y n)))
    (h : ∀ H, TendstoInDistribution (fun n p => compactRestriction (Y n p) H)
      atTop (fun p => compactRestriction (Z p) H) (fun _ => P) Q) :
    TendstoInDistribution Y atTop Z (fun _ => P) Q := by
  let : SecondCountableTopology C(ℝ≥0,E) := isEmbedding_compactRestriction.secondCountableTopology
  let μs : ℕ → ProbabilityMeasure C(ℝ≥0,E) :=
    fun n => ⟨P.map (Y n), Measure.isProbabilityMeasure_map (hY n)⟩
  let μ : ProbabilityMeasure C(ℝ≥0,E) := ⟨Q.map Z, Measure.isProbabilityMeasure_map hZ⟩
  refine ⟨hY,hZ,?_⟩
  change Tendsto μs atTop (𝓝 μ)
  have hcompact : IsCompact (closure (Set.range μs)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply htight.subset
    rintro _ ⟨_, ⟨n,rfl⟩,rfl⟩
    exact ⟨n,rfl⟩
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ν,-,φ,hφ,hconv⟩ := hcompact.tendsto_subseq (fun n => subset_closure (Set.mem_range_self (ns n)))
  refine ⟨φ,?_⟩
  have hnsφ : Tendsto (fun n => ns (φ n)) atTop atTop := hns.comp hφ.tendsto_atTop
  have heq : ν = μ := by
    apply ProbabilityMeasure.toMeasure_injective
    apply halfLine_measure_ext
    intro H
    have hc := continuous_compactRestriction (E := E) H
    have hν := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
      (fun n => μs (ns (φ n))) ν hconv hc
    have hm : Tendsto (fun n => (μs n).map hc.measurable.aemeasurable) atTop
        (𝓝 (μ.map hc.measurable.aemeasurable)) := by
      have hh := (h H).tendsto
      convert! hh using 1
      · congr 1
        funext n
        apply ProbabilityMeasure.toMeasure_injective
        exact AEMeasurable.map_map_of_aemeasurable hc.measurable.aemeasurable (hY n)
      · congr 1
        apply ProbabilityMeasure.toMeasure_injective
        exact AEMeasurable.map_map_of_aemeasurable hc.measurable.aemeasurable hZ
    exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hν (hm.comp hnsφ))
  change Tendsto (fun n => μs (ns (φ n))) atTop (𝓝 ν) at hconv
  rw [heq] at hconv
  exact hconv

end OrientedLines
