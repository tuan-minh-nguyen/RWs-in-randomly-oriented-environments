-- Ported to the Lean module system from RWs-in-square-ice, SquareIce/Probability/Whitt/ContinuousLimit.lean.
/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

Adapted from facebookresearch/atlas-lean, commit
5faf17acdf1a0302c05c508b386ff2b86804bebd,
MathlibExt/Probability/ContinuousPathConvergence.lean.
See THIRD_PARTY_NOTICES.md for the upstream notice and licence.
-/
module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Constructions.Projective
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import Mathlib.Topology.ContinuousMap.SecondCountableSpace
public import Mathlib.Topology.ContinuousMap.Compact

/-! # Weak convergence of laws on continuous paths

For paths with values in a complete separable metric space we apply
Prokhorov's theorem and identify each subsequential limit by its
finite-dimensional distributions. -/

@[expose] public section

open Filter MeasureTheory Set Topology
open scoped Topology

namespace OrientedLines.Whitt

noncomputable section

private theorem continuous_restrict_path {T E : Type*} [TopologicalSpace T] [TopologicalSpace E]
    (I : Finset T) :
    Continuous (fun f : C(T, E) => I.restrict (fun t => f t)) :=
  continuous_pi fun t => continuous_eval_const (t : T)

variable {T E : Type*} [MetricSpace T] [CompactSpace T] [MetricSpace E]
  [CompleteSpace E] [SecondCountableTopology E] [MeasurableSpace E]
  [BorelSpace E] [MeasurableSpace C(T, E)] [BorelSpace C(T, E)]

private theorem measurableEmbedding_restrict_path {s : Set T} [Countable s] (hs_dense : Dense s) :
    MeasurableEmbedding (fun f : C(T, E) => fun t : s => f t) := by
  let e := fun f : C(T, E) => fun t : s => f t
  have he : Continuous e := continuous_pi fun t => continuous_eval_const (t : T)
  have he_injective : Function.Injective e := by
    intro f g hfg
    apply ContinuousMap.coe_injective
    apply hs_dense.denseRange_val.equalizer f.continuous g.continuous
    simpa only [e, Function.comp_def] using hfg
  exact he.measurableEmbedding he_injective

/-- We check measurability of continuous sample paths at each fixed time. -/
theorem measurable_continuousPath {Ω : Type*} [MeasurableSpace Ω] {X : Ω → C(T, E)}
    (h : ∀ t, Measurable (fun ω => X ω t)) : Measurable X := by
  obtain ⟨s, hs_countable, hs_dense⟩ := TopologicalSpace.exists_countable_dense T
  let _ : Countable s := hs_countable
  apply (measurableEmbedding_restrict_path (E := E) hs_dense).measurable_comp_iff.mp
  exact measurable_pi_iff.mpr fun t => h t

/-- Almost-everywhere measurability of continuous paths is also tested
at fixed times. Only a countable dense set is used in the proof. -/
theorem aemeasurable_continuousPath {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Ω → C(T, E)} (h : ∀ t, AEMeasurable (fun ω => X ω t) P) : AEMeasurable X P := by
  obtain ⟨s, hs_countable, hs_dense⟩ := TopologicalSpace.exists_countable_dense T
  let _ : Countable s := hs_countable
  apply (measurableEmbedding_restrict_path (E := E) hs_dense).aemeasurable_comp_iff.mp
  exact aemeasurable_pi_iff.mpr fun t => h t

/-- Equality in law on a continuous path space from finite restrictions. -/
theorem continuousPath_measure_ext_of_finset_eval (μ ν : Measure C(T, E))
    [IsFiniteMeasure μ]
    (h : ∀ I : Finset T, μ.map (fun f => I.restrict (fun t => f t)) =
        ν.map (fun f => I.restrict (fun t => f t))) : μ = ν := by
  classical
  obtain ⟨s, hs_countable, hs_dense⟩ := TopologicalSpace.exists_countable_dense T
  let _ : Countable s := hs_countable
  let e := fun f : C(T, E) => fun t : s => f t
  have he : Continuous e := continuous_pi fun t => continuous_eval_const (t : T)
  apply (measurableEmbedding_restrict_path (E := E) hs_dense).map_injective
  let P := fun I : Finset s => (μ.map e).map I.restrict
  let _ (I : Finset s) : IsFiniteMeasure (P I) := by dsimp [P]; infer_instance
  have hμ : IsProjectiveLimit (μ.map e) P := fun _ => rfl
  apply hμ.unique
  intro J
  let I := J.image fun t : s => (t : T)
  have hdj (j : J) : (j : T) ∈ I := Finset.mem_image.2 ⟨j, j.2, rfl⟩
  let r := fun x : I → E => fun j : J => x ⟨(j : T), hdj j⟩
  have hr : Measurable r :=
    measurable_pi_iff.mpr fun j => measurable_pi_apply (⟨(j : T), hdj j⟩ : I)
  have hmap := congrArg (fun ρ : Measure (I → E) => ρ.map r) (h I)
  rw [Measure.map_map hr (continuous_restrict_path I).measurable,
      Measure.map_map hr (continuous_restrict_path I).measurable] at hmap
  unfold P
  rw [Measure.map_map J.measurable_restrict he.measurable,
      Measure.map_map J.measurable_restrict he.measurable]
  exact hmap.symm

/-- Tightness and convergence of the finite-dimensional distributions on
a compact time interval suffice for convergence in the uniform topology. -/
theorem tendstoInDistribution_continuousPath {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω'] {P : Measure Ω} {Q : Measure Ω'}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {X : ℕ → Ω → C(T, E)} {Y : Ω' → C(T, E)}
    (hX : ∀ n, AEMeasurable (X n) P) (hY : AEMeasurable Y Q)
    (htight : IsTightMeasureSet (Set.range fun n => P.map (X n)))
    (hfdd : ∀ I : Finset T, TendstoInDistribution
      (fun n ω => I.restrict (fun t => X n ω t)) atTop (fun ω => I.restrict (fun t => Y ω t))
      (fun _ => P) Q) :
    TendstoInDistribution X atTop Y (fun _ => P) Q := by
  let μs : ℕ → ProbabilityMeasure C(T, E) := fun n =>
    ⟨P.map (X n), Measure.isProbabilityMeasure_map (hX n)⟩
  let μ : ProbabilityMeasure C(T, E) :=
    ⟨Q.map Y, Measure.isProbabilityMeasure_map hY⟩
  refine ⟨hX, hY, ?_⟩
  change Tendsto μs atTop (𝓝 μ)
  have hcompact : IsCompact (closure (Set.range μs)) := by
    apply isCompact_closure_of_isTightMeasureSet
    apply htight.subset
    rintro _ ⟨_, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  apply tendsto_of_subseq_tendsto
  intro ns hns
  have hmem : ∀ n, μs (ns n) ∈ closure (Set.range μs) := fun n =>
    subset_closure (Set.mem_range_self (ns n))
  obtain ⟨ν, -, φ, hφ, hconv⟩ := hcompact.tendsto_subseq hmem
  refine ⟨φ, ?_⟩
  have hnsφ : Tendsto (fun n => ns (φ n)) atTop atTop := hns.comp hφ.tendsto_atTop
  have hν : ν = μ := by
    apply ProbabilityMeasure.toMeasure_injective
    apply continuousPath_measure_ext_of_finset_eval
    intro I
    have he := continuous_restrict_path (E := E) I
    have hcluster := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous
        (fun n => μs (ns (φ n))) ν hconv he
    have hlimit : Tendsto (fun n => (μs n).map he.measurable.aemeasurable)
        atTop (𝓝 (μ.map he.measurable.aemeasurable)) := by
      have h := (hfdd I).tendsto
      convert! h using 1
      · congr 1
        funext n
        apply ProbabilityMeasure.toMeasure_injective
        exact AEMeasurable.map_map_of_aemeasurable he.measurable.aemeasurable (hX n)
      · congr 1
        apply ProbabilityMeasure.toMeasure_injective
        exact AEMeasurable.map_map_of_aemeasurable he.measurable.aemeasurable hY
    exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hcluster (hlimit.comp hnsφ))
  simpa only [Function.comp_def, hν] using hconv

end
end OrientedLines.Whitt
