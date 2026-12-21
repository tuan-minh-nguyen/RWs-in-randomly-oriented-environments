module

public import OrientedLines.Discrete.AdjointExpectedContraction
public import Mathlib.MeasureTheory.Order.Lattice

/-! # Maximum absolute stream coefficient in a finite cell. -/

@[expose] public section

namespace OrientedLines.Discrete.Box
open Finset MeasureTheory
variable {d : ℕ} (U : Box d)

noncomputable def plaquetteAbsOption (κ : Site d→Fin d→Fin d→ℝ) :
    Option ↥U.plaquettes→ℝ
  | none => 0
  | some p => |κ p.val.1 p.val.2.1 p.val.2.2|

/-- The maximum absolute stream coefficient on a cell (zero on an empty set
of plaquettes). -/
noncomputable def maxPlaquetteAbs (κ : Site d→Fin d→Fin d→ℝ) : ℝ :=
  (Finset.univ : Finset (Option ↥U.plaquettes)).sup' ⟨none,Finset.mem_univ _⟩ (U.plaquetteAbsOption κ)

theorem maxPlaquetteAbs_nonneg (κ : Site d→Fin d→Fin d→ℝ) : 0≤U.maxPlaquetteAbs κ :=
  Finset.le_sup' (U.plaquetteAbsOption κ) (Finset.mem_univ none)

theorem abs_plaquette_le_maxPlaquetteAbs (κ : Site d→Fin d→Fin d→ℝ) (p : ↥U.plaquettes) :
    |κ p.val.1 p.val.2.1 p.val.2.2|≤U.maxPlaquetteAbs κ :=
  Finset.le_sup' (U.plaquetteAbsOption κ) (Finset.mem_univ (some p))

theorem measurable_maxPlaquetteAbs {Ω : Type*} [MeasurableSpace Ω]
    {κ : Ω→Site d→Fin d→Fin d→ℝ}
    (hκ : ∀ x i j,Measurable fun ω=>κ ω x i j) :
    Measurable fun ω=>U.maxPlaquetteAbs (κ ω) := by
  unfold maxPlaquetteAbs
  have hm : ∀ p : Option ↥U.plaquettes, p∈(Finset.univ : Finset (Option ↥U.plaquettes)) →
      Measurable (fun ω=>U.plaquetteAbsOption (κ ω) p) := by
    intro p _
    cases p with
    | none => exact measurable_const
    | some p => exact (hκ p.val.1 p.val.2.1 p.val.2.2).abs
  convert Finset.measurable_sup' ⟨none,Finset.mem_univ _⟩ hm using 1
  funext ω
  exact (Finset.sup'_apply (⟨none,Finset.mem_univ none⟩ : (Finset.univ : Finset (Option ↥U.plaquettes)).Nonempty)
    (fun p ω=>U.plaquetteAbsOption (κ ω) p) ω).symm

open scoped ENNReal
theorem memLp_maxPlaquetteAbs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (r : ℝ≥0∞) {κ : Ω→Site d→Fin d→Fin d→ℝ}
    (hκm : ∀ x i j,Measurable fun ω=>κ ω x i j)
    (hκ : ∀ x i j,MemLp (fun ω=>κ ω x i j) r μ) :
    MemLp (fun ω=>U.maxPlaquetteAbs (κ ω)) r μ := by
  let F := fun (p : Option ↥U.plaquettes) ω=>U.plaquetteAbsOption (κ ω) p
  have hF (p : Option ↥U.plaquettes) : MemLp (F p) r μ := by
    cases p with
    | none => exact MemLp.zero
    | some p => simpa only [F,plaquetteAbsOption,Real.norm_eq_abs] using
        (hκ p.val.1 p.val.2.1 p.val.2.2).norm
  have hm := memLp_finsetSum (Finset.univ : Finset (Option ↥U.plaquettes)) (fun p _=>hF p)
  apply hm.mono' (U.measurable_maxPlaquetteAbs hκm).aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro ω
  rw [Real.norm_eq_abs,abs_of_nonneg (U.maxPlaquetteAbs_nonneg (κ ω))]
  unfold maxPlaquetteAbs
  apply Finset.sup'_le
  intro p hp
  exact Finset.single_le_sum (fun q _=>by cases q <;> simp [F,plaquetteAbsOption]) hp

theorem memLp_maxPlaquetteAbs_two {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {κ : Ω→Site d→Fin d→Fin d→ℝ}
    (hκm : ∀ x i j,Measurable fun ω=>κ ω x i j)
    (hκ : ∀ x i j,MemLp (fun ω=>κ ω x i j) 2 μ) :
    MemLp (fun ω=>U.maxPlaquetteAbs (κ ω)) 2 μ :=
  U.memLp_maxPlaquetteAbs 2 hκm hκ

end OrientedLines.Discrete.Box
