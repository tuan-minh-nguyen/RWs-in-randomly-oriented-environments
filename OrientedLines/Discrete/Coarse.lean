module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import OrientedLines.Discrete.Energy

/-!
# The coarse-grained form of a cell

The manuscript defines the coarse-grained matrix `A(U)` of a cell by its quadratic form,

`½ P · A(U) P = inf ½ [ ⟨F, σF⟩_U + ⟨γ - κF, σ⁻¹(γ - κF)⟩_U ]`,

the display `(energy)`, over `F = p + ∇u` and `γ = q + j`. Both sides carry the same factor
one half, so `P · A(U) P` is the infimum of the energy itself: that infimum is `minEnergy`
here and the quadratic form `P ↦ P · A(U) P` is `coarseForm`. Since the infimum is attained
at exactly one pair, `coarseForm` is the energy of the minimiser.

## Main results

* `OrientedLines.Discrete.Box.minEnergy_eq_of_isMin`: the infimum is the energy of any
  minimising pair.
* `OrientedLines.Discrete.Box.minEnergy_le`: it is a lower bound for every admissible pair.
* `OrientedLines.Discrete.Box.coarseForm_nonneg`: the form is nonnegative.
-/

@[expose] public section

namespace OrientedLines.Discrete

namespace Box

variable {d : ℕ} (U : Box d)

/-- the energies of the admissible pairs of `(energy)` -/
def energyValues (σ : Site d → Fin d → ℝ) (κ : Site d → Fin d → Fin d → ℝ)
    (p q : Fin d → ℝ) : Set ℝ :=
  {e : ℝ | ∃ z : EdgePair d, U.IsAdmissible p q z ∧ U.energy σ κ z = e}

/-- **the infimum in the display `(energy)`** -/
noncomputable def minEnergy (σ : Site d → Fin d → ℝ) (κ : Site d → Fin d → Fin d → ℝ)
    (p q : Fin d → ℝ) : ℝ := sInf (U.energyValues σ κ p q)

/-- **the quadratic form `P ↦ P · A(U) P` of the coarse-grained matrix**, the infimum of
the display `(energy)` -/
noncomputable def coarseForm (σ : Site d → Fin d → ℝ) (κ : Site d → Fin d → Fin d → ℝ)
    (p q : Fin d → ℝ) : ℝ := U.minEnergy σ κ p q

theorem mem_energyValues {σ : Site d → Fin d → ℝ} {κ : Site d → Fin d → Fin d → ℝ}
    {p q : Fin d → ℝ} {z : EdgePair d} (h : U.IsAdmissible p q z) :
    U.energy σ κ z ∈ U.energyValues σ κ p q := ⟨z, h, rfl⟩

theorem energyValues_nonempty (σ : Site d → Fin d → ℝ) (κ : Site d → Fin d → Fin d → ℝ)
    (p q : Fin d → ℝ) : (U.energyValues σ κ p q).Nonempty :=
  ⟨U.energy σ κ (constField p, constField q),
    U.mem_energyValues ⟨by simp, by simp⟩⟩

theorem bddBelow_energyValues {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 ≤ σ x i)
    (κ : Site d → Fin d → Fin d → ℝ) (p q : Fin d → ℝ) :
    BddBelow (U.energyValues σ κ p q) := by
  refine ⟨0, ?_⟩
  rintro _ ⟨z, _, rfl⟩
  exact U.energy_nonneg hσ κ z

/-- the infimum is a lower bound for the energy of every admissible pair -/
theorem minEnergy_le {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 ≤ σ x i)
    (κ : Site d → Fin d → Fin d → ℝ) {p q : Fin d → ℝ} {z : EdgePair d}
    (hz : U.IsAdmissible p q z) : U.minEnergy σ κ p q ≤ U.energy σ κ z :=
  csInf_le (U.bddBelow_energyValues hσ κ p q) (U.mem_energyValues hz)

/-- **the infimum of `(energy)` is the energy of a minimising pair** -/
theorem minEnergy_eq_of_isMin {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 ≤ σ x i)
    {κ : Site d → Fin d → Fin d → ℝ} {p q : Fin d → ℝ} {z : EdgePair d}
    (hadm : U.IsAdmissible p q z)
    (hmin : ∀ z' : EdgePair d, U.IsAdmissible p q z' → U.energy σ κ z ≤ U.energy σ κ z') :
    U.minEnergy σ κ p q = U.energy σ κ z := by
  refine le_antisymm (U.minEnergy_le hσ κ hadm) ?_
  refine le_csInf (U.energyValues_nonempty σ κ p q) ?_
  rintro _ ⟨z', hz', rfl⟩
  exact hmin z' hz'

theorem coarseForm_eq_of_isMin {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 ≤ σ x i)
    {κ : Site d → Fin d → Fin d → ℝ} {p q : Fin d → ℝ} {z : EdgePair d}
    (hadm : U.IsAdmissible p q z)
    (hmin : ∀ z' : EdgePair d, U.IsAdmissible p q z' → U.energy σ κ z ≤ U.energy σ κ z') :
    U.coarseForm σ κ p q = U.energy σ κ z := by
  rw [coarseForm, U.minEnergy_eq_of_isMin hσ hadm hmin]

theorem minEnergy_nonneg {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 ≤ σ x i)
    (κ : Site d → Fin d → Fin d → ℝ) (p q : Fin d → ℝ) : 0 ≤ U.minEnergy σ κ p q := by
  refine le_csInf (U.energyValues_nonempty σ κ p q) ?_
  rintro _ ⟨z, _, rfl⟩
  exact U.energy_nonneg hσ κ z

theorem coarseForm_nonneg {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 ≤ σ x i)
    (κ : Site d → Fin d → Fin d → ℝ) (p q : Fin d → ℝ) : 0 ≤ U.coarseForm σ κ p q :=
  U.minEnergy_nonneg hσ κ p q

end Box

end OrientedLines.Discrete
