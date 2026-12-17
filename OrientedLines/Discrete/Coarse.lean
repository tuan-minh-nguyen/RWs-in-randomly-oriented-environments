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

/-! ### The bilinear form of the coarse-grained matrix -/

/-- **the bilinear form `(P, P') ↦ P · A(U) P'` of the coarse-grained matrix**: the energy
form of the two minimising pairs. The minimiser depends linearly on the datum, so this is
bilinear, and its quadratic form is the infimum of `(energy)`. -/
noncomputable def coarseBil (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ) :
    Datum d →ₗ[ℝ] Datum d →ₗ[ℝ] ℝ :=
  (U.energyBil σ κ).compl₁₂ (U.minimiser hU hσ κ) (U.minimiser hU hσ κ)

theorem coarseBil_apply (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ) (P P' : Datum d) :
    U.coarseBil hU hσ κ P P'
      = U.energyBil σ κ (U.minimiser hU hσ κ P) (U.minimiser hU hσ κ P') := rfl

theorem coarseBil_comm (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ) (P P' : Datum d) :
    U.coarseBil hU hσ κ P P' = U.coarseBil hU hσ κ P' P :=
  U.energyBil_comm σ κ _ _

/-- **the quadratic form of `A(U)` is the infimum of `(energy)`.** -/
theorem coarseForm_eq_coarseBil (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ) (P : Datum d) :
    U.coarseForm σ κ P.1 P.2 = U.coarseBil hU hσ κ P P := by
  rw [U.coarseForm_eq_of_isMin (fun x i => (hσ x i).le)
    (U.isAdmissible_minimiser hU hσ κ P) (fun z' hz' => U.energy_minimiser_le hU hσ κ P hz')]
  rfl

/-! ### The coarse-grained matrix is positive definite -/

/-- the mean of an admissible field is its datum -/
theorem edgeMean_of_isAdmissible (hsize : ∀ j, 0 < U.size j) {p q : Fin d → ℝ}
    {z : EdgePair d} (hadm : U.IsAdmissible p q z) (i : Fin d) :
    U.edgeMean z.1 i = p i ∧ U.edgeMean z.2 i = q i := by
  obtain ⟨u, hu, hgu⟩ := hadm.1
  constructor
  · have hz : z.1 = constField p + grad u := by
      rw [gradHom_apply] at hgu
      funext x j
      simp only [hgu, Pi.sub_apply, Pi.add_apply]
      ring
    rw [hz, U.edgeMean_add, U.edgeMean_grad_eq_zero (fun x hx =>
      U.eq_zero_of_mem_boundary hu hx) i, add_zero]
    exact U.edgeMean_of_const (F := constField p) (c := p i) hsize i (fun _ => rfl)
  · have hz : z.2 = constField q + (z.2 - constField q) := by
      funext x j
      simp only [Pi.sub_apply, Pi.add_apply]
      ring
    rw [hz, U.edgeMean_add, U.edgeMean_eq_zero_of_mem_solZero hadm.2 i, add_zero]
    exact U.edgeMean_of_const (F := constField q) (c := q i) hsize i (fun _ => rfl)

/-- **the coarse-grained matrix is positive definite**: zero energy forces the fields to
vanish on the cell, and taking means forces the datum to vanish. -/
theorem coarseForm_pos (hsize : ∀ j, 0 < U.size j) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ) {P : Datum d} (hP : P ≠ 0) :
    0 < U.coarseForm σ κ P.1 P.2 := by
  have hU : 0 < U.volume := U.volume_pos_iff.2 hsize
  rcases lt_or_eq_of_le (U.coarseForm_nonneg (fun x i => (hσ x i).le) κ P.1 P.2) with h | h
  · exact h
  exfalso
  set z : EdgePair d := U.minimiser hU hσ κ P with hzdef
  have hadm : U.IsAdmissible P.1 P.2 z := U.isAdmissible_minimiser hU hσ κ P
  have hzero : U.energy σ κ z = 0 := by
    rw [← U.coarseForm_eq_of_isMin (fun x i => (hσ x i).le) hadm
      (fun z' hz' => U.energy_minimiser_le hU hσ κ P hz')]
    exact h.symm
  -- both terms of the energy vanish
  have h1 : U.edgeInner z.1 (Box.mulHom σ z.1) = 0 ∧
      U.edgeInner (z.2 - U.streamOp κ z.1)
        (Box.mulHom (fun x i => (σ x i)⁻¹) (z.2 - U.streamOp κ z.1)) = 0 := by
    have ha := U.edgeInner_mulHom_self_nonneg (fun x i => (hσ x i).le) z.1
    have hb := U.edgeInner_mulHom_self_nonneg (fun x i => inv_nonneg.2 (hσ x i).le)
      (z.2 - U.streamOp κ z.1)
    rw [U.energy_eq] at hzero
    constructor <;> linarith
  -- the first field vanishes on the edges, so the stream operator vanishes
  have hF : ∀ e ∈ U.edges, z.1 e.1 e.2 = 0 := fun e he =>
    U.eq_zero_of_edgeInner_mulHom_self hU hσ h1.1 he
  have hstream : U.streamOp κ z.1 = 0 := by
    have : U.streamOp κ z.1 = U.streamOp κ 0 := U.streamOp_congr κ fun e he => by
      rw [hF e he]; rfl
    rw [this, ← U.streamHom_apply κ 0, map_zero]
  have hG : ∀ e ∈ U.edges, z.2 e.1 e.2 = 0 := by
    intro e he
    have := U.eq_zero_of_edgeInner_mulHom_self hU (fun x i => inv_pos.2 (hσ x i)) h1.2 he
    simpa [hstream] using this
  -- taking means
  refine hP (Prod.ext ?_ ?_) <;> funext i
  · have hmean := (U.edgeMean_of_isAdmissible hsize hadm i).1
    rw [U.edgeMean_eq_zero_of_eq_zero_on_edges i (fun x hx =>
      hF (x, i) (U.mem_edges.2 ⟨(Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩))] at hmean
    exact hmean.symm
  · have hmean := (U.edgeMean_of_isAdmissible hsize hadm i).2
    rw [U.edgeMean_eq_zero_of_eq_zero_on_edges i (fun x hx =>
      hG (x, i) (U.mem_edges.2 ⟨(Finset.mem_filter.1 hx).1, (Finset.mem_filter.1 hx).2⟩))] at hmean
    exact hmean.symm

end Box

end OrientedLines.Discrete
