module

public import OrientedLines.Analysis.QuadraticMin
public import OrientedLines.Discrete.Stream

/-!
# The energy of a cell and its minimiser

The variational problem `(energy)` of the manuscript: for a datum `P = (p, q)` and a cell
`U` carrying a positive diagonal edge field `σ` and plaquette coefficients `κ`, minimise

`⟨F, σF⟩_U + ⟨γ - κ_U F, σ⁻¹(γ - κ_U F)⟩_U`

over `F = p + ∇u` with `∇u ∈ L²_pot,0(U)` and `γ = q + j` with `j ∈ L²_sol,0(U)`.

The energy is the quadratic function of the pair `(∇u, j)` attached to the bilinear form
`energyBil`, which is symmetric and, on the finite-dimensional space
`L²_pot,0(U) × L²_sol,0(U)`, positive definite. So the elementary facts of
`OrientedLines.Analysis.QuadraticMin` give the unique minimising pair of the manuscript,
together with the Euler equation that characterises it.

## Main results

* `OrientedLines.Discrete.Box.existsUnique_energy_min`: the problem `(energy)` has exactly
  one minimiser.
* `OrientedLines.Discrete.Box.energyBil_eq_zero_of_isMin`: at the minimiser the energy form
  annihilates `L²_pot,0(U) × L²_sol,0(U)` — the Euler equation behind `(psi)` and `(euler)`.
* `OrientedLines.Discrete.Box.energy_eq_add_of_isMin`: the energy of an admissible pair
  exceeds the minimum by the energy of the difference, the identity the gluing proposition
  turns into `(strict)`.
-/

@[expose] public section

open Finset

namespace OrientedLines.Discrete

/-- a pair `(F, γ)` of edge fields -/
abbrev EdgePair (d : ℕ) := (Site d → Fin d → ℝ) × (Site d → Fin d → ℝ)

/-- the datum `P = (p, q)` of the variational problem -/
abbrev Datum (d : ℕ) := (Fin d → ℝ) × (Fin d → ℝ)

/-- the swap `S(p, q) = (q, p)` of the manuscript, on pairs of edge fields and on data -/
def swapPair {α β : Type*} (z : α × β) : β × α := (z.2, z.1)

@[simp] theorem swapPair_fst {α β : Type*} (z : α × β) : (swapPair z).1 = z.2 := rfl

@[simp] theorem swapPair_snd {α β : Type*} (z : α × β) : (swapPair z).2 = z.1 := rfl

/-- the constant edge field of a vector of `ℝ^d` -/
def constField {d : ℕ} (p : Fin d → ℝ) : Site d → Fin d → ℝ := fun _ i => p i

namespace Box

variable {d : ℕ} (U : Box d)

/-! ### Multiplication by a diagonal edge field -/

/-- multiplication by the edge field `σ` -/
def mulHom (σ : Site d → Fin d → ℝ) :
    (Site d → Fin d → ℝ) →ₗ[ℝ] (Site d → Fin d → ℝ) where
  toFun F := fun x i => σ x i * F x i
  map_add' F G := by funext x i; simp only [Pi.add_apply]; ring
  map_smul' c F := by funext x i; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring

@[simp] theorem mulHom_apply (σ F : Site d → Fin d → ℝ) (x : Site d) (i : Fin d) :
    mulHom σ F x i = σ x i * F x i := rfl

theorem edgeInner_mulHom_comm (σ F G : Site d → Fin d → ℝ) :
    U.edgeInner F (mulHom σ G) = U.edgeInner G (mulHom σ F) := by
  unfold edgeInner
  congr 1
  exact Finset.sum_congr rfl fun e _ => by simp only [mulHom_apply]; ring

theorem edgeInner_mulHom_self_nonneg {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 ≤ σ x i)
    (F : Site d → Fin d → ℝ) : 0 ≤ U.edgeInner F (mulHom σ F) := by
  refine div_nonneg (Finset.sum_nonneg fun e _ => ?_) (Nat.cast_nonneg _)
  have h : U.edgeWeight e.1 e.2 * F e.1 e.2 * (mulHom σ F) e.1 e.2
      = U.edgeWeight e.1 e.2 * σ e.1 e.2 * F e.1 e.2 ^ 2 := by
    simp only [mulHom_apply]; ring
  rw [h]
  exact mul_nonneg (mul_nonneg (U.edgeWeight_pos e.1 e.2).le (hσ e.1 e.2)) (sq_nonneg _)

theorem eq_zero_of_edgeInner_mulHom_self (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) {F : Site d → Fin d → ℝ}
    (h : U.edgeInner F (mulHom σ F) = 0) {e : Site d × Fin d} (he : e ∈ U.edges) :
    F e.1 e.2 = 0 := by
  have hvol : ((U.volume : ℝ)) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt hU)
  have hsum : ∑ e ∈ U.edges, U.edgeWeight e.1 e.2 * F e.1 e.2 * (mulHom σ F) e.1 e.2 = 0 := by
    rw [edgeInner, div_eq_zero_iff] at h
    exact h.resolve_right hvol
  have hterm : ∀ e' ∈ U.edges,
      0 ≤ U.edgeWeight e'.1 e'.2 * F e'.1 e'.2 * (mulHom σ F) e'.1 e'.2 := by
    intro e' _
    have h' : U.edgeWeight e'.1 e'.2 * F e'.1 e'.2 * (mulHom σ F) e'.1 e'.2
        = U.edgeWeight e'.1 e'.2 * σ e'.1 e'.2 * F e'.1 e'.2 ^ 2 := by
      simp only [mulHom_apply]; ring
    rw [h']
    exact mul_nonneg (mul_nonneg (U.edgeWeight_pos e'.1 e'.2).le (hσ e'.1 e'.2).le)
      (sq_nonneg _)
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg hterm).1 hsum e he
  have hpos : 0 < U.edgeWeight e.1 e.2 * σ e.1 e.2 :=
    mul_pos (U.edgeWeight_pos e.1 e.2) (hσ e.1 e.2)
  have hsq : U.edgeWeight e.1 e.2 * σ e.1 e.2 * F e.1 e.2 ^ 2 = 0 := by
    rw [← hzero]; simp only [mulHom_apply]; ring
  have := (mul_eq_zero.1 hsq).resolve_left (ne_of_gt hpos)
  exact pow_eq_zero_iff (n := 2) (by norm_num) |>.1 this

/-! ### The energy -/

/-- the field `γ - κ_U F` of the energy -/
noncomputable def residualHom (κ : Site d → Fin d → Fin d → ℝ) :
    EdgePair d →ₗ[ℝ] (Site d → Fin d → ℝ) :=
  LinearMap.snd ℝ _ _ - (U.streamHom κ).comp (LinearMap.fst ℝ _ _)

@[simp] theorem residualHom_apply (κ : Site d → Fin d → Fin d → ℝ) (z : EdgePair d) :
    U.residualHom κ z = z.2 - U.streamOp κ z.1 := rfl

/-- **the bilinear form of the energy** `(energy)` -/
noncomputable def energyBil (σ : Site d → Fin d → ℝ) (κ : Site d → Fin d → Fin d → ℝ) :
    EdgePair d →ₗ[ℝ] EdgePair d →ₗ[ℝ] ℝ :=
  U.edgeInnerBil.compl₁₂ (LinearMap.fst ℝ _ _) ((mulHom σ).comp (LinearMap.fst ℝ _ _))
    + U.edgeInnerBil.compl₁₂ (U.residualHom κ)
        ((mulHom fun x i => (σ x i)⁻¹).comp (U.residualHom κ))

theorem energyBil_apply (σ : Site d → Fin d → ℝ) (κ : Site d → Fin d → Fin d → ℝ)
    (z z' : EdgePair d) :
    U.energyBil σ κ z z' = U.edgeInner z.1 (mulHom σ z'.1)
      + U.edgeInner (z.2 - U.streamOp κ z.1)
          (mulHom (fun x i => (σ x i)⁻¹) (z'.2 - U.streamOp κ z'.1)) := rfl

/-- **the energy of the display `(energy)`** -/
noncomputable def energy (σ : Site d → Fin d → ℝ) (κ : Site d → Fin d → Fin d → ℝ)
    (z : EdgePair d) : ℝ := U.energyBil σ κ z z

theorem energy_eq (σ : Site d → Fin d → ℝ) (κ : Site d → Fin d → Fin d → ℝ)
    (z : EdgePair d) :
    U.energy σ κ z = U.edgeInner z.1 (mulHom σ z.1)
      + U.edgeInner (z.2 - U.streamOp κ z.1)
          (mulHom (fun x i => (σ x i)⁻¹) (z.2 - U.streamOp κ z.1)) := rfl

theorem energyBil_comm (σ : Site d → Fin d → ℝ) (κ : Site d → Fin d → Fin d → ℝ)
    (z z' : EdgePair d) : U.energyBil σ κ z z' = U.energyBil σ κ z' z := by
  rw [energyBil_apply, energyBil_apply, U.edgeInner_mulHom_comm σ z.1 z'.1,
    U.edgeInner_mulHom_comm _ (z.2 - U.streamOp κ z.1)]

theorem energy_nonneg {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 ≤ σ x i)
    (κ : Site d → Fin d → Fin d → ℝ) (z : EdgePair d) : 0 ≤ U.energy σ κ z :=
  add_nonneg (U.edgeInner_mulHom_self_nonneg hσ _)
    (U.edgeInner_mulHom_self_nonneg (fun x i => inv_nonneg.2 (hσ x i)) _)

/-! ### The map `T` of the manuscript -/

/-- the pairing of two pairs of edge fields: `⟨y₁, σ y'₁⟩_U + ⟨y₂, σ⁻¹ y'₂⟩_U`. The energy
is the squared norm of `Ypair` for this pairing, as in the manuscript's
`T(F, γ) = (σ^{1/2} F, σ^{-1/2}(γ - κ F))`. -/
noncomputable def pairForm (σ : Site d → Fin d → ℝ) (y y' : EdgePair d) : ℝ :=
  U.edgeInner y.1 (mulHom σ y'.1)
    + U.edgeInner y.2 (mulHom (fun x i => (σ x i)⁻¹) y'.2)

/-- the pair `(F, γ - κ_U F)`, the argument of the manuscript's `T` -/
noncomputable def Ypair (κ : Site d → Fin d → Fin d → ℝ) (z : EdgePair d) : EdgePair d :=
  (z.1, z.2 - U.streamOp κ z.1)

theorem energyBil_eq_pairForm (σ : Site d → Fin d → ℝ) (κ : Site d → Fin d → Fin d → ℝ)
    (z z' : EdgePair d) :
    U.energyBil σ κ z z' = U.pairForm σ (U.Ypair κ z) (U.Ypair κ z') := rfl

theorem energy_eq_pairForm (σ : Site d → Fin d → ℝ) (κ : Site d → Fin d → Fin d → ℝ)
    (z : EdgePair d) : U.energy σ κ z = U.pairForm σ (U.Ypair κ z) (U.Ypair κ z) := rfl

theorem pairForm_comm (σ : Site d → Fin d → ℝ) (y y' : EdgePair d) :
    U.pairForm σ y y' = U.pairForm σ y' y := by
  rw [pairForm, pairForm, U.edgeInner_mulHom_comm σ y.1 y'.1,
    U.edgeInner_mulHom_comm _ y.2 y'.2]

theorem pairForm_sub_left (σ : Site d → Fin d → ℝ) (y y' y'' : EdgePair d) :
    U.pairForm σ (y - y') y'' = U.pairForm σ y y'' - U.pairForm σ y' y'' := by
  have h1 : ((y - y').1 : Site d → Fin d → ℝ) = y.1 - y'.1 := rfl
  have h2 : ((y - y').2 : Site d → Fin d → ℝ) = y.2 - y'.2 := rfl
  rw [pairForm, pairForm, pairForm, h1, h2, sub_eq_add_neg y.1, sub_eq_add_neg y.2,
    U.edgeInner_add_left, U.edgeInner_add_left]
  have hn : ∀ F Q : Site d → Fin d → ℝ, U.edgeInner (-F) Q = -U.edgeInner F Q := by
    intro F Q
    rw [← neg_one_smul ℝ F, U.edgeInner_smul_left]
    ring
  rw [hn, hn]
  ring

theorem pairForm_sub_right (σ : Site d → Fin d → ℝ) (y y' y'' : EdgePair d) :
    U.pairForm σ y (y' - y'') = U.pairForm σ y y' - U.pairForm σ y y'' := by
  rw [U.pairForm_comm σ y, U.pairForm_sub_left, U.pairForm_comm σ y' y,
    U.pairForm_comm σ y'' y]

/-- the pairing sees the fields only on the edges of the cell -/
theorem pairForm_congr (σ : Site d → Fin d → ℝ) {y y' z : EdgePair d}
    (h1 : ∀ e ∈ U.edges, y.1 e.1 e.2 = y'.1 e.1 e.2)
    (h2 : ∀ e ∈ U.edges, y.2 e.1 e.2 = y'.2 e.1 e.2) :
    U.pairForm σ y z = U.pairForm σ y' z := by
  have hinner : ∀ (F F' Q : Site d → Fin d → ℝ), (∀ e ∈ U.edges, F e.1 e.2 = F' e.1 e.2) →
      U.edgeInner F Q = U.edgeInner F' Q := by
    intro F F' Q h
    unfold edgeInner
    exact congrArg (· / (U.volume : ℝ))
      (Finset.sum_congr rfl fun e he => by rw [h e he])
  rw [pairForm, pairForm, hinner y.1 y'.1 _ h1, hinner y.2 y'.2 _ h2]

theorem Ypair_sub (κ : Site d → Fin d → Fin d → ℝ) (z z' : EdgePair d) :
    U.Ypair κ (z - z') = U.Ypair κ z - U.Ypair κ z' := by
  have hs : U.streamOp κ (z - z').1 = U.streamOp κ z.1 - U.streamOp κ z'.1 := by
    have h : ((z - z').1 : Site d → Fin d → ℝ) = z.1 - z'.1 := rfl
    rw [h, sub_eq_add_neg, U.streamOp_add, ← neg_one_smul ℝ z'.1, U.streamOp_smul]
    simp [sub_eq_add_neg]
  refine Prod.ext rfl ?_
  show (z - z').2 - U.streamOp κ (z - z').1 = z.2 - U.streamOp κ z.1 - (z'.2 - U.streamOp κ z'.1)
  rw [hs]
  have h : ((z - z').2 : Site d → Fin d → ℝ) = z.2 - z'.2 := rfl
  rw [h]
  abel

/-! ### The minimising pair -/

/-- the admissible pairs of `(energy)`: `F = p + ∇u` and `γ = q + j` -/
def IsAdmissible (p q : Fin d → ℝ) (z : EdgePair d) : Prop :=
  z.1 - constField p ∈ U.potZero ∧ z.2 - constField q ∈ U.solZero

/-- the finite-dimensional space of variations `L²_pot,0(U) × L²_sol,0(U)` -/
noncomputable def variations : Type :=
  (U.potZero) × (U.solZero)

noncomputable instance : AddCommGroup U.variations :=
  inferInstanceAs (AddCommGroup ((U.potZero) × (U.solZero)))

noncomputable instance : Module ℝ U.variations :=
  inferInstanceAs (Module ℝ ((U.potZero) × (U.solZero)))

noncomputable instance : FiniteDimensional ℝ U.variations :=
  inferInstanceAs (FiniteDimensional ℝ ((U.potZero) × (U.solZero)))

/-- a variation, as a pair of edge fields -/
noncomputable def varIncl : U.variations →ₗ[ℝ] EdgePair d :=
  LinearMap.prodMap U.potZero.subtype U.solZero.subtype

@[simp] theorem varIncl_apply (w : U.variations) :
    U.varIncl w = ((w.1 : Site d → Fin d → ℝ), (w.2 : Site d → Fin d → ℝ)) := rfl

theorem isAdmissible_iff {p q : Fin d → ℝ} {z : EdgePair d} :
    U.IsAdmissible p q z ↔ ∃ w : U.variations, z = (constField p, constField q) + U.varIncl w := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨(⟨z.1 - constField p, h1⟩, ⟨z.2 - constField q, h2⟩), ?_⟩
    have e1 : z.1 = constField p + (z.1 - constField p) := by abel
    have e2 : z.2 = constField q + (z.2 - constField q) := by abel
    exact Prod.ext e1 e2
  · rintro ⟨w, rfl⟩
    exact ⟨by simp, by simp⟩

/-- the energy form is positive definite on the variations -/
theorem energyBil_pos (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    (κ : Site d → Fin d → Fin d → ℝ) (w : U.variations) (hw : w ≠ 0) :
    0 < U.energyBil σ κ (U.varIncl w) (U.varIncl w) := by
  rcases lt_or_eq_of_le (U.energy_nonneg (fun x i => (hσ x i).le) κ (U.varIncl w)) with h | h
  · exact h
  · exfalso
    have hterms : U.edgeInner (U.varIncl w).1 (mulHom σ (U.varIncl w).1) = 0
        ∧ U.edgeInner ((U.varIncl w).2 - U.streamOp κ (U.varIncl w).1)
            (mulHom (fun x i => (σ x i)⁻¹) ((U.varIncl w).2 - U.streamOp κ (U.varIncl w).1))
          = 0 := by
      have h1 := U.edgeInner_mulHom_self_nonneg (fun x i => (hσ x i).le) (U.varIncl w).1
      have h2 := U.edgeInner_mulHom_self_nonneg
        (fun x i => inv_nonneg.2 (hσ x i).le)
        ((U.varIncl w).2 - U.streamOp κ (U.varIncl w).1)
      rw [U.energy_eq] at h
      constructor <;> linarith
    -- the first field vanishes on the cell, hence everywhere
    have hF : (w.1 : Site d → Fin d → ℝ) = 0 := by
      funext x i
      by_cases hx : (x, i) ∈ U.edges
      · exact U.eq_zero_of_edgeInner_mulHom_self hU hσ hterms.1 hx
      · exact (U.potZero_le_edgeSupported w.1.2) x i hx
    have hstream : U.streamOp κ (w.1 : Site d → Fin d → ℝ) = 0 := by
      have h0 : U.streamHom κ (w.1 : Site d → Fin d → ℝ) = 0 := by rw [hF, map_zero]
      simpa using h0
    have hG : (w.2 : Site d → Fin d → ℝ) = 0 := by
      funext x i
      by_cases hx : (x, i) ∈ U.edges
      · have hz := U.eq_zero_of_edgeInner_mulHom_self hU (fun x i => inv_pos.2 (hσ x i))
          hterms.2 hx
        simpa [hstream] using hz
      · exact (U.solZero_le_edgeSupported w.2.2) x i hx
    exact hw (Prod.ext (Subtype.ext hF) (Subtype.ext hG))

/-- **the variational problem `(energy)` has exactly one minimiser.** -/
theorem existsUnique_energy_min (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ) (p q : Fin d → ℝ) :
    ∃! z : EdgePair d, U.IsAdmissible p q z ∧
      ∀ z' : EdgePair d, U.IsAdmissible p q z' → U.energy σ κ z ≤ U.energy σ κ z' := by
  classical
  set z₀ : EdgePair d := (constField p, constField q) with hz₀
  set B : U.variations →ₗ[ℝ] U.variations →ₗ[ℝ] ℝ :=
    (U.energyBil σ κ).compl₁₂ U.varIncl U.varIncl with hB
  set L : U.variations →ₗ[ℝ] ℝ := (U.energyBil σ κ z₀).comp U.varIncl with hL
  have hsymm : ∀ v w : U.variations, B v w = B w v := fun v w =>
    U.energyBil_comm σ κ (U.varIncl v) (U.varIncl w)
  have hpos : ∀ w : U.variations, w ≠ 0 → 0 < B w w := fun w hw =>
    U.energyBil_pos hU hσ κ w hw
  have hquad : ∀ w : U.variations,
      U.energy σ κ (z₀ + U.varIncl w) = Analysis.quadratic B L w + U.energy σ κ z₀ := by
    intro w
    have hexp : U.energyBil σ κ (z₀ + U.varIncl w) (z₀ + U.varIncl w)
        = U.energyBil σ κ z₀ z₀ + U.energyBil σ κ z₀ (U.varIncl w)
          + U.energyBil σ κ (U.varIncl w) z₀
          + U.energyBil σ κ (U.varIncl w) (U.varIncl w) := by
      simp only [map_add, LinearMap.add_apply]
      ring
    have hmix : U.energyBil σ κ (U.varIncl w) z₀ = U.energyBil σ κ z₀ (U.varIncl w) :=
      U.energyBil_comm σ κ _ _
    unfold energy Analysis.quadratic
    rw [hexp, hmix]
    simp only [hB, hL, LinearMap.compl₁₂_apply, LinearMap.comp_apply]
    ring
  obtain ⟨w₀, hw₀⟩ := Analysis.exists_forall_apply_eq hpos L
  refine ⟨z₀ + U.varIncl w₀, ⟨U.isAdmissible_iff.2 ⟨w₀, rfl⟩, ?_⟩, ?_⟩
  · intro z' hz'
    obtain ⟨w, rfl⟩ := U.isAdmissible_iff.1 hz'
    rw [hquad, hquad]
    have := Analysis.quadratic_le hsymm hpos hw₀ w
    linarith
  · rintro z ⟨hadm, hmin⟩
    obtain ⟨w, rfl⟩ := U.isAdmissible_iff.1 hadm
    have hle := hmin (z₀ + U.varIncl w₀) (U.isAdmissible_iff.2 ⟨w₀, rfl⟩)
    rw [hquad, hquad] at hle
    have hww : w = w₀ := Analysis.eq_of_quadratic_le hsymm hpos hw₀ (by linarith)
    rw [hww]

/-- **the Euler equation**: at the minimiser the energy form annihilates every variation.
This is the display `(psi)` for the solenoidal variations and `(euler)` for the potential
ones. -/
theorem energyBil_eq_zero_of_isMin {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ) {p q : Fin d → ℝ}
    {z : EdgePair d} (hadm : U.IsAdmissible p q z)
    (hmin : ∀ z' : EdgePair d, U.IsAdmissible p q z' → U.energy σ κ z ≤ U.energy σ κ z')
    (v : U.variations) : U.energyBil σ κ z (U.varIncl v) = 0 := by
  obtain ⟨w, hw⟩ := U.isAdmissible_iff.1 hadm
  by_contra hne
  set c : ℝ := U.energyBil σ κ z (U.varIncl v) with hc
  set a : ℝ := U.energyBil σ κ (U.varIncl v) (U.varIncl v) with ha
  have hanneg : 0 ≤ a := by
    have := U.energy_nonneg (fun x i => (hσ x i).le) κ (U.varIncl v)
    rwa [energy] at this
  -- move by `-t v` for a small `t > 0`
  have hkey : ∀ t : ℝ, U.energy σ κ (z + U.varIncl (t • v)) = U.energy σ κ z + 2 * t * c
      + t ^ 2 * a := by
    intro t
    have hmap : U.varIncl (t • v) = t • U.varIncl v := by
      rw [map_smul]
    unfold energy
    rw [hmap]
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hmix : U.energyBil σ κ (U.varIncl v) z = U.energyBil σ κ z (U.varIncl v) :=
      U.energyBil_comm σ κ _ _
    rw [hmix, ← hc, ← ha]
    ring
  have hadm' : ∀ t : ℝ, U.IsAdmissible p q (z + U.varIncl (t • v)) := by
    intro t
    refine U.isAdmissible_iff.2 ⟨w + t • v, ?_⟩
    rw [hw, map_add]
    abel
  rcases lt_or_gt_of_ne hne with hcneg | hcpos
  · -- `c < 0`: move by `+t v`
    have ht : (0 : ℝ) < min 1 (-c / (a + 1)) := by
      have h1 : 0 < -c := by linarith
      have h2 : 0 < a + 1 := by linarith
      exact lt_min one_pos (div_pos h1 h2)
    set t := min 1 (-c / (a + 1)) with htdef
    have hle := hmin _ (hadm' t)
    rw [hkey t] at hle
    have ht1 : t ≤ 1 := min_le_left _ _
    have ht2 : t ≤ -c / (a + 1) := min_le_right _ _
    have ha1 : 0 < a + 1 := by linarith
    have hta : t * (a + 1) ≤ -c := by
      rw [← le_div_iff₀ ha1]
      exact ht2
    nlinarith [sq_nonneg t, ht.le]
  · -- `c > 0`: move by `-t v`
    have ht : (0 : ℝ) < min 1 (c / (a + 1)) := by
      have h2 : 0 < a + 1 := by linarith
      exact lt_min one_pos (div_pos hcpos h2)
    set t := min 1 (c / (a + 1)) with htdef
    have hle := hmin _ (hadm' (-t))
    rw [hkey (-t)] at hle
    have ht1 : t ≤ 1 := min_le_left _ _
    have ht2 : t ≤ c / (a + 1) := min_le_right _ _
    have ha1 : 0 < a + 1 := by linarith
    have hta : t * (a + 1) ≤ c := by
      rw [← le_div_iff₀ ha1]
      exact ht2
    nlinarith [sq_nonneg t, ht.le]

/-- **the energy exceeds its minimum by the energy of the difference.** This is the identity
the gluing proposition turns into `(strict)`. -/
theorem energy_eq_add_of_isMin {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ) {p q : Fin d → ℝ}
    {z : EdgePair d} (hadm : U.IsAdmissible p q z)
    (hmin : ∀ z' : EdgePair d, U.IsAdmissible p q z' → U.energy σ κ z ≤ U.energy σ κ z')
    {z' : EdgePair d} (hadm' : U.IsAdmissible p q z') :
    U.energy σ κ z' = U.energy σ κ z + U.energyBil σ κ (z' - z) (z' - z) := by
  obtain ⟨w, hw⟩ := U.isAdmissible_iff.1 hadm
  obtain ⟨w', hw'⟩ := U.isAdmissible_iff.1 hadm'
  have hdiff : z' - z = U.varIncl (w' - w) := by
    rw [hw, hw', map_sub]
    abel
  have heuler := U.energyBil_eq_zero_of_isMin hσ κ hadm hmin (w' - w)
  have hz' : z' = z + U.varIncl (w' - w) := by rw [← hdiff]; abel
  unfold energy
  rw [hz']
  simp only [add_sub_cancel_left, map_add, LinearMap.add_apply]
  have hmix : U.energyBil σ κ (U.varIncl (w' - w)) z = U.energyBil σ κ z (U.varIncl (w' - w)) :=
    U.energyBil_comm σ κ _ _
  rw [hmix, heuler]
  ring

/-! ### The minimiser as a linear function of the datum -/

/-- the constant pair of a datum -/
def datumHom : Datum d →ₗ[ℝ] EdgePair d where
  toFun P := (constField P.1, constField P.2)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem datumHom_apply (P : Datum d) :
    datumHom P = (constField P.1, constField P.2) := rfl

/-- the energy form restricted to the variations -/
noncomputable def varBil (σ : Site d → Fin d → ℝ) (κ : Site d → Fin d → Fin d → ℝ) :
    U.variations →ₗ[ℝ] U.variations →ₗ[ℝ] ℝ :=
  (U.energyBil σ κ).compl₁₂ U.varIncl U.varIncl

theorem varBil_pos (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    (κ : Site d → Fin d → Fin d → ℝ) (w : U.variations) (hw : w ≠ 0) :
    0 < U.varBil σ κ w w := U.energyBil_pos hU hσ κ w hw

/-- the linear part of the energy at a datum -/
noncomputable def linPart (σ : Site d → Fin d → ℝ) (κ : Site d → Fin d → Fin d → ℝ) :
    Datum d →ₗ[ℝ] Module.Dual ℝ U.variations :=
  ((U.energyBil σ κ).compl₂ U.varIncl).comp datumHom

/-- the variation of the minimiser, as a linear function of the datum -/
noncomputable def varMin (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ) :
    Datum d →ₗ[ℝ] U.variations :=
  (Analysis.euler (U.varBil_pos hU hσ κ)).comp (U.linPart σ κ)

/-- **the minimising pair of `(energy)`, as a linear function of the datum** -/
noncomputable def minimiser (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ) :
    Datum d →ₗ[ℝ] EdgePair d :=
  datumHom + U.varIncl.comp (U.varMin hU hσ κ)

theorem isAdmissible_minimiser (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ) (P : Datum d) :
    U.IsAdmissible P.1 P.2 (U.minimiser hU hσ κ P) :=
  U.isAdmissible_iff.2 ⟨U.varMin hU hσ κ P, rfl⟩

/-- **the Euler equation at the minimiser** -/
theorem energyBil_minimiser (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ) (P : Datum d)
    (v : U.variations) : U.energyBil σ κ (U.minimiser hU hσ κ P) (U.varIncl v) = 0 := by
  have h := Analysis.euler_spec (U.varBil_pos hU hσ κ) (U.linPart σ κ P) v
  have hsplit : U.energyBil σ κ (U.minimiser hU hσ κ P) (U.varIncl v)
      = U.varBil σ κ (U.varMin hU hσ κ P) v + U.linPart σ κ P v := by
    simp only [minimiser, LinearMap.add_apply, map_add, varBil, linPart,
      LinearMap.compl₁₂_apply, LinearMap.compl₂_apply, LinearMap.comp_apply]
    ring
  rw [hsplit, add_comm]
  rw [add_comm] at h
  exact h

/-- the energy of an admissible pair exceeds that of the minimiser by the energy of the
difference -/
theorem energy_eq_add_of_euler {σ : Site d → Fin d → ℝ} {κ : Site d → Fin d → Fin d → ℝ}
    {p q : Fin d → ℝ} {z : EdgePair d} (hadm : U.IsAdmissible p q z)
    (heuler : ∀ v : U.variations, U.energyBil σ κ z (U.varIncl v) = 0)
    {z' : EdgePair d} (hadm' : U.IsAdmissible p q z') :
    U.energy σ κ z' = U.energy σ κ z + U.energyBil σ κ (z' - z) (z' - z) := by
  obtain ⟨w, hw⟩ := U.isAdmissible_iff.1 hadm
  obtain ⟨w', hw'⟩ := U.isAdmissible_iff.1 hadm'
  have hdiff : z' - z = U.varIncl (w' - w) := by
    rw [hw, hw', map_sub]
    abel
  have hz' : z' = z + U.varIncl (w' - w) := by rw [← hdiff]; abel
  unfold energy
  rw [hz']
  simp only [add_sub_cancel_left, map_add, LinearMap.add_apply]
  have hmix : U.energyBil σ κ (U.varIncl (w' - w)) z = U.energyBil σ κ z (U.varIncl (w' - w)) :=
    U.energyBil_comm σ κ _ _
  rw [hmix, heuler (w' - w)]
  ring

/-- **the minimiser minimises** -/
theorem energy_minimiser_le (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ) (P : Datum d)
    {z' : EdgePair d} (hz' : U.IsAdmissible P.1 P.2 z') :
    U.energy σ κ (U.minimiser hU hσ κ P) ≤ U.energy σ κ z' := by
  rw [U.energy_eq_add_of_euler (U.isAdmissible_minimiser hU hσ κ P)
    (U.energyBil_minimiser hU hσ κ P) hz']
  have hnn : 0 ≤ U.energyBil σ κ (z' - U.minimiser hU hσ κ P) (z' - U.minimiser hU hσ κ P) := by
    have := U.energy_nonneg (fun x i => (hσ x i).le) κ (z' - U.minimiser hU hσ κ P)
    rwa [energy] at this
  linarith

end Box

end OrientedLines.Discrete
