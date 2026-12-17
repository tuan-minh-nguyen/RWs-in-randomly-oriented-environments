module

public import OrientedLines.Discrete.Energy
public import OrientedLines.Discrete.Subspaces
public import OrientedLines.Discrete.Corrector

/-!
# The pairing of two admissible pairs

Section 4.2 of the manuscript compares the energies of the minimisers for pure gradient and
pure flux data by expanding `‖T Z - S T Z'‖² ≥ 0`, where `T(F, γ) = (σ^{1/2} F,
σ^{-1/2}(γ - κ F))` and `S` exchanges the two components. This module proves the two
ingredients of that comparison, both of which are deterministic statements about a cell.

The pairing `⟨T Z, S T Z'⟩` loses its stream terms by the skew-symmetry of `κ_U`, so it is
`⟨F, γ'⟩_U + ⟨γ, F'⟩_U`, and for admissible pairs with complementary data it is `p · q`. The
inequality `2⟨T Z, S T Z'⟩ ≤ 𝓔(Z) + 𝓔(Z')` is the weighted arithmetic–geometric inequality
on edge fields.

## Main results

* `OrientedLines.Discrete.Box.crossForm_eq`: the pairing after the stream terms cancel.
* `OrientedLines.Discrete.Box.crossForm_of_isAdmissible`: it is `p · q` for complementary
  data.
* `OrientedLines.Discrete.Box.two_crossForm_le_energy_add`: the comparison of the energies.
* `OrientedLines.Discrete.Box.two_dot_le_coarseForm_add`: the manuscript's
  `𝓔(Z_i) + 𝓔(W_i) ≥ 2` for the two coarse-grained quadratic forms.
* `OrientedLines.Discrete.Box.pairDefect_eq`: the exact identity `(pairen)`, which measures
  the gap in that comparison.
-/

@[expose] public section

open Finset

namespace OrientedLines.Discrete

variable {d : ℕ}

namespace Box

variable (U : Box d)

/-- **the weighted arithmetic–geometric inequality** on edge fields: `2⟨F, G⟩ ≤ ⟨F, σF⟩ +
⟨G, σ⁻¹G⟩`. -/
theorem two_edgeInner_le {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    (F G : Site d → Fin d → ℝ) :
    2 * U.edgeInner F G ≤ U.edgeInner F (mulHom σ F)
      + U.edgeInner G (mulHom (fun x i => (σ x i)⁻¹) G) := by
  have hsum : (2 : ℝ) * ∑ e ∈ U.edges, U.edgeWeight e.1 e.2 * F e.1 e.2 * G e.1 e.2
      ≤ ∑ e ∈ U.edges, (U.edgeWeight e.1 e.2 * F e.1 e.2 * (mulHom σ F) e.1 e.2
          + U.edgeWeight e.1 e.2 * G e.1 e.2
            * (mulHom (fun x i => (σ x i)⁻¹) G) e.1 e.2) := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    have hw := U.edgeWeight_pos e.1 e.2
    have hs := hσ e.1 e.2
    have hkey : 2 * (F e.1 e.2 * G e.1 e.2)
        ≤ σ e.1 e.2 * F e.1 e.2 ^ 2 + (σ e.1 e.2)⁻¹ * G e.1 e.2 ^ 2 := by
      have hdiv : 0 ≤ (σ e.1 e.2 * F e.1 e.2 - G e.1 e.2) ^ 2 / σ e.1 e.2 :=
        div_nonneg (sq_nonneg _) hs.le
      have hexp : (σ e.1 e.2 * F e.1 e.2 - G e.1 e.2) ^ 2 / σ e.1 e.2
          = σ e.1 e.2 * F e.1 e.2 ^ 2 + (σ e.1 e.2)⁻¹ * G e.1 e.2 ^ 2
            - 2 * (F e.1 e.2 * G e.1 e.2) := by
        field_simp
        ring
      linarith [hexp ▸ hdiv]
    calc 2 * (U.edgeWeight e.1 e.2 * F e.1 e.2 * G e.1 e.2)
        = U.edgeWeight e.1 e.2 * (2 * (F e.1 e.2 * G e.1 e.2)) := by ring
      _ ≤ U.edgeWeight e.1 e.2
          * (σ e.1 e.2 * F e.1 e.2 ^ 2 + (σ e.1 e.2)⁻¹ * G e.1 e.2 ^ 2) :=
          mul_le_mul_of_nonneg_left hkey hw.le
      _ = U.edgeWeight e.1 e.2 * F e.1 e.2 * (mulHom σ F) e.1 e.2
          + U.edgeWeight e.1 e.2 * G e.1 e.2
            * (mulHom (fun x i => (σ x i)⁻¹) G) e.1 e.2 := by
          simp only [mulHom_apply]
          ring
  rcases Nat.eq_zero_or_pos U.volume with hv | hv
  · unfold edgeInner
    rw [hv]
    simp
  · have hvol : (0 : ℝ) < (U.volume : ℝ) := by exact_mod_cast hv
    unfold edgeInner
    rw [← add_div, ← Finset.sum_add_distrib, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hsum hvol.le

/-- the pairing `⟨T Z, S T Z'⟩` of the manuscript -/
noncomputable def crossForm (κ : Site d → Fin d → Fin d → ℝ) (z z' : EdgePair d) : ℝ :=
  U.edgeInner z.1 (U.residualHom κ z') + U.edgeInner (U.residualHom κ z) z'.1

/-- **the stream terms of the pairing cancel**, by the skew-symmetry of `κ_U`. -/
theorem crossForm_eq (κ : Site d → Fin d → Fin d → ℝ) (z z' : EdgePair d) :
    U.crossForm κ z z' = U.edgeInner z.1 z'.2 + U.edgeInner z.2 z'.1 := by
  rw [crossForm, residualHom_apply, residualHom_apply, U.edgeInner_sub_right,
    U.edgeInner_sub_left]
  have hskew : U.edgeInner z.1 (U.streamOp κ z'.1) + U.edgeInner (U.streamOp κ z.1) z'.1 = 0 := by
    rw [U.edgeInner_streamOp, U.edgeInner_comm, U.edgeInner_streamOp, U.streamForm_skew κ z'.1]
    ring
  linarith [hskew]

/-- **the pairing of two admissible pairs with complementary data is `p · q`.** -/
theorem crossForm_of_isAdmissible (h : ∀ j, 0 < U.size j)
    (κ : Site d → Fin d → Fin d → ℝ) {p q : Fin d → ℝ} {z z' : EdgePair d}
    (hz : U.IsAdmissible p 0 z) (hz' : U.IsAdmissible 0 q z') :
    U.crossForm κ z z' = ∑ i, p i * q i := by
  obtain ⟨hz1, hz2⟩ := hz
  obtain ⟨hz1', hz2'⟩ := hz'
  have hz2zero : z.2 ∈ U.solZero := by
    have : z.2 - constField (0 : Fin d → ℝ) = z.2 := by
      funext x i
      simp [constField]
    exact this ▸ hz2
  have hz1'zero : z'.1 ∈ U.potZero := by
    have : z'.1 - constField (0 : Fin d → ℝ) = z'.1 := by
      funext x i
      simp [constField]
    exact this ▸ hz1'
  rw [U.crossForm_eq]
  have hsecond : U.edgeInner z.2 z'.1 = 0 := by
    rw [U.edgeInner_comm]
    exact U.edgeInner_eq_zero_of_mem_potZero_of_mem_solZero hz1'zero hz2zero
  have hsplit1 : z.1 = constField p + (z.1 - constField p) := by abel
  have hsplit2 : z'.2 = constField q + (z'.2 - constField q) := by abel
  rw [hsecond, add_zero, hsplit1, hsplit2, U.edgeInner_add_left, U.edgeInner_add_right,
    U.edgeInner_add_right]
  have h1 : U.edgeInner (constField p) (constField q) = ∑ i, p i * q i := by
    rw [U.edgeInner_comm, U.edgeInner_constField]
    exact Finset.sum_congr rfl fun i _ => by
      rw [U.edgeMean_of_const (F := constField q) (c := q i) h i (fun _ => rfl),
        mul_comm]
  have h2 : U.edgeInner (constField p) (z'.2 - constField q) = 0 := by
    rw [U.edgeInner_comm, U.edgeInner_constField]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [U.edgeMean_eq_zero_of_mem_solZero hz2' i, mul_zero]
  have h3 : U.edgeInner (z.1 - constField p) (constField q) = 0 := by
    rw [U.edgeInner_constField]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [U.edgeMean_eq_zero_of_mem_potZero hz1 i, mul_zero]
  have h4 : U.edgeInner (z.1 - constField p) (z'.2 - constField q) = 0 :=
    U.edgeInner_eq_zero_of_mem_potZero_of_mem_solZero hz1 hz2'
  rw [h1, h2, h3, h4]
  ring

/-- **the comparison of the two energies**: expanding `‖T Z - S T Z'‖² ≥ 0`. -/
theorem two_crossForm_le_energy_add {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    (κ : Site d → Fin d → Fin d → ℝ) (z z' : EdgePair d) :
    2 * U.crossForm κ z z' ≤ U.energy σ κ z + U.energy σ κ z' := by
  have h1 := U.two_edgeInner_le hσ z.1 (U.residualHom κ z')
  have h2 := U.two_edgeInner_le hσ z'.1 (U.residualHom κ z)
  rw [energy_eq, energy_eq, crossForm]
  rw [U.edgeInner_comm (U.residualHom κ z) z'.1] at *
  simp only [residualHom_apply] at *
  linarith [h1, h2]

/-- **the comparison for admissible pairs with complementary data.** -/
theorem two_dot_le_energy_add (h : ∀ j, 0 < U.size j) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ) {p q : Fin d → ℝ}
    {z z' : EdgePair d} (hz : U.IsAdmissible p 0 z) (hz' : U.IsAdmissible 0 q z') :
    2 * ∑ i, p i * q i ≤ U.energy σ κ z + U.energy σ κ z' := by
  rw [← U.crossForm_of_isAdmissible h κ hz hz']
  exact U.two_crossForm_le_energy_add hσ κ z z'

/-- **the manuscript's `𝓔(Z_i) + 𝓔(W_i) ≥ 2`**: the coarse-grained quadratic forms of the
pure gradient and pure flux data are at least `2 p · q`. -/
theorem two_dot_le_coarseForm_add (hU : 0 < U.volume) (h : ∀ j, 0 < U.size j)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    (κ : Site d → Fin d → Fin d → ℝ) (p q : Fin d → ℝ) :
    2 * ∑ i, p i * q i ≤ U.coarseForm σ κ p 0 + U.coarseForm σ κ 0 q := by
  have e1 : U.coarseForm σ κ p 0 = U.energy σ κ (U.minimiser hU hσ κ (p, 0)) :=
    U.coarseForm_eq_of_isMin (fun x i => (hσ x i).le)
      (U.isAdmissible_minimiser hU hσ κ (p, 0))
      (fun z' hz' => U.energy_minimiser_le hU hσ κ (p, 0) hz')
  have e2 : U.coarseForm σ κ 0 q = U.energy σ κ (U.minimiser hU hσ κ (0, q)) :=
    U.coarseForm_eq_of_isMin (fun x i => (hσ x i).le)
      (U.isAdmissible_minimiser hU hσ κ (0, q))
      (fun z' hz' => U.energy_minimiser_le hU hσ κ (0, q) hz')
  rw [e1, e2]
  exact U.two_dot_le_energy_add h hσ κ (U.isAdmissible_minimiser hU hσ κ (p, 0))
    (U.isAdmissible_minimiser hU hσ κ (0, q))

/-- the squared norm `‖T Z - S T Z'‖²` of the manuscript, the gap in the comparison -/
noncomputable def pairDefect (σ : Site d → Fin d → ℝ) (κ : Site d → Fin d → Fin d → ℝ)
    (z z' : EdgePair d) : ℝ :=
  U.edgeInner (z.1 - mulHom (fun x i => (σ x i)⁻¹) (U.residualHom κ z'))
      (mulHom σ (z.1 - mulHom (fun x i => (σ x i)⁻¹) (U.residualHom κ z')))
    + U.edgeInner (U.residualHom κ z - mulHom σ z'.1)
        (mulHom (fun x i => (σ x i)⁻¹) (U.residualHom κ z - mulHom σ z'.1))

theorem mulHom_mulHom_inv {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    (F : Site d → Fin d → ℝ) :
    mulHom σ (mulHom (fun x i => (σ x i)⁻¹) F) = F := by
  funext x i
  rw [mulHom_apply, mulHom_apply, ← mul_assoc, mul_inv_cancel₀ (hσ x i).ne', one_mul]

theorem mulHom_inv_mulHom' {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    (F : Site d → Fin d → ℝ) :
    mulHom (fun x i => (σ x i)⁻¹) (mulHom σ F) = F := by
  funext x i
  rw [mulHom_apply, mulHom_apply, ← mul_assoc, inv_mul_cancel₀ (hσ x i).ne', one_mul]

/-- **the exact identity `(pairen)`**: the gap in the comparison of the two energies is the
squared norm of the difference. -/
theorem pairDefect_eq {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    (κ : Site d → Fin d → Fin d → ℝ) (z z' : EdgePair d) :
    U.pairDefect σ κ z z'
      = U.energy σ κ z + U.energy σ κ z' - 2 * U.crossForm κ z z' := by
  set a := z.1 with ha
  set a' := z'.1 with ha'
  set b := U.residualHom κ z with hb
  set b' := U.residualHom κ z' with hb'
  set τ : Site d → Fin d → ℝ := fun x i => (σ x i)⁻¹ with hτ
  have hmul : mulHom σ (mulHom τ b') = b' := mulHom_mulHom_inv hσ b'
  have hmul' : mulHom τ (mulHom σ a') = a' := mulHom_inv_mulHom' hσ a'
  have hcross : U.edgeInner (mulHom τ b') (mulHom σ a) = U.edgeInner a b' := by
    rw [U.edgeInner_mulHom_comm σ (mulHom τ b') a, hmul, U.edgeInner_comm]
  have hcross' : U.edgeInner (mulHom σ a') (mulHom τ b) = U.edgeInner b a' := by
    rw [U.edgeInner_mulHom_comm τ (mulHom σ a') b, hmul', U.edgeInner_comm]
  have h1 : U.edgeInner (a - mulHom τ b') (mulHom σ (a - mulHom τ b'))
      = U.edgeInner a (mulHom σ a) - 2 * U.edgeInner a b'
        + U.edgeInner (mulHom τ b') b' := by
    rw [map_sub, hmul, U.edgeInner_sub_left, U.edgeInner_sub_right, U.edgeInner_sub_right,
      hcross]
    ring
  have h2 : U.edgeInner (b - mulHom σ a') (mulHom τ (b - mulHom σ a'))
      = U.edgeInner b (mulHom τ b) - 2 * U.edgeInner b a'
        + U.edgeInner (mulHom σ a') a' := by
    rw [map_sub, hmul', U.edgeInner_sub_left, U.edgeInner_sub_right, U.edgeInner_sub_right,
      hcross']
    ring
  have h4 : U.edgeInner (mulHom σ a') a' = U.edgeInner a' (mulHom σ a') :=
    U.edgeInner_comm _ _
  rw [pairDefect, ← ha, ← hb, ← ha', ← hb', ← hτ, h1, h2, U.edgeInner_comm (mulHom τ b') b',
    h4, energy_eq, energy_eq, crossForm]
  simp only [ha, ha', hb, hb', hτ, residualHom_apply]
  ring

end Box

end OrientedLines.Discrete
