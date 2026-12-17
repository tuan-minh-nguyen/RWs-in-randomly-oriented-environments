module

public import OrientedLines.Discrete.BlockOperator

/-!
# The corrector `v*` and the identity `(Jid)`

The manuscript sets `v* = ψ - p·x - u` for the minimising pair, so that `∇v* = R - F` with
`R = σ⁻¹(γ - κ_U F)` the residual of `(psi)` and `F = p + ∇u`. The last equality of the
display `(Jid)`,

`½ ⟨∇v*, σ∇v*⟩_U = ½ P · A(U) P - p · q`,

follows from the identity `⟨F, γ - κ_U F⟩_U = p · q`, which is where the orthogonality of
the potential and solenoidal fields, their vanishing means and the skew-symmetry of the
stream operator all enter.

## Main results

* `OrientedLines.Discrete.Box.edgeInner_fst_residual`: `⟨F, γ - κ_U F⟩_U = p · q`.
* `OrientedLines.Discrete.Box.edgeInner_gradCorrector`: the last equality of `(Jid)`.
-/

@[expose] public section

open Finset

namespace OrientedLines.Discrete

namespace Box

variable {d : ℕ} (U : Box d)

theorem edgeInner_sub_right (F G Q : Site d → Fin d → ℝ) :
    U.edgeInner F (G - Q) = U.edgeInner F G - U.edgeInner F Q := by
  rw [U.edgeInner_comm, U.edgeInner_sub_left, U.edgeInner_comm G, U.edgeInner_comm Q]

/-- **`⟨F, γ - κ_U F⟩_U = p · q`** for an admissible pair of the datum `(p, q)`. -/
theorem edgeInner_fst_residual (hsize : ∀ j, 0 < U.size j)
    (κ : Site d → Fin d → Fin d → ℝ) {p q : Fin d → ℝ} {z : EdgePair d}
    (hadm : U.IsAdmissible p q z) :
    U.edgeInner z.1 (z.2 - U.streamOp κ z.1) = ∑ i, p i * q i := by
  classical
  obtain ⟨u, hu, hgu⟩ := hadm.1
  have hF : z.1 = constField p + grad u := by
    rw [gradHom_apply] at hgu
    funext x j
    simp only [hgu, Pi.sub_apply, Pi.add_apply]
    ring
  have hG : z.2 = constField q + (z.2 - constField q) := by
    funext x j
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  -- the stream term vanishes
  have hstream : U.edgeInner z.1 (U.streamOp κ z.1) = 0 := U.edgeInner_streamOp_self κ z.1
  rw [U.edgeInner_sub_right, hstream, sub_zero]
  -- the four terms of `⟨p + ∇u, q + j⟩`
  have hsplit : U.edgeInner z.1 z.2
      = U.edgeInner (constField p) (constField q)
        + U.edgeInner (constField p) (z.2 - constField q)
        + U.edgeInner (grad u) (constField q)
        + U.edgeInner (grad u) (z.2 - constField q) := by
    conv_lhs => rw [hF, hG]
    rw [U.edgeInner_add_left, U.edgeInner_add_right, U.edgeInner_add_right]
    ring
  have h2 : U.edgeInner (constField p) (z.2 - constField q) = 0 := by
    rw [U.edgeInner_comm, U.edgeInner_constField]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [U.edgeMean_eq_zero_of_mem_solZero hadm.2 i, mul_zero]
  have h3 : U.edgeInner (grad u) (constField q) = 0 := by
    rw [U.edgeInner_constField]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [U.edgeMean_grad_eq_zero (fun x hx => U.eq_zero_of_mem_boundary hu hx) i, mul_zero]
  have h4 : U.edgeInner (grad u) (z.2 - constField q) = 0 :=
    U.edgeInner_eq_zero_of_mem_potZero_of_mem_solZero (U.grad_mem_potZero hu) hadm.2
  have h1 : U.edgeInner (constField p) (constField q) = ∑ i, p i * q i := by
    rw [U.edgeInner_constField]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [U.edgeMean_of_const (F := constField p) (c := p i) hsize i (fun _ => rfl)]
    ring
  rw [hsplit, h1, h2, h3, h4, add_zero, add_zero, add_zero]

/-- **the last equality of the display `(Jid)`**: the energy of the gradient `∇v* = R - F`
of the manuscript's corrector. -/
theorem edgeInner_gradCorrector (hsize : ∀ j, 0 < U.size j) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ) {p q : Fin d → ℝ}
    {z : EdgePair d} (hadm : U.IsAdmissible p q z)
    (hmin : ∀ z' : EdgePair d, U.IsAdmissible p q z' → U.energy σ κ z ≤ U.energy σ κ z') :
    U.edgeInner (U.residual σ κ z - z.1) (mulHom σ (U.residual σ κ z - z.1))
      = U.coarseForm σ κ p q - 2 * ∑ i, p i * q i := by
  have hres : mulHom σ (U.residual σ κ z) = z.2 - U.streamOp κ z.1 := by
    funext x i
    simp only [mulHom_apply, residual, Pi.sub_apply]
    field_simp [ne_of_gt (hσ x i)]
  have hcoarse : U.coarseForm σ κ p q
      = U.edgeInner z.1 (mulHom σ z.1)
        + U.edgeInner (U.residual σ κ z) (mulHom σ (U.residual σ κ z)) := by
    rw [U.coarseForm_eq_of_isMin (fun x i => (hσ x i).le) hadm hmin, U.energy_eq]
    congr 1
    rw [← hres, U.edgeInner_mulHom_comm]
    have : mulHom (fun x i => (σ x i)⁻¹) (mulHom σ (U.residual σ κ z)) = U.residual σ κ z := by
      funext x i
      simp only [mulHom_apply]
      field_simp [ne_of_gt (hσ x i)]
    rw [this]
    exact U.edgeInner_comm _ _
  have hcross : U.edgeInner z.1 (mulHom σ (U.residual σ κ z)) = ∑ i, p i * q i := by
    rw [hres]
    exact U.edgeInner_fst_residual hsize κ hadm
  rw [U.edgeInner_sub_left, map_sub, U.edgeInner_sub_right, U.edgeInner_sub_right,
    U.edgeInner_mulHom_comm (G := z.1) (F := U.residual σ κ z), hcross, hcoarse]
  ring

end Box

end OrientedLines.Discrete
