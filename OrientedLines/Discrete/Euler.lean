module

public import OrientedLines.Discrete.Energy

/-!
# The Euler equations of the variational problem

The displays `(psi)` and `(euler)` of the manuscript, for the minimising pair of `(energy)`.
Writing the residual `σ⁻¹(γ - κ_U F)` — the field that `(psi)` identifies with `∇ψ` — the
two equations are that the residual is orthogonal to `L²_sol,0(U)`, and that

`⟨∇h, σF + κ_U(σ⁻¹(γ - κ_U F))⟩_U = 0` for every `h` vanishing on `∂U`,

together with its divergence form `∇^*(σF + κ_U(σ⁻¹(γ - κ_U F))) = 0` in `U°`. The
identification of the residual with the gradient of a mean-zero potential `ψ` is not
formalised, so the equations are stated for the residual itself.

## Main results

* `OrientedLines.Discrete.Box.edgeInner_residual_eq_zero`: the display `(psi)`.
* `OrientedLines.Discrete.Box.edgeInner_euler`: the display `(euler)`.
* `OrientedLines.Discrete.Box.adjDiv_euler`: its divergence form on the interior.
-/

@[expose] public section

namespace OrientedLines.Discrete

namespace Box

variable {d : ℕ} (U : Box d)

/-- `σ⁻¹(γ - κ_U F)`, the field the display `(psi)` identifies with `∇ψ` -/
noncomputable def residual (σ : Site d → Fin d → ℝ) (κ : Site d → Fin d → Fin d → ℝ)
    (z : EdgePair d) : Site d → Fin d → ℝ :=
  mulHom (fun x i => (σ x i)⁻¹) (z.2 - U.streamOp κ z.1)

@[simp] theorem edgeInner_zero_right (F : Site d → Fin d → ℝ) : U.edgeInner F 0 = 0 := by
  rw [U.edgeInner_comm]
  exact U.edgeInner_zero_left F

theorem edgeInner_neg_right (F Q : Site d → Fin d → ℝ) :
    U.edgeInner F (-Q) = -U.edgeInner F Q := by
  rw [U.edgeInner_comm, ← neg_one_smul ℝ Q, U.edgeInner_smul_left, U.edgeInner_comm]
  ring

/-- **the Euler equation for the solenoidal variations**, the display `(psi)`: the residual
is orthogonal to the solenoidal fields of the cell. -/
theorem edgeInner_residual_eq_zero {σ : Site d → Fin d → ℝ}
    {κ : Site d → Fin d → Fin d → ℝ} {z : EdgePair d}
    (heuler : ∀ v : U.variations, U.energyBil σ κ z (U.varIncl v) = 0)
    {j : Site d → Fin d → ℝ} (hj : j ∈ U.solZero) :
    U.edgeInner (U.residual σ κ z) j = 0 := by
  have h := heuler ((0 : U.potZero), ⟨j, hj⟩)
  rw [U.energyBil_apply] at h
  have h1 : (U.varIncl ((0 : U.potZero), (⟨j, hj⟩ : U.solZero))).1 = 0 := rfl
  have h2 : (U.varIncl ((0 : U.potZero), (⟨j, hj⟩ : U.solZero))).2 = j := rfl
  rw [h1, h2] at h
  have hz : U.streamOp κ (0 : Site d → Fin d → ℝ) = 0 := by
    rw [← U.streamHom_apply κ 0, map_zero]
  have hm : mulHom σ (0 : Site d → Fin d → ℝ) = 0 := map_zero (mulHom σ)
  rw [hz, hm, U.edgeInner_zero_right, zero_add, sub_zero] at h
  rw [residual, U.edgeInner_comm, U.edgeInner_mulHom_comm]
  exact h

/-- **the Euler equation for the potential variations**, the display `(euler)`. -/
theorem edgeInner_euler {σ : Site d → Fin d → ℝ} {κ : Site d → Fin d → Fin d → ℝ}
    {z : EdgePair d} (heuler : ∀ v : U.variations, U.energyBil σ κ z (U.varIncl v) = 0)
    {h : Site d → ℝ} (hh : h ∈ U.zeroBoundary) :
    U.edgeInner (grad h) (mulHom σ z.1 + U.streamOp κ (U.residual σ κ z)) = 0 := by
  have hmem : grad h ∈ U.potZero := U.grad_mem_potZero hh
  have hv := heuler (⟨grad h, hmem⟩, (0 : U.solZero))
  rw [U.energyBil_apply] at hv
  have h1 : (U.varIncl ((⟨grad h, hmem⟩ : U.potZero), (0 : U.solZero))).1 = grad h := rfl
  have h2 : (U.varIncl ((⟨grad h, hmem⟩ : U.potZero), (0 : U.solZero))).2 = 0 := rfl
  rw [h1, h2] at hv
  -- the first term
  have hterm1 : U.edgeInner z.1 (mulHom σ (grad h))
      = U.edgeInner (grad h) (mulHom σ z.1) := U.edgeInner_mulHom_comm σ z.1 (grad h)
  -- the second term, through the skew-symmetry of the stream operator
  have hneg : (0 : Site d → Fin d → ℝ) - U.streamOp κ (grad h)
      = -U.streamOp κ (grad h) := by rw [zero_sub]
  have hres : U.residual σ κ z = mulHom (fun x i => (σ x i)⁻¹) (z.2 - U.streamOp κ z.1) := rfl
  have hterm2 : U.edgeInner (z.2 - U.streamOp κ z.1)
        (mulHom (fun x i => (σ x i)⁻¹) ((0 : Site d → Fin d → ℝ) - U.streamOp κ (grad h)))
      = U.edgeInner (grad h) (U.streamOp κ (U.residual σ κ z)) := by
    rw [hneg, map_neg, U.edgeInner_neg_right, ← U.edgeInner_mulHom_comm, ← hres,
      U.edgeInner_comm (U.streamOp κ (grad h)), U.edgeInner_streamOp, U.streamForm_skew,
      ← U.edgeInner_streamOp]
    ring
  rw [hterm1, hterm2, ← U.edgeInner_add_right] at hv
  exact hv

/-- the divergence form of the display `(euler)`: `∇^*(σF + κ∇ψ) = 0` in the interior -/
theorem adjDiv_euler (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    {κ : Site d → Fin d → Fin d → ℝ} {z : EdgePair d}
    (heuler : ∀ v : U.variations, U.energyBil σ κ z (U.varIncl v) = 0)
    {x : Site d} (hx : x ∈ U.interior) :
    U.adjDiv (mulHom σ z.1 + U.streamOp κ (U.residual σ κ z)) x = 0 := by
  refine U.adjDiv_eq_zero_of_forall_zeroBoundary hU (fun f hf => ?_) hx
  rw [U.edgeInner_comm]
  exact U.edgeInner_euler heuler hf

end Box

end OrientedLines.Discrete
