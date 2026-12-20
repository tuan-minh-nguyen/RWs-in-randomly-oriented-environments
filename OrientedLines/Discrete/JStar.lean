module

public import OrientedLines.Discrete.Corrector
public import OrientedLines.Discrete.Dual

/-!
# The functional `J^*` and the identity `(Jid)`

The display `(Jdef)` of the manuscript maximises

`-½⟨∇h, σ∇h⟩_U - ⟨p, aᵗ∇h⟩_U + ⟨q, ∇h⟩_U`

over `A^*(U) = {h : ∇^*aᵗ∇h = 0 in U°}`, where `a = σ + κ_U`. The display `(Jid)` says that
the maximiser modulo constants is the corrector `v* = ψ - p·x - u` of the minimising pair of
`(energy)`, and that the maximum is `½ P·A(U)P - p·q`.

Here `∇v* = R - F` for the residual `R = σ⁻¹(γ - κ_U F)` of `(psi)`; the corrector lies in
`A^*(U)` because `aᵗ∇v* = γ - (σF + κ_U R)` and both terms are divergence free in the
interior; and completing the square gives the maximum.

## Main results

* `OrientedLines.Discrete.Box.isAdmissibleJ_corrector`: `v* ∈ A^*(U)`.
* `OrientedLines.Discrete.Box.jFunctional_eq_sub`: the functional, completed to a square.
* `OrientedLines.Discrete.Box.jFunctional_le`: `v*` maximises the functional.
* `OrientedLines.Discrete.Box.jFunctional_corrector`: the maximum is `½P·A(U)P - p·q`.
-/

@[expose] public section

open Finset

namespace OrientedLines.Discrete

namespace Box

variable {d : ℕ} (U : Box d)

/-- the operator `a = σ + κ_U` of the manuscript -/
noncomputable def aOp (σ : Site d → Fin d → ℝ) (κ : Site d → Fin d → Fin d → ℝ)
    (F : Site d → Fin d → ℝ) : Site d → Fin d → ℝ :=
  mulHom σ F + U.streamOp κ F

/-- its transpose `aᵗ = σ - κ_U` -/
noncomputable def aOpT (σ : Site d → Fin d → ℝ) (κ : Site d → Fin d → Fin d → ℝ)
    (F : Site d → Fin d → ℝ) : Site d → Fin d → ℝ :=
  mulHom σ F - U.streamOp κ F

/-- `⟨a F, G⟩_U = ⟨F, aᵗ G⟩_U` -/
theorem edgeInner_aOp (σ : Site d → Fin d → ℝ) (κ : Site d → Fin d → Fin d → ℝ)
    (F G : Site d → Fin d → ℝ) :
    U.edgeInner (U.aOp σ κ F) G = U.edgeInner F (U.aOpT σ κ G) := by
  unfold aOp aOpT
  rw [U.edgeInner_add_left, U.edgeInner_sub_right, U.edgeInner_mulHom_comm,
    U.edgeInner_comm (mulHom σ F)]
  have hskew : U.edgeInner (U.streamOp κ F) G = -U.edgeInner F (U.streamOp κ G) := by
    rw [U.edgeInner_comm, U.edgeInner_streamOp, U.streamForm_skew, ← U.edgeInner_streamOp]
  rw [hskew]
  ring

/-- the class `A^*(U) = {h : ∇^*aᵗ∇h = 0 in U°}` of the display `(Jdef)` -/
def IsAdmissibleJ (σ : Site d → Fin d → ℝ) (κ : Site d → Fin d → Fin d → ℝ)
    (h : Site d → ℝ) : Prop :=
  ∀ x ∈ U.interior, U.adjDiv (U.aOpT σ κ (grad h)) x = 0

/-- the functional of the display `(Jdef)` -/
noncomputable def jFunctional (σ : Site d → Fin d → ℝ) (κ : Site d → Fin d → Fin d → ℝ)
    (p q : Fin d → ℝ) (h : Site d → ℝ) : ℝ :=
  -(1 / 2) * U.edgeInner (grad h) (mulHom σ (grad h))
    - U.edgeInner (constField p) (U.aOpT σ κ (grad h))
    + U.edgeInner (constField q) (grad h)

/-! ### The corrector -/

/-- **the corrector `v* = ψ - p·x - u`**, whose gradient is `R - F` on the cell -/
theorem exists_corrector (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    {κ : Site d → Fin d → Fin d → ℝ} {p q : Fin d → ℝ} {z : EdgePair d}
    (hadm : U.IsAdmissible p q z)
    (heuler : ∀ v : U.variations, U.energyBil σ κ z (U.varIncl v) = 0) :
    ∃ v : Site d → ℝ, ∀ e ∈ U.edges,
      grad v e.1 e.2 = (U.residual σ κ z - z.1) e.1 e.2 := by
  obtain ⟨ψ, hψ⟩ := U.exists_grad_eq_residual hU heuler
  obtain ⟨u, hu, hgu⟩ := hadm.1
  refine ⟨fun x => ψ x - ((∑ i, p i * (x i : ℝ)) + u x), fun e he => ?_⟩
  have hfun : (fun x : Site d => ψ x - ((∑ i, p i * (x i : ℝ)) + u x))
      = ψ - ((fun x : Site d => ∑ i, p i * (x i : ℝ)) + u) := rfl
  have hz : z.1 = constField p + grad u := by
    rw [gradHom_apply] at hgu
    funext x j
    simp only [hgu, Pi.sub_apply, Pi.add_apply]
    ring
  have hsub : ∀ f g : Site d → ℝ, grad (f - g) = grad f - grad g := by
    intro f g
    funext x i
    simp only [grad, Pi.sub_apply]
    ring
  have hgrad : grad (fun x : Site d => ψ x - ((∑ i, p i * (x i : ℝ)) + u x))
      = grad ψ - (constField p + grad u) := by
    rw [hfun, hsub, grad_add, grad_linear]
  rw [hgrad]
  simp only [Pi.sub_apply]
  rw [hψ e he, hz]

/-- `aᵗ∇v* = γ - (σF + κ_U R)` on the edges of the cell -/
theorem aOpT_corrector {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    {κ : Site d → Fin d → Fin d → ℝ} {z : EdgePair d} {v : Site d → ℝ}
    (hv : ∀ e ∈ U.edges, grad v e.1 e.2 = (U.residual σ κ z - z.1) e.1 e.2)
    {e : Site d × Fin d} (he : e ∈ U.edges) :
    U.aOpT σ κ (grad v) e.1 e.2
      = (z.2 - (mulHom σ z.1 + U.streamOp κ (U.residual σ κ z))) e.1 e.2 := by
  have hstream : U.streamOp κ (grad v) = U.streamOp κ (U.residual σ κ z - z.1) :=
    U.streamOp_congr κ hv
  have hmul : mulHom σ (U.residual σ κ z) = z.2 - U.streamOp κ z.1 := by
    funext x i
    simp only [mulHom_apply, residual, Pi.sub_apply]
    field_simp [ne_of_gt (hσ x i)]
  have hstream' : U.streamOp κ (U.residual σ κ z - z.1)
      = U.streamOp κ (U.residual σ κ z) - U.streamOp κ z.1 := by
    rw [sub_eq_add_neg, U.streamOp_add, ← neg_one_smul ℝ z.1, U.streamOp_smul]
    simp [sub_eq_add_neg]
  have hvalue := congrFun (congrFun hmul e.1) e.2
  have hs := congrFun (congrFun (hstream.trans hstream') e.1) e.2
  unfold aOpT
  simp only [Pi.sub_apply, Pi.add_apply, mulHom_apply]
  rw [hv e he]
  simp only [Pi.sub_apply, mulHom_apply] at hvalue
  simp only [Pi.sub_apply] at hs ⊢
  rw [hs]
  have hmul' : σ e.1 e.2 * U.residual σ κ z e.1 e.2
      = z.2 e.1 e.2 - U.streamOp κ z.1 e.1 e.2 := hvalue
  nlinarith [hmul']

/-- **the corrector lies in `A^*(U)`.** -/
theorem isAdmissibleJ_corrector (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) {κ : Site d → Fin d → Fin d → ℝ} {p q : Fin d → ℝ}
    {z : EdgePair d} (hadm : U.IsAdmissible p q z)
    (heuler : ∀ v : U.variations, U.energyBil σ κ z (U.varIncl v) = 0)
    {v : Site d → ℝ}
    (hv : ∀ e ∈ U.edges, grad v e.1 e.2 = (U.residual σ κ z - z.1) e.1 e.2) :
    U.IsAdmissibleJ σ κ v := by
  intro x hx
  rw [U.adjDiv_congr (fun e he => U.aOpT_corrector hσ hv he)
    (U.interior_subset_vertices hx), U.adjDiv_sub]
  -- the second field is divergence free by the Euler equation
  have h2 : U.adjDiv (mulHom σ z.1 + U.streamOp κ (U.residual σ κ z)) x = 0 :=
    U.adjDiv_euler hU heuler hx
  -- the first is, because `γ = q + j`
  have hz2 : z.2 = constField q + (z.2 - constField q) := by
    funext y j
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  have hdiv := ((U.mem_solZero_iff_adjDiv hU).1 hadm.2).2 x (U.interior_subset_vertices hx)
  have h1 : U.adjDiv z.2 x = 0 := by
    conv_lhs => rw [hz2]
    rw [U.adjDiv_add, U.adjDiv_constField q hx, hdiv, add_zero]
  rw [h1, h2, sub_zero]

/-! ### The maximum -/

/-- the manuscript's computation `⟨σ∇v*, ∇h⟩_U = ⟨q, ∇h⟩_U - ⟨p, aᵗ∇h⟩_U` -/
theorem edgeInner_mulHom_corrector (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) {κ : Site d → Fin d → Fin d → ℝ} {p q : Fin d → ℝ}
    {z : EdgePair d} (hadm : U.IsAdmissible p q z) {v : Site d → ℝ}
    (hv : ∀ e ∈ U.edges, grad v e.1 e.2 = (U.residual σ κ z - z.1) e.1 e.2)
    {h : Site d → ℝ} (hh : U.IsAdmissibleJ σ κ h) :
    U.edgeInner (mulHom σ (grad v)) (grad h)
      = U.edgeInner (constField q) (grad h)
        - U.edgeInner (constField p) (U.aOpT σ κ (grad h)) := by
  -- `σ∇v* = γ - a F` on the edges of the cell
  have hmul : mulHom σ (U.residual σ κ z) = z.2 - U.streamOp κ z.1 := by
    funext x i
    simp only [mulHom_apply, residual, Pi.sub_apply]
    field_simp [ne_of_gt (hσ x i)]
  have hfield : ∀ e ∈ U.edges, mulHom σ (grad v) e.1 e.2
      = (z.2 - U.aOp σ κ z.1) e.1 e.2 := by
    intro e he
    have hval := congrFun (congrFun hmul e.1) e.2
    simp only [mulHom_apply, Pi.sub_apply] at hval ⊢
    rw [hv e he]
    simp only [Pi.sub_apply, aOp, Pi.add_apply, mulHom_apply]
    nlinarith [hval]
  rw [U.edgeInner_congr_left hfield]
  -- split the two terms
  have hsplit : U.edgeInner (z.2 - U.aOp σ κ z.1) (grad h)
      = U.edgeInner z.2 (grad h) - U.edgeInner (U.aOp σ κ z.1) (grad h) :=
    U.edgeInner_sub_left _ _ _
  rw [hsplit, U.edgeInner_aOp]
  -- the solenoidal part kills the gradient
  have hz2 : z.2 = constField q + (z.2 - constField q) := by
    funext y j
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  have hq : U.edgeInner z.2 (grad h) = U.edgeInner (constField q) (grad h) := by
    conv_lhs => rw [hz2]
    rw [U.edgeInner_add_left, hadm.2.2 h, add_zero]
  -- the zero-boundary part is killed by the admissibility of `h`
  obtain ⟨u, hu, hgu⟩ := hadm.1
  have hz1 : z.1 = constField p + grad u := by
    rw [gradHom_apply] at hgu
    funext x j
    simp only [hgu, Pi.sub_apply, Pi.add_apply]
    ring
  have hp : U.edgeInner z.1 (U.aOpT σ κ (grad h))
      = U.edgeInner (constField p) (U.aOpT σ κ (grad h)) := by
    conv_lhs => rw [hz1]
    rw [U.edgeInner_add_left]
    have hzero : U.edgeInner (grad u) (U.aOpT σ κ (grad h)) = 0 := by
      rw [U.edgeInner_comm]
      exact (U.edgeInner_potZero_eq_zero_iff hU _).2 hh _ (U.grad_mem_potZero hu)
    rw [hzero, add_zero]
  rw [hq, hp]

/-- **the functional of `(Jdef)`, completed to a square.** -/
theorem jFunctional_eq_sub (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) {κ : Site d → Fin d → Fin d → ℝ} {p q : Fin d → ℝ}
    {z : EdgePair d} (hadm : U.IsAdmissible p q z) {v : Site d → ℝ}
    (hv : ∀ e ∈ U.edges, grad v e.1 e.2 = (U.residual σ κ z - z.1) e.1 e.2)
    {h : Site d → ℝ} (hh : U.IsAdmissibleJ σ κ h) :
    U.jFunctional σ κ p q h
      = (1 / 2) * U.edgeInner (grad v) (mulHom σ (grad v))
        - (1 / 2) * U.edgeInner (grad h - grad v) (mulHom σ (grad h - grad v)) := by
  have hkey := U.edgeInner_mulHom_corrector hU hσ hadm hv hh
  have hcross : U.edgeInner (grad v) (mulHom σ (grad h))
      = U.edgeInner (mulHom σ (grad v)) (grad h) := by
    rw [U.edgeInner_mulHom_comm, U.edgeInner_comm]
  have hexp : U.edgeInner (grad h - grad v) (mulHom σ (grad h - grad v))
      = U.edgeInner (grad h) (mulHom σ (grad h))
        - 2 * U.edgeInner (grad v) (mulHom σ (grad h))
        + U.edgeInner (grad v) (mulHom σ (grad v)) := by
    rw [map_sub, U.edgeInner_sub_left, U.edgeInner_sub_right, U.edgeInner_sub_right,
      U.edgeInner_mulHom_comm (G := grad h) (F := grad v)]
    ring
  unfold jFunctional
  rw [hexp, hcross, hkey]
  ring

/-- **the corrector maximises the functional of `(Jdef)`.** -/
theorem jFunctional_le (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) {κ : Site d → Fin d → Fin d → ℝ} {p q : Fin d → ℝ}
    {z : EdgePair d} (hadm : U.IsAdmissible p q z)
    (heuler : ∀ w : U.variations, U.energyBil σ κ z (U.varIncl w) = 0)
    {v : Site d → ℝ}
    (hv : ∀ e ∈ U.edges, grad v e.1 e.2 = (U.residual σ κ z - z.1) e.1 e.2)
    {h : Site d → ℝ} (hh : U.IsAdmissibleJ σ κ h) :
    U.jFunctional σ κ p q h ≤ U.jFunctional σ κ p q v := by
  have hvJ : U.IsAdmissibleJ σ κ v := U.isAdmissibleJ_corrector hU hσ hadm heuler hv
  have h1 := U.jFunctional_eq_sub hU hσ hadm hv hh
  have h2 := U.jFunctional_eq_sub hU hσ hadm hv hvJ
  have hzero : U.edgeInner (grad v - grad v) (mulHom σ (grad v - grad v)) = 0 := by
    rw [sub_self, map_zero, U.edgeInner_zero_left]
  rw [hzero, mul_zero, sub_zero] at h2
  have hnn : 0 ≤ U.edgeInner (grad h - grad v) (mulHom σ (grad h - grad v)) :=
    U.edgeInner_mulHom_self_nonneg (fun x i => (hσ x i).le) _
  rw [h1, h2]
  linarith

/-- **the maximum of `(Jdef)` is `½P·A(U)P - p·q`**, the display `(Jid)`. -/
theorem jFunctional_corrector (hsize : ∀ j, 0 < U.size j) (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i) {κ : Site d → Fin d → Fin d → ℝ}
    {p q : Fin d → ℝ} {z : EdgePair d} (hadm : U.IsAdmissible p q z)
    (hmin : ∀ z' : EdgePair d, U.IsAdmissible p q z' → U.energy σ κ z ≤ U.energy σ κ z')
    (heuler : ∀ w : U.variations, U.energyBil σ κ z (U.varIncl w) = 0)
    {v : Site d → ℝ}
    (hv : ∀ e ∈ U.edges, grad v e.1 e.2 = (U.residual σ κ z - z.1) e.1 e.2) :
    U.jFunctional σ κ p q v
      = (1 / 2) * U.coarseForm σ κ p q - ∑ i, p i * q i := by
  have hvJ : U.IsAdmissibleJ σ κ v := U.isAdmissibleJ_corrector hU hσ hadm heuler hv
  have h2 := U.jFunctional_eq_sub hU hσ hadm hv hvJ
  have hzero : U.edgeInner (grad v - grad v) (mulHom σ (grad v - grad v)) = 0 := by
    rw [sub_self, map_zero, U.edgeInner_zero_left]
  rw [hzero, mul_zero, sub_zero] at h2
  have henergy := U.edgeInner_gradCorrector hsize hσ κ hadm hmin
  have hcongr : U.edgeInner (grad v) (mulHom σ (grad v))
      = U.edgeInner (U.residual σ κ z - z.1) (mulHom σ (U.residual σ κ z - z.1)) := by
    refine (U.edgeInner_congr_left hv).trans (U.edgeInner_congr_right fun e he => ?_)
    simp only [mulHom_apply]
    rw [hv e he]
  rw [h2, hcongr, henergy]
  ring

/-- Equality in (Jdef) determines the maximizing potential modulo constants. -/
theorem jFunctional_unique_mod_constants (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) {κ : Site d → Fin d → Fin d → ℝ} {p q : Fin d → ℝ}
    {z : EdgePair d} (hadm : U.IsAdmissible p q z) {v : Site d → ℝ}
    (hv : ∀ e ∈ U.edges, grad v e.1 e.2 = (U.residual σ κ z-z.1) e.1 e.2)
    {h : Site d → ℝ} (hh : U.IsAdmissibleJ σ κ h)
    (heq : U.jFunctional σ κ p q h = (1/2)*U.edgeInner (grad v) (mulHom σ (grad v))) :
    ∀ x ∈ U.vertices, h x = v x+(h U.corner-v U.corner) := by
  have hj := U.jFunctional_eq_sub hU hσ hadm hv hh
  rw [heq] at hj
  have hzero : U.edgeInner (grad h-grad v) (mulHom σ (grad h-grad v)) = 0 := by linarith
  apply U.eq_add_const_of_grad_eq
  intro e he
  have hh := U.eq_zero_of_edgeInner_mulHom_self hU hσ hzero he
  exact sub_eq_zero.1 hh

end Box

end OrientedLines.Discrete
