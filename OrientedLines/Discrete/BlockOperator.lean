module

public import OrientedLines.Discrete.Coarse
public import OrientedLines.Discrete.Euler

/-!
# The block operator and the means of the minimiser

The manuscript's symmetric block operator of the display `(energy)`,

`A = [[σ + κᵗσ⁻¹κ, -κᵗσ⁻¹], [-σ⁻¹κ, σ⁻¹]]`,

sends a pair `Z = (F, γ)` to `(σF + κR, R)` with `R = σ⁻¹(γ - κ_U F)` the residual, because
`κᵗ = -κ`. The energy form is the pairing of `A Z` with the second pair, so at the minimiser
the two Euler equations say exactly that `A Z_Q` is orthogonal to
`L²_pot,0(U) × L²_sol,0(U)`, and the coarse-grained form is read off from the means:

`A(U) Q · P = ⟨A Z_Q⟩_U · P`,

which is the display the manuscript obtains by differentiating with respect to the constant
data, and the first step of the dual variational formula `(freevar)`.

## Main results

* `OrientedLines.Discrete.Box.energyBil_eq_blockPair`: the energy form through `A`.
* `OrientedLines.Discrete.Box.edgeInner_constField`: pairing with a constant field is the
  mean.
* `OrientedLines.Discrete.Box.coarseBil_eq_edgeMean`: `⟨A Z_Q⟩_U = A(U) Q`.
-/

@[expose] public section

open Finset

namespace OrientedLines.Discrete

namespace Box

variable {d : ℕ} (U : Box d)

theorem edgeInner_sub_left (F G Q : Site d → Fin d → ℝ) :
    U.edgeInner (F - G) Q = U.edgeInner F Q - U.edgeInner G Q := by
  have hneg : ∀ H Q' : Site d → Fin d → ℝ, U.edgeInner (-H) Q' = -U.edgeInner H Q' := by
    intro H Q'
    rw [← neg_one_smul ℝ H, U.edgeInner_smul_left]
    ring
  rw [sub_eq_add_neg, U.edgeInner_add_left, hneg]
  ring

/-- **the block operator of the manuscript**: `A (F, γ) = (σF + κ_U R, R)` for the residual
`R = σ⁻¹(γ - κ_U F)`, since `κᵗ = -κ` -/
noncomputable def blockPair (σ : Site d → Fin d → ℝ) (κ : Site d → Fin d → Fin d → ℝ)
    (z : EdgePair d) : EdgePair d :=
  (mulHom σ z.1 + U.streamOp κ (U.residual σ κ z), U.residual σ κ z)

/-- **the energy form is the pairing of the block operator with the second pair.** -/
theorem energyBil_eq_blockPair (σ : Site d → Fin d → ℝ) (κ : Site d → Fin d → Fin d → ℝ)
    (z z' : EdgePair d) :
    U.energyBil σ κ z z'
      = U.edgeInner (U.blockPair σ κ z).1 z'.1 + U.edgeInner (U.blockPair σ κ z).2 z'.2 := by
  have hres : U.residual σ κ z = mulHom (fun x i => (σ x i)⁻¹) (z.2 - U.streamOp κ z.1) := rfl
  rw [U.energyBil_apply]
  -- the first term
  have h1 : U.edgeInner z.1 (mulHom σ z'.1) = U.edgeInner (mulHom σ z.1) z'.1 := by
    rw [U.edgeInner_mulHom_comm, U.edgeInner_comm]
  -- the second term
  have h2 : U.edgeInner (z.2 - U.streamOp κ z.1)
        (mulHom (fun x i => (σ x i)⁻¹) (z'.2 - U.streamOp κ z'.1))
      = U.edgeInner (U.residual σ κ z) z'.2
        + U.edgeInner (U.streamOp κ (U.residual σ κ z)) z'.1 := by
    rw [U.edgeInner_mulHom_comm, ← hres, U.edgeInner_sub_left]
    have hskew : U.edgeInner (U.streamOp κ z'.1) (U.residual σ κ z)
        = -U.edgeInner (U.streamOp κ (U.residual σ κ z)) z'.1 := by
      rw [U.edgeInner_comm, U.edgeInner_streamOp, U.streamForm_skew, ← U.edgeInner_streamOp,
        U.edgeInner_comm]
    rw [hskew, U.edgeInner_comm z'.2]
    ring
  rw [h1, h2, blockPair, U.edgeInner_add_left]
  ring

/-- pairing with a constant field is the mean -/
theorem edgeInner_constField (G : Site d → Fin d → ℝ) (p : Fin d → ℝ) :
    U.edgeInner G (constField p) = ∑ i, p i * U.edgeMean G i := by
  have key : ∀ i : Fin d, ∑ x ∈ U.edgeSet i, U.edgeWeight x i * G x i * constField p x i
      = p i * ∑ x ∈ U.edgeSet i, U.edgeWeight x i * G x i := by
    intro i
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by simp only [constField]; ring
  unfold edgeInner edgeMean
  rw [U.sum_edges (fun x i => U.edgeWeight x i * G x i * constField p x i),
    Finset.sum_congr rfl (fun i _ => key i), Finset.sum_div]
  exact Finset.sum_congr rfl fun i _ => by rw [mul_div_assoc]

/-- **the means of the block operator give the coarse-grained form**, the manuscript's
`⟨A Z_Q⟩_U = A(U) Q`. -/
theorem coarseBil_eq_edgeMean (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ) (Q P : Datum d) :
    U.coarseBil hU hσ κ Q P
      = (∑ i, P.1 i * U.edgeMean (U.blockPair σ κ (U.minimiser hU hσ κ Q)).1 i)
        + ∑ i, P.2 i * U.edgeMean (U.blockPair σ κ (U.minimiser hU hσ κ Q)).2 i := by
  classical
  set zQ : EdgePair d := U.minimiser hU hσ κ Q with hzQ
  have heuler : ∀ v : U.variations, U.energyBil σ κ zQ (U.varIncl v) = 0 :=
    U.energyBil_minimiser hU hσ κ Q
  -- the admissible pair `zP` is the datum plus a variation
  obtain ⟨w, hw⟩ := U.isAdmissible_iff.1 (U.isAdmissible_minimiser hU hσ κ P)
  have hsplit : U.coarseBil hU hσ κ Q P
      = U.energyBil σ κ zQ (datumHom P) + U.energyBil σ κ zQ (U.varIncl w) := by
    rw [U.coarseBil_apply, hw, map_add]
    rfl
  rw [hsplit, heuler w, add_zero, U.energyBil_eq_blockPair]
  have h1 : (datumHom P).1 = constField P.1 := rfl
  have h2 : (datumHom P).2 = constField P.2 := rfl
  rw [h1, h2, U.edgeInner_constField, U.edgeInner_constField]

/-- **the block pair of the minimiser is orthogonal to the variations**, the manuscript's
`A Z_Q ⊥ L²_pot,0(U) × L²_sol,0(U)` -/
theorem edgeInner_blockPair_eq_zero (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ) (Q : Datum d) :
    (∀ G ∈ U.potZero,
        U.edgeInner (U.blockPair σ κ (U.minimiser hU hσ κ Q)).1 G = 0)
      ∧ ∀ j ∈ U.solZero,
        U.edgeInner (U.blockPair σ κ (U.minimiser hU hσ κ Q)).2 j = 0 := by
  have heuler := U.energyBil_minimiser hU hσ κ Q
  constructor
  · rintro _ ⟨h, hh, rfl⟩
    have hgrad : gradHom h = grad h := rfl
    rw [hgrad, U.edgeInner_comm]
    exact U.edgeInner_euler heuler hh
  · intro j hj
    exact U.edgeInner_residual_eq_zero heuler hj

/-! ### The pairing of pairs of edge fields -/

/-- the plain pairing of two pairs of edge fields -/
noncomputable def pairDot (z z' : EdgePair d) : ℝ :=
  U.edgeInner z.1 z'.1 + U.edgeInner z.2 z'.2

theorem pairDot_comm (z z' : EdgePair d) : U.pairDot z z' = U.pairDot z' z := by
  unfold pairDot
  rw [U.edgeInner_comm z.1, U.edgeInner_comm z.2]

theorem pairDot_swap (z z' : EdgePair d) :
    U.pairDot (swapPair z) z' = U.pairDot z (swapPair z') := by
  unfold pairDot
  simp only [swapPair_fst, swapPair_snd]
  ring

theorem pairDot_add_left (z z' z'' : EdgePair d) :
    U.pairDot (z + z') z'' = U.pairDot z z'' + U.pairDot z' z'' := by
  unfold pairDot
  have h1 : ((z + z').1 : Site d → Fin d → ℝ) = z.1 + z'.1 := rfl
  have h2 : ((z + z').2 : Site d → Fin d → ℝ) = z.2 + z'.2 := rfl
  rw [h1, h2, U.edgeInner_add_left, U.edgeInner_add_left]
  ring

theorem pairDot_sub_left (z z' z'' : EdgePair d) :
    U.pairDot (z - z') z'' = U.pairDot z z'' - U.pairDot z' z'' := by
  unfold pairDot
  have h1 : ((z - z').1 : Site d → Fin d → ℝ) = z.1 - z'.1 := rfl
  have h2 : ((z - z').2 : Site d → Fin d → ℝ) = z.2 - z'.2 := rfl
  rw [h1, h2, U.edgeInner_sub_left, U.edgeInner_sub_left]
  ring

/-- the energy form is the pairing of the block operator with the second pair -/
theorem energyBil_eq_pairDot (σ : Site d → Fin d → ℝ) (κ : Site d → Fin d → Fin d → ℝ)
    (z z' : EdgePair d) :
    U.energyBil σ κ z z' = U.pairDot (U.blockPair σ κ z) z' :=
  U.energyBil_eq_blockPair σ κ z z'

/-! ### The inverse of the block operator -/

theorem mulHom_inv_mulHom {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    (F : Site d → Fin d → ℝ) : mulHom σ (mulHom (fun x i => (σ x i)⁻¹) F) = F := by
  funext x i
  simp only [mulHom_apply]
  field_simp [ne_of_gt (hσ x i)]

/-- **`A⁻¹ = S A S`**, the identity the manuscript verifies by block inversion: applying the
block operator, swapping, applying it again and swapping returns the pair. -/
theorem blockPair_swap_blockPair_swap {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    (κ : Site d → Fin d → Fin d → ℝ) (z : EdgePair d) :
    U.blockPair σ κ (swapPair (U.blockPair σ κ (swapPair z))) = z := by
  set R : Site d → Fin d → ℝ :=
    mulHom (fun x i => (σ x i)⁻¹) (z.1 - U.streamOp κ z.2) with hR
  have hswap : U.blockPair σ κ (swapPair z)
      = (mulHom σ z.2 + U.streamOp κ R, R) := rfl
  have hw : swapPair (U.blockPair σ κ (swapPair z))
      = (R, mulHom σ z.2 + U.streamOp κ R) := by rw [hswap]; rfl
  rw [hw]
  have hres : U.residual σ κ (R, mulHom σ z.2 + U.streamOp κ R) = z.2 := by
    have h : (mulHom σ z.2 + U.streamOp κ R) - U.streamOp κ R = mulHom σ z.2 := by
      funext x i
      simp only [Pi.sub_apply, Pi.add_apply]
      ring
    have h2 : U.residual σ κ (R, mulHom σ z.2 + U.streamOp κ R)
        = mulHom (fun x i => (σ x i)⁻¹)
            ((mulHom σ z.2 + U.streamOp κ R) - U.streamOp κ R) := rfl
    rw [h2, h]
    funext x i
    simp only [mulHom_apply]
    field_simp [ne_of_gt (hσ x i)]
  have hfst : mulHom σ R + U.streamOp κ z.2 = z.1 := by
    rw [hR, mulHom_inv_mulHom hσ]
    funext x i
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  refine Prod.ext ?_ hres
  show mulHom σ R + U.streamOp κ (U.residual σ κ (R, mulHom σ z.2 + U.streamOp κ R)) = z.1
  rw [hres, hfst]

@[simp] theorem swapPair_swapPair {α : Type*} (z : α × α) : swapPair (swapPair z) = z := rfl

/-- `A S A = S`: the form the inverse identity takes after one swap -/
theorem blockPair_swap_blockPair {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    (κ : Site d → Fin d → Fin d → ℝ) (z : EdgePair d) :
    U.blockPair σ κ (swapPair (U.blockPair σ κ z)) = swapPair z := by
  have h := U.blockPair_swap_blockPair_swap hσ κ (swapPair z)
  rwa [swapPair_swapPair] at h

end Box

end OrientedLines.Discrete
