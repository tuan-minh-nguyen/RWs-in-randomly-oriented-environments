module

public import OrientedLines.Discrete.CoarseMatrix
public import OrientedLines.Discrete.PairBound

/-!
# Two identities of Proposition 5.2

The local energy identities rest on two steps that are deterministic statements about a cell.

The first is the summation by parts that defines the bulk term: since the potential vanishes
on the boundary, the product rule `(product)` applied to `η u` and the vanishing mean of the
gradient of a zero-boundary potential give `⟨η_e p, ∇u⟩_U = -⟨u_e p, ∇η⟩_U` for every vertex
test `η`.

The second is the manuscript's "summing `(pairen)` at `ν = 1`". The coarse-grained matrix is
the matrix of the coarse-grained bilinear form in the coordinates of the datum, so its diagonal
entry at a coordinate is the coarse-grained form at that coordinate datum, and its trace is the
sum of the `2d` of them. The exact identity `(pairen)` evaluates each defect as the sum of the
two coarse-grained forms less twice the pairing, which is one at complementary coordinate data;
summing gives the trace less `2d`.

## Main results

* `OrientedLines.Discrete.Box.edgeMean_edgeAvg_mul_grad`: the summation by parts.
* `OrientedLines.Discrete.Box.trace_coarseMatrix`: the trace as a sum of coarse-grained forms.
* `OrientedLines.Discrete.Box.sum_pairDefect_eq`: the trace form of `(pairen)`.
-/

@[expose] public section

open Finset

namespace OrientedLines.Discrete

namespace Box

variable {d : ℕ} (U : Box d)

/-- **summation by parts for the vertex average**: if `u` vanishes on the boundary, then for
every vertex test `η` the manuscript's `⟨η_e p, ∇u⟩_U = -⟨u_e p, ∇η⟩_U` holds in each
direction. -/
theorem edgeMean_edgeAvg_mul_grad {u : Site d → ℝ} (hu : ∀ x ∈ U.boundary, u x = 0)
    (η : Site d → ℝ) (i : Fin d) :
    U.edgeMean (fun x j => edgeAvg η x j * grad u x j) i
      = -U.edgeMean (fun x j => edgeAvg u x j * grad η x j) i := by
  have hfun : (fun x j => edgeAvg η x j * grad u x j)
      = grad (fun y => η y * u y) - fun x j => edgeAvg u x j * grad η x j := by
    funext x j
    have h := grad_mul η u x j
    simp only [Pi.sub_apply]
    linarith [h]
  have hzero : U.edgeMean (grad fun y => η y * u y) i = 0 :=
    U.edgeMean_grad_eq_zero (fun x hx => by rw [hu x hx, mul_zero]) i
  rw [hfun, U.edgeMean_sub, hzero, zero_sub]

/-! ### The trace form of `(pairen)` -/

theorem datumEquiv_apply' (P : Fin d ⊕ Fin d → ℝ) :
    datumEquiv d P = (fun i => P (Sum.inl i), fun i => P (Sum.inr i)) := rfl

theorem datumEquiv_single_inl (i : Fin d) :
    datumEquiv d (Pi.single (Sum.inl i) (1:ℝ)) = (Pi.single i 1, 0) := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    simp [datumEquiv_apply', Pi.single_apply]

theorem datumEquiv_single_inr (i : Fin d) :
    datumEquiv d (Pi.single (Sum.inr i) (1:ℝ)) = (0, Pi.single i 1) := by
  refine Prod.ext (funext fun j => ?_) (funext fun j => ?_) <;>
    simp [datumEquiv_apply', Pi.single_apply]

/-- **the trace of the coarse-grained matrix is the sum of the coarse-grained forms at the
`2d` coordinate data**. -/
theorem trace_coarseMatrix (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ) :
    (U.coarseMatrix hU hσ κ).trace
      = (∑ i : Fin d, U.coarseForm σ κ (Pi.single i 1) 0)
        + ∑ i : Fin d, U.coarseForm σ κ 0 (Pi.single i 1) := by
  have hdiag : ∀ k : Fin d ⊕ Fin d, U.coarseMatrix hU hσ κ k k
      = U.coarseForm σ κ (datumEquiv d (Pi.single k (1:ℝ))).1
          (datumEquiv d (Pi.single k (1:ℝ))).2 := by
    intro k
    rw [U.coarseForm_eq_coarseBil hU hσ κ (datumEquiv d (Pi.single k (1:ℝ)))]
    unfold coarseMatrix
    rw [LinearMap.BilinForm.toMatrix'_apply]
    rfl
  rw [Matrix.trace, Fintype.sum_sum_type]
  congr 1
  · exact Finset.sum_congr rfl fun i _ => by
      rw [Matrix.diag_apply, hdiag, datumEquiv_single_inl]
  · exact Finset.sum_congr rfl fun i _ => by
      rw [Matrix.diag_apply, hdiag, datumEquiv_single_inr]

theorem sum_single_mul_single (i : Fin d) :
    (∑ j : Fin d, ((Pi.single i 1 : Fin d → ℝ) j) * ((Pi.single i 1 : Fin d → ℝ) j)) = 1 := by
  simp [Pi.single_apply]

/-- **the trace form of `(pairen)`**: summing the exact identity over the `2d` coordinate data
gives the trace of the coarse-grained matrix, less `2d`. This is the manuscript's step
"summing `(pairen)` at `ν = 1`". -/
theorem sum_pairDefect_eq (hU : 0 < U.volume) (hsize : ∀ j, 0 < U.size j)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ) :
    (∑ i : Fin d, U.pairDefect σ κ (U.minimiser hU hσ κ (Pi.single i 1, 0))
        (U.minimiser hU hσ κ (0, Pi.single i 1)))
      = (U.coarseMatrix hU hσ κ).trace - 2 * d := by
  have hterm : ∀ i : Fin d,
      U.pairDefect σ κ (U.minimiser hU hσ κ (Pi.single i 1, 0))
          (U.minimiser hU hσ κ (0, Pi.single i 1))
        = U.coarseForm σ κ (Pi.single i 1) 0 + U.coarseForm σ κ 0 (Pi.single i 1) - 2 := by
    intro i
    have e1 : U.energy σ κ (U.minimiser hU hσ κ (Pi.single i 1, 0))
        = U.coarseForm σ κ (Pi.single i 1) 0 :=
      (U.coarseForm_eq_of_isMin (fun x j => (hσ x j).le)
        (U.isAdmissible_minimiser hU hσ κ (Pi.single i 1, 0))
        (fun z' hz' => U.energy_minimiser_le hU hσ κ (Pi.single i 1, 0) hz')).symm
    have e2 : U.energy σ κ (U.minimiser hU hσ κ (0, Pi.single i 1))
        = U.coarseForm σ κ 0 (Pi.single i 1) :=
      (U.coarseForm_eq_of_isMin (fun x j => (hσ x j).le)
        (U.isAdmissible_minimiser hU hσ κ (0, Pi.single i 1))
        (fun z' hz' => U.energy_minimiser_le hU hσ κ (0, Pi.single i 1) hz')).symm
    have e3 : U.crossForm κ (U.minimiser hU hσ κ (Pi.single i 1, 0))
        (U.minimiser hU hσ κ (0, Pi.single i 1)) = 1 := by
      rw [U.crossForm_of_isAdmissible hsize κ
        (U.isAdmissible_minimiser hU hσ κ (Pi.single i 1, 0))
        (U.isAdmissible_minimiser hU hσ κ (0, Pi.single i 1))]
      exact sum_single_mul_single i
    rw [U.pairDefect_eq hσ κ, e1, e2, e3]
    ring
  rw [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hterm i, U.trace_coarseMatrix hU hσ κ,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  ring

end Box

end OrientedLines.Discrete
