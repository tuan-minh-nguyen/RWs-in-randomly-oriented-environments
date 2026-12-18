module

public import OrientedLines.Discrete.StreamDivergence

/-!
# The transport term against a zero-boundary test

In the proof of Proposition `orig` the fine and the coarse Dirichlet equations are subtracted
against a test function vanishing outside a finite set. What is left of the transport is

`-∑_j ⟨f, v_j(τ_{e_j} - τ_{-e_j})h⟩ = 2 ∑_j ⟨v_j h_e, ∇_j f⟩`,

where `h_e` is the mean of `h` over the endpoints of the edge. The manuscript verifies this by
collecting the two endpoints of each edge, no vertex term remaining because `f` vanishes on the
boundary. Here it is the summation by parts of `sum_grad_mul_eq` applied to the edge field
`v_j h_e`, whose adjoint divergence is a centred difference: the invariance of `v_j` in its own
direction turns the two endpoint means into one.

## Main results

* `OrientedLines.Discrete.adjDivFull_edgeMeanFull`: the adjoint divergence of `v_j h_e` is
  `-½ ∑_j v_j [h(x+e_j) - h(x-e_j)]`.
* `OrientedLines.Discrete.sum_edgeMeanFull_mul_grad`: the identity itself.
-/

@[expose] public section

namespace OrientedLines.Discrete

variable {d : ℕ}

/-- The mean of a function over the two endpoints of an edge, the manuscript's `h_e`. -/
noncomputable def edgeMeanFull (h : Site d → ℝ) (x : Site d) (i : Fin d) : ℝ :=
  (h x + h (x + unit i)) / 2

theorem edgeMeanFull_sub (h : Site d → ℝ) (x : Site d) (i : Fin d) :
    edgeMeanFull h (x - unit i) i = (h (x - unit i) + h x) / 2 := by
  rw [edgeMeanFull, show x - unit i + unit i = x from by abel]

/-- The adjoint divergence of the edge field `v_j h_e` is a centred difference: the drift being
invariant in its own direction, the two endpoint means share their middle value. -/
theorem adjDivFull_edgeMeanFull (v : Site d → Fin d → ℝ)
    (hv : ∀ y i, v (y + unit i) i = v y i) (h : Site d → ℝ) (x : Site d) :
    adjDivFull (fun y i => v y i * edgeMeanFull h y i) x
      = -(1/2) * ∑ i, v x i * (h (x + unit i) - h (x - unit i)) := by
  rw [adjDivFull, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hback : v (x - unit i) i = v x i := by
    have hvi := hv (x - unit i) i
    rw [show x - unit i + unit i = x from by abel] at hvi
    exact hvi.symm
  rw [hback, edgeMeanFull_sub, edgeMeanFull]
  ring

/-- **The transport identity of Proposition `orig`**: against a test function of finite support,
the vertex pairing with the centred difference of `h` is the edge pairing of `v_j h_e` with the
gradient of the test function. -/
theorem sum_edgeMeanFull_mul_grad (v : Site d → Fin d → ℝ)
    (hv : ∀ y i, v (y + unit i) i = v y i) (h f : Site d → ℝ) (s : Finset (Site d))
    (hs : ∀ y, f y ≠ 0 → y ∈ s) :
    (2 * ∑ x ∈ streamBase s, ∑ i, grad f x i * (v x i * edgeMeanFull h x i))
      = -∑ x ∈ s, f x * ∑ i, v x i * (h (x + unit i) - h (x - unit i)) := by
  rw [sum_grad_mul_eq f (fun y i => v y i * edgeMeanFull h y i) s hs, Finset.mul_sum,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [adjDivFull_edgeMeanFull v hv h x]
  ring

end OrientedLines.Discrete
