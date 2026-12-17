module

public import OrientedLines.Discrete.Stream

/-!
# The plaquette expansion of the stream form on gradients

The verification of the divergence-form representation `(divform)` of the generator begins
with an algebraic expansion: on two gradients, the cross term of the stream form `(stream)`
is a difference of products of corner differences of the plaquette. That expansion is proved
here; it holds for arbitrary vertex functions and needs no cell, no stationarity and no
condition on the plaquette coefficients.

## Main results

* `OrientedLines.Discrete.two_face_cross_grad`: the expansion itself.
* `OrientedLines.Discrete.Box.streamForm_grad`: the stream form of a cell on two gradients.
-/

@[expose] public section

open Finset

namespace OrientedLines.Discrete

variable {d : ℕ}

/-- **the plaquette expansion preceding `(divform)`**: on two gradients, the cross term of
the stream form is the difference of the two corner products of the manuscript. -/
theorem two_face_cross_grad (u h : Site d → ℝ) (x : Site d) (i j : Fin d) :
    2 * (faceA (grad u) x i j * faceB (grad h) x i j
        - faceB (grad u) x i j * faceA (grad h) x i j)
      = (u (x + unit i) - u (x + unit j)) * (h (x + unit i + unit j) - h x)
        - (u (x + unit i + unit j) - u x) * (h (x + unit i) - h (x + unit j)) := by
  have hcomm : x + unit j + unit i = x + unit i + unit j := by
    rw [add_assoc, add_assoc, add_comm (unit j) (unit i)]
  simp only [faceA, faceB, grad, hcomm]
  ring

namespace Box

variable (U : Box d)

/-- **the stream form of a cell on two gradients**, with the plaquette expansion carried
out. -/
theorem streamForm_grad (κ : Site d → Fin d → Fin d → ℝ) (u h : Site d → ℝ) :
    U.streamForm κ (grad u) (grad h)
      = (∑ p ∈ U.plaquettes, U.plaquetteWeight p.1 p.2.1 p.2.2 * κ p.1 p.2.1 p.2.2 *
          ((u (p.1 + unit p.2.1) - u (p.1 + unit p.2.2))
              * (h (p.1 + unit p.2.1 + unit p.2.2) - h p.1)
            - (u (p.1 + unit p.2.1 + unit p.2.2) - u p.1)
              * (h (p.1 + unit p.2.1) - h (p.1 + unit p.2.2))) / 2) / U.volume := by
  unfold streamForm
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← two_face_cross_grad u h p.1 p.2.1 p.2.2]
  ring

end Box

end OrientedLines.Discrete
