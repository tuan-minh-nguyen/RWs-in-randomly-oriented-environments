module

public import OrientedLines.Discrete.StreamDivergence

/-!
# The symmetric and antisymmetric parts of `(qdef)`

Proposition 5.3 writes the bracket density of the corrected-coordinate martingale as

`q_R^p = ½ ∑_j [(1 + φ_j)F_j² + (1 - φ_j)F_j²∘τ_{-e_j}]`,

and its proof separates this into a symmetric and an antisymmetric part: *its asymmetric part
is `∇^*[-½(φ_jF_j²)_j]`, since `φ_j∘τ_{e_j} = φ_j`; its symmetric part is the associated vertex
function of `|F|²`.* Both halves of that sentence are proved here, as an identity on the full
lattice for an arbitrary field `F` and an arbitrary multiplier `φ` constant along its own
direction.

## Main results

* `OrientedLines.Discrete.bracketDensity`: the density `(qdef)`.
* `OrientedLines.Discrete.vertexAverage`: the vertex function associated with an edge field.
* `OrientedLines.Discrete.bracketDensity_eq`: the split of `(qdef)`.
-/

@[expose] public section

namespace OrientedLines.Discrete

open Finset

variable {d : ℕ}

/-- the bracket density `(qdef)`, for a multiplier `φ` and an edge field `F`. -/
noncomputable def bracketDensity (φ F : Site d → Fin d → ℝ) (x : Site d) : ℝ :=
  (∑ j, ((1 + φ x j) * F x j ^ 2 + (1 - φ x j) * F (x - unit j) j ^ 2)) / 2

/-- the vertex function associated with an edge field: the mean of its squares over the two
edges at the vertex in each direction. -/
noncomputable def vertexAverage (F : Site d → Fin d → ℝ) (x : Site d) : ℝ :=
  (∑ j, (F x j ^ 2 + F (x - unit j) j ^ 2)) / 2

/-- the current `-½(φ_jF_j²)_j` of the antisymmetric part. -/
noncomputable def bracketCurrent (φ F : Site d → Fin d → ℝ) (x : Site d) (j : Fin d) : ℝ :=
  -(φ x j * F x j ^ 2) / 2

/-- **the split of `(qdef)`**: the density is the vertex function associated with `|F|²` plus
the divergence of the current `-½(φ_jF_j²)_j`, as soon as the multiplier is constant along its
own direction. -/
theorem bracketDensity_eq (φ F : Site d → Fin d → ℝ)
    (hφ : ∀ (y : Site d) (j : Fin d), φ (y + unit j) j = φ y j) (x : Site d) :
    bracketDensity φ F x
      = vertexAverage F x + adjDivFull (bracketCurrent φ F) x := by
  have hshift : ∀ j : Fin d, φ (x - unit j) j = φ x j := by
    intro j
    have := hφ (x - unit j) j
    rw [sub_add_cancel] at this
    exact this.symm
  have key : ∀ j : Fin d,
      ((1 + φ x j) * F x j ^ 2 + (1 - φ x j) * F (x - unit j) j ^ 2) / 2
        = (F x j ^ 2 + F (x - unit j) j ^ 2) / 2
          + (bracketCurrent φ F (x - unit j) j - bracketCurrent φ F x j) := by
    intro j
    rw [bracketCurrent, bracketCurrent, hshift j]
    ring
  rw [bracketDensity, vertexAverage, adjDivFull, Finset.sum_div, Finset.sum_div,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => key j

end OrientedLines.Discrete
