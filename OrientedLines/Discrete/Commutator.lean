module

public import OrientedLines.Discrete.Box
public import OrientedLines.Analysis.LoomisWhitney

/-!
# The curl identity and the face sums of `(comm)`

The display `(comm)` of Section 5.2 rewrites the pairing `⟨η_e F, κ_U F⟩_U` of a gradient
against the stream as a sum over faces, and the rewriting rests on one identity: for a
gradient `F = ∇z` the second differences commute,

`∇_j F_i = ∇_i F_j`,

which the manuscript calls the curl identity. The bounds the manuscript then reads off the
face sum,

`‖V(F)‖_U ≤ C K_* ‖z‖_∞ ‖∇z‖_U`,  `|⟨η_e F, κ_U F⟩_U| ≤ C K_* ‖∇η‖_∞ ‖F‖²_U`,

are Cauchy–Schwarz over the faces, with the plaquette coefficients `K_*` and the test function
taken in the supremum norm. This file proves the identity and those two shapes of bound.

## Main results

* `OrientedLines.Discrete.grad_grad_eq`: the second difference of `z` across a face.
* `OrientedLines.Discrete.grad_grad_comm`: the curl identity `∇_j∇_i z = ∇_i∇_j z`.
* `OrientedLines.Discrete.abs_sum_mul_mul_le`: the face sum against two fields.
* `OrientedLines.Discrete.abs_sum_mul_mul_mul_le`: the face sum with a bounded multiplier as well.
-/

@[expose] public section

namespace OrientedLines.Discrete

open Finset

variable {d : ℕ}

/-! ### The curl identity -/

/-- the second difference of `z` across the face `(x, i, j)`. -/
theorem grad_grad_eq (z : Site d → ℝ) (x : Site d) (i j : Fin d) :
    grad (fun y => grad z y i) x j
      = z (x + unit i + unit j) - z (x + unit i) - z (x + unit j) + z x := by
  simp only [grad]
  rw [show x + unit j + unit i = x + unit i + unit j from by abel]
  ring

/-- **the curl identity**: the second differences of a function commute, which is what makes
`F = ∇z` satisfy `∇_jF_i = ∇_iF_j` in `(comm)`. -/
theorem grad_grad_comm (z : Site d → ℝ) (x : Site d) (i j : Fin d) :
    grad (fun y => grad z y i) x j = grad (fun y => grad z y j) x i := by
  rw [grad_grad_eq, grad_grad_eq, show x + unit j + unit i = x + unit i + unit j from by abel]
  ring

/-! ### The face sums -/

/-- **Cauchy–Schwarz over the faces**: a sum against two fields, with the plaquette
coefficients bounded by `K` in the supremum norm. -/
theorem abs_sum_mul_mul_le {ι : Type*} (s : Finset ι) (c u v : ι → ℝ) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ f ∈ s, |c f| ≤ K) :
    |∑ f ∈ s, c f * (u f * v f)|
      ≤ K * (Real.sqrt (∑ f ∈ s, u f ^ 2) * Real.sqrt (∑ f ∈ s, v f ^ 2)) := by
  have hstep : |∑ f ∈ s, c f * (u f * v f)| ≤ ∑ f ∈ s, K * (|u f| * |v f|) := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun f hf => ?_)
    rw [abs_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hK f hf) (by positivity)
  refine hstep.trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hK0
  have hcs := _root_.OrientedLines.sum_mul_le_sqrt_mul_sqrt s (fun f => |u f|) (fun f => |v f|)
    (fun f _ => abs_nonneg _) (fun f _ => abs_nonneg _)
  simpa only [sq_abs] using hcs

/-- **the face sum with a bounded multiplier**: the test function enters in the supremum norm,
which is the shape of `|⟨η_eF, κ_UF⟩_U| ≤ CK_*‖∇η‖_∞‖F‖²_U`. -/
theorem abs_sum_mul_mul_mul_le {ι : Type*} (s : Finset ι) (c m u v : ι → ℝ) {K N : ℝ}
    (hK0 : 0 ≤ K) (hN0 : 0 ≤ N) (hK : ∀ f ∈ s, |c f| ≤ K) (hN : ∀ f ∈ s, |m f| ≤ N) :
    |∑ f ∈ s, c f * m f * (u f * v f)|
      ≤ K * N * (Real.sqrt (∑ f ∈ s, u f ^ 2) * Real.sqrt (∑ f ∈ s, v f ^ 2)) := by
  have hcm : ∀ f ∈ s, |c f * m f| ≤ K * N := fun f hf => by
    rw [abs_mul]
    exact mul_le_mul (hK f hf) (hN f hf) (abs_nonneg _) hK0
  simpa only [mul_assoc] using
    abs_sum_mul_mul_le s (fun f => c f * m f) u v (mul_nonneg hK0 hN0) hcm

end OrientedLines.Discrete
