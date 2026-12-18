module

public import Mathlib.MeasureTheory.Function.L2Space
public import OrientedLines.Analysis.DyadicSums

/-!
# Minkowski's inequality over the bands of `(bdry)`

The display `(bdry)` of the manuscript has two halves. The first is a pointwise estimate
summed over a band, which gives `E‖V_ρ - j_ρ‖²_{D_R} ≤ C(ρ/R)σ_ρ²` for a single band `ρ`.
The second,

`(E‖Π_{D_R} ∑_{ρ ≤ R} V_ρ‖²)^{1/2} ≤ C ∑_{ρ ≤ R} √(ρ/R) σ_ρ`,

is, in the manuscript's words, Minkowski's inequality over the dyadic scales `ρ`, and no
independence between the annuli is used. That deduction is what this file proves: in the
space `L²(Ω; H)`, whose norm is exactly the root mean square `(E‖·‖²)^{1/2}`, the triangle
inequality for a finite sum turns band-by-band bounds into a bound on their sum.

Combined with `OrientedLines.Analysis.sum_sqrt_ratio_le`, which bounds `∑_{ρ ≤ R} √(ρ/R)`
over the dyadic scales by `2 + √2`, this gives the uniform form of the second half for a
common band constant.

## Main results

* `OrientedLines.Analysis.norm_sum_le_of_norm_le`: the triangle inequality in the form used.
* `OrientedLines.Analysis.l2_norm_sum_le`: the same in `L²(Ω; H)`, where the norm is the root
  mean square.
* `OrientedLines.Analysis.bdry_sum_le`: the second half of `(bdry)` from the first.
* `OrientedLines.Analysis.bdry_sum_le_uniform`: its uniform form over the dyadic bands.
-/

@[expose] public section

namespace OrientedLines.Analysis

open Finset MeasureTheory

/-! ### The triangle inequality in the form the proof uses -/

/-- **Minkowski over a finite family**: a sum of vectors is no longer than the sum of any
bounds on them. -/
theorem norm_sum_le_of_norm_le {ι E : Type*} [NormedAddCommGroup E] (s : Finset ι)
    (V : ι → E) (σ : ι → ℝ) (h : ∀ i ∈ s, ‖V i‖ ≤ σ i) :
    ‖∑ i ∈ s, V i‖ ≤ ∑ i ∈ s, σ i :=
  le_trans (norm_sum_le _ _) (Finset.sum_le_sum h)

section L2

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- the norm of `L²(Ω; H)` is the root mean square, which is the quantity `(E‖·‖²)^{1/2}`
appearing on the left of `(bdry)`. -/
theorem l2_norm_sq_eq_integral (f : Ω →₂[μ] H) :
    ‖f‖ ^ 2 = ∫ ω, ‖f ω‖ ^ 2 ∂μ := by
  rw [← real_inner_self_eq_norm_sq, L2.inner_def]
  simp

omit [InnerProductSpace ℝ H] in
/-- **Minkowski in the environment**: the root mean square of a sum of fields is at most the
sum of their root mean squares. -/
theorem l2_norm_sum_le {ι : Type*} (s : Finset ι) (V : ι → Ω →₂[μ] H) (σ : ι → ℝ)
    (h : ∀ i ∈ s, ‖V i‖ ≤ σ i) :
    ‖∑ i ∈ s, V i‖ ≤ ∑ i ∈ s, σ i :=
  norm_sum_le_of_norm_le s V σ h

omit [InnerProductSpace ℝ H] in
/-- **the second half of `(bdry)` from the first**: band bounds of the shape
`‖V_ρ‖ ≤ C √(ρ/R) σ_ρ` sum to `‖∑_ρ V_ρ‖ ≤ C ∑_ρ √(ρ/R) σ_ρ`. -/
theorem bdry_sum_le {ι : Type*} (s : Finset ι) (V : ι → Ω →₂[μ] H) (ρ σ : ι → ℝ) {R C : ℝ}
    (h : ∀ i ∈ s, ‖V i‖ ≤ C * (Real.sqrt (ρ i / R) * σ i)) :
    ‖∑ i ∈ s, V i‖ ≤ C * ∑ i ∈ s, Real.sqrt (ρ i / R) * σ i := by
  rw [Finset.mul_sum]
  exact norm_sum_le_of_norm_le s V _ h

omit [InnerProductSpace ℝ H] in
/-- **the uniform form**: over the dyadic bands `ρ = R/2^k` with a common band constant,
the bound of `(bdry)` is `C σ (2 + √2)`, uniformly in the number of bands. -/
theorem bdry_sum_le_uniform (n : ℕ) (V : ℕ → Ω →₂[μ] H) {R C σ : ℝ} (hR : 0 < R)
    (hC : 0 ≤ C) (hσ : 0 ≤ σ) (h : ∀ k ∈ range n, ‖V k‖ ≤ C * Real.sqrt ((R / 2 ^ k) / R) * σ) :
    ‖∑ k ∈ range n, V k‖ ≤ C * σ * (2 + Real.sqrt 2) := by
  have hstep : ‖∑ k ∈ range n, V k‖
      ≤ ∑ k ∈ range n, C * Real.sqrt ((R / 2 ^ k) / R) * σ :=
    norm_sum_le_of_norm_le _ V _ h
  have hsum : ∑ k ∈ range n, C * Real.sqrt ((R / 2 ^ k) / R) * σ
      = C * σ * ∑ k ∈ range n, Real.sqrt ((R / 2 ^ k) / R) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [hsum] at hstep
  refine hstep.trans ?_
  exact mul_le_mul_of_nonneg_left (sum_sqrt_ratio_le hR n) (mul_nonneg hC hσ)

end L2

end OrientedLines.Analysis
