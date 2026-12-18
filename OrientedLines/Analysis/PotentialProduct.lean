module

public import OrientedLines.Analysis.MinkowskiEnvironment

/-!
# The display `(potprod)` from `(pot)`

Lemma 4.3 first bounds the minimizing potentials,

`E‖u(c)/R‖² ≤ C(s̄⁻¹ + δ_R/ν)|c|²`,  `E‖∇ψ(c)‖² ≤ Cν⁻¹(1 + δ_R)|c|²`,

and then states that for every deterministic spatial operator `B` of norm at most one,

`|E⟨u(c)/R, B∇ψ(d)⟩| ≤ C√((s̄⁻¹ + δ_R/ν)ν⁻¹(1 + δ_R))|c||d| ≤ C[(νs̄)^{-1/2} + √δ_R/ν]|c||d|`,

by Cauchy–Schwarz. Both steps of that deduction are proved here. The first is Cauchy–Schwarz
in `L²` of the environment, where a contraction may be inserted on one side without cost. The
second is the elementary simplification of the square root when `δ_R ≤ 1`.

## Main results

* `OrientedLines.Analysis.abs_inner_le_sqrt_mul_sqrt`: Cauchy–Schwarz in `L²`.
* `OrientedLines.Analysis.abs_inner_comp_le`: with a contraction on one side.
* `OrientedLines.Analysis.sqrt_add_le`: subadditivity of the square root.
* `OrientedLines.Analysis.sqrt_potprod_le`: the second inequality of `(potprod)`.
-/

@[expose] public section

namespace OrientedLines.Analysis

open MeasureTheory RealInnerProductSpace

section Inner

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Cauchy–Schwarz in `L²` of the environment**: the pairing of two fields is at most the
product of the square roots of any bounds on their mean squares. -/
theorem abs_inner_le_sqrt_mul_sqrt {A B : ℝ} (a b : Ω →₂[μ] H)
    (ha : ‖a‖ ^ 2 ≤ A) (hb : ‖b‖ ^ 2 ≤ B) :
    |⟪a, b⟫| ≤ Real.sqrt A * Real.sqrt B := by
  refine (abs_real_inner_le_norm a b).trans (mul_le_mul ?_ ?_ (norm_nonneg _) (Real.sqrt_nonneg _))
  · rw [← Real.sqrt_sq (norm_nonneg a)]
    exact Real.sqrt_le_sqrt ha
  · rw [← Real.sqrt_sq (norm_nonneg b)]
    exact Real.sqrt_le_sqrt hb

/-- **the first inequality of `(potprod)`**: a deterministic operator of norm at most one may
be inserted on one side of the pairing without changing the bound. -/
theorem abs_inner_comp_le {A B : ℝ} (a b : Ω →₂[μ] H)
    (T : (Ω →₂[μ] H) →L[ℝ] (Ω →₂[μ] H)) (hT : ‖T‖ ≤ 1)
    (ha : ‖a‖ ^ 2 ≤ A) (hb : ‖b‖ ^ 2 ≤ B) :
    |⟪a, T b⟫| ≤ Real.sqrt A * Real.sqrt B := by
  refine abs_inner_le_sqrt_mul_sqrt a (T b) ha ?_
  have h : ‖T b‖ ≤ ‖b‖ := by
    refine (T.le_opNorm b).trans ?_
    exact mul_le_of_le_one_left (norm_nonneg b) hT
  calc ‖T b‖ ^ 2 ≤ ‖b‖ ^ 2 := by gcongr
    _ ≤ B := hb

end Inner

/-! ### The elementary simplification -/

/-- the square root is subadditive. -/
theorem sqrt_add_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    Real.sqrt (x + y) ≤ Real.sqrt x + Real.sqrt y := by
  rw [show Real.sqrt x + Real.sqrt y
      = Real.sqrt ((Real.sqrt x + Real.sqrt y) ^ 2) from
    (Real.sqrt_sq (by positivity)).symm]
  refine Real.sqrt_le_sqrt ?_
  nlinarith [Real.sq_sqrt hx, Real.sq_sqrt hy, Real.sqrt_nonneg x, Real.sqrt_nonneg y,
    mul_nonneg (Real.sqrt_nonneg x) (Real.sqrt_nonneg y)]

/-- **the second inequality of `(potprod)`**: for `δ_R ≤ 1` the product under the root splits
into the two stated terms, with the constant `√2`. -/
theorem sqrt_potprod_le {sbar nu delta : ℝ} (hs : 0 < sbar) (hn : 0 < nu)
    (hd0 : 0 ≤ delta) (hd : delta ≤ 1) :
    Real.sqrt ((sbar⁻¹ + delta / nu) * (nu⁻¹ * (1 + delta)))
      ≤ Real.sqrt 2 * ((Real.sqrt (nu * sbar))⁻¹ + Real.sqrt delta / nu) := by
  have hfirst : (sbar⁻¹ + delta / nu) * (nu⁻¹ * (1 + delta))
      ≤ 2 / (nu * sbar) + 2 * delta / nu ^ 2 := by
    have hnn : 0 ≤ sbar⁻¹ + delta / nu := by positivity
    have hstep : (sbar⁻¹ + delta / nu) * (nu⁻¹ * (1 + delta))
        ≤ (sbar⁻¹ + delta / nu) * (nu⁻¹ * 2) := by
      refine mul_le_mul_of_nonneg_left ?_ hnn
      have : (0:ℝ) < nu⁻¹ := by positivity
      nlinarith
    refine hstep.trans (le_of_eq ?_)
    field_simp
  refine (Real.sqrt_le_sqrt hfirst).trans ?_
  refine (sqrt_add_le (by positivity) (by positivity)).trans (le_of_eq ?_)
  have hd2 : Real.sqrt (delta / nu ^ 2) = Real.sqrt delta / nu := by
    rw [Real.sqrt_div hd0, Real.sqrt_sq hn.le]
  rw [show (2:ℝ) / (nu * sbar) = 2 * (nu * sbar)⁻¹ from by field_simp,
    show 2 * delta / nu ^ 2 = 2 * (delta / nu ^ 2) from by ring,
    Real.sqrt_mul (by norm_num), Real.sqrt_mul (by norm_num),
    Real.sqrt_inv, hd2]
  ring

end OrientedLines.Analysis
