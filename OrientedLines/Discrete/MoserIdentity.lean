module

public import OrientedLines.Analysis.MoserConvexity

/-!
# The Moser identity for a stationary jump generator

Step 2 of Proposition 5.1 tests the equation with `Φ'(f)`. The manuscript records the exact
identity that stationarity gives: for rates `c` whose weighted column sums vanish,

`-∑ₓ m(x) Φ'(f(x)) Lf(x) = ∑_{x,y} m(x) c(x,y) [Φ(f(y)) - Φ(f(x)) - Φ'(f(x))(f(y) - f(x))]`

for every function `Φ` and every `Φ'`, since the part of the right side carrying
`Φ(f(y)) - Φ(f(x))` sums to zero. This module proves that identity for an arbitrary pair of
functions on the line, and then couples it to the convexity inequalities of
`OrientedLines.Analysis.MoserConvexity`: when the rates are nonnegative, testing with `Φ'(f)`
controls, from both sides, the Dirichlet form of `Ψ(f)`.

The rates are not assumed nonnegative in the identity itself, because the manuscript applies
the same algebra to the difference `L^R - L` of two generators, whose individual rates may have
either sign.

## Main results

* `OrientedLines.neg_sum_mul_jumpGenerator`: the identity.
* `OrientedLines.dirichletPsi_le`: `∑ m c |Ψ(f(y)) - Ψ(f(x))|² ≤ 1024k · (-⟨Φ'(f), Lf⟩)`.
* `OrientedLines.le_dirichletPsi`: `-⟨Φ'(f), Lf⟩ ≤ 8k³ · ∑ m c |Ψ(f(y)) - Ψ(f(x))|²`.
-/

@[expose] public section

namespace OrientedLines

variable {V : Type*} [Fintype V]

/-- the generator attached to the jump rates `c`. -/
noncomputable def jumpGenerator (c : V → V → ℝ) (f : V → ℝ) (x : V) : ℝ :=
  ∑ y, c x y * (f y - f x)

/-- the weighted column sums of the rates vanish: `∑ₓ m(x) c(x,y) = m(y) ∑ₓ c(y,x)`. This is
stationarity of `m` when the rates are nonnegative. -/
def IsStationaryRate (m : V → ℝ) (c : V → V → ℝ) : Prop :=
  ∀ y, ∑ x, m x * c x y = m y * ∑ x, c y x

/-- the Dirichlet form of `g` for the weights `m` and the rates `c`. -/
noncomputable def jumpDirichlet (m : V → ℝ) (c : V → V → ℝ) (g : V → ℝ) : ℝ :=
  ∑ x, ∑ y, m x * c x y * (g y - g x) ^ 2

/-- a function of `f` whose increments the rates see telescopes away. -/
theorem sum_sum_mul_sub_eq_zero {m : V → ℝ} {c : V → V → ℝ} (hm : IsStationaryRate m c)
    (F : ℝ → ℝ) (f : V → ℝ) :
    ∑ x, ∑ y, m x * c x y * (F (f y) - F (f x)) = 0 := by
  have hsplit : ∀ x : V, ∑ y, m x * c x y * (F (f y) - F (f x))
      = (∑ y, m x * c x y * F (f y)) - m x * F (f x) * ∑ y, c x y := by
    intro x
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring
  simp only [hsplit]
  rw [Finset.sum_sub_distrib, Finset.sum_comm]
  have hleft : ∑ y, ∑ x, m x * c x y * F (f y) = ∑ y, m y * F (f y) * ∑ x, c y x := by
    refine Finset.sum_congr rfl fun y _ => ?_
    have : ∑ x, m x * c x y * F (f y) = (∑ x, m x * c x y) * F (f y) := by
      rw [Finset.sum_mul]
    rw [this, hm y]
    ring
  rw [hleft]
  simp

/-- **the Moser identity**: testing the generator with `Φ'(f)` collects the second-order Taylor
errors of `Φ` along the edges. -/
theorem neg_sum_mul_jumpGenerator {m : V → ℝ} {c : V → V → ℝ} (hm : IsStationaryRate m c)
    (F F' : ℝ → ℝ) (f : V → ℝ) :
    -∑ x, m x * F' (f x) * jumpGenerator c f x
      = ∑ x, ∑ y, m x * c x y * (F (f y) - F (f x) - F' (f x) * (f y - f x)) := by
  have hzero := sum_sum_mul_sub_eq_zero hm F f
  have hsplit : ∀ x : V, ∑ y, m x * c x y * (F (f y) - F (f x) - F' (f x) * (f y - f x))
      = (∑ y, m x * c x y * (F (f y) - F (f x)))
        - m x * F' (f x) * jumpGenerator c f x := by
    intro x
    rw [jumpGenerator, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun y _ => by ring
  simp only [hsplit]
  rw [Finset.sum_sub_distrib, hzero]
  ring

/-- the Dirichlet form of `Ψ(f)` is controlled by testing with `Φ'(f)`. -/
theorem dirichletPsi_le {a : ℝ} (ha : a ≠ 0) {k : ℝ} (hk : 2 ≤ k) {m : V → ℝ} {c : V → V → ℝ}
    (hm : IsStationaryRate m c) (hmc : ∀ x y, 0 ≤ m x * c x y) (f : V → ℝ) :
    jumpDirichlet m c (fun x => moserPsi k a (f x))
      ≤ 1024 * k * -∑ x, m x * moserPhi' k a (f x) * jumpGenerator c f x := by
  rw [neg_sum_mul_jumpGenerator hm (moserPhi k a) (moserPhi' k a) f, jumpDirichlet,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have h := moserTaylor_ge ha hk (f x) (f y)
  calc m x * c x y * (moserPsi k a (f y) - moserPsi k a (f x)) ^ 2
      ≤ m x * c x y * (1024 * k
          * (moserPhi k a (f y) - moserPhi k a (f x)
            - moserPhi' k a (f x) * (f y - f x))) := mul_le_mul_of_nonneg_left h (hmc x y)
    _ = 1024 * k * (m x * c x y * (moserPhi k a (f y) - moserPhi k a (f x)
          - moserPhi' k a (f x) * (f y - f x))) := by ring

/-- testing with `Φ'(f)` is controlled by the Dirichlet form of `Ψ(f)`. -/
theorem le_dirichletPsi {a : ℝ} (ha : a ≠ 0) {k : ℝ} (hk : 2 ≤ k) {m : V → ℝ} {c : V → V → ℝ}
    (hm : IsStationaryRate m c) (hmc : ∀ x y, 0 ≤ m x * c x y) (f : V → ℝ) :
    (-∑ x, m x * moserPhi' k a (f x) * jumpGenerator c f x)
      ≤ 8 * k ^ 3 * jumpDirichlet m c (fun x => moserPsi k a (f x)) := by
  rw [neg_sum_mul_jumpGenerator hm (moserPhi k a) (moserPhi' k a) f, jumpDirichlet,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have h := moserTaylor_le ha hk (f x) (f y)
  calc m x * c x y * (moserPhi k a (f y) - moserPhi k a (f x)
          - moserPhi' k a (f x) * (f y - f x))
      ≤ m x * c x y * (8 * k ^ 3
          * (moserPsi k a (f y) - moserPsi k a (f x)) ^ 2) := mul_le_mul_of_nonneg_left h (hmc x y)
    _ = 8 * k ^ 3 * (m x * c x y * (moserPsi k a (f y) - moserPsi k a (f x)) ^ 2) := by ring

end OrientedLines
