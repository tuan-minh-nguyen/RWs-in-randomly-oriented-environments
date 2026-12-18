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
* `OrientedLines.dirichletWpow_le`: the form of `W(f)^{k/2}` is at most `k²/4` times that of
  `Ψ(f)`.
* `OrientedLines.dirichletPsi_le_of_small`: the absorption step, for a perturbation of the
  rates whose size is `ε` times the symmetric edge weight.
* `OrientedLines.sq_sum_abs_moserPhi'_sub_le`: the edge sum of the first difference inequality,
  with Cauchy–Schwarz and the sum of the endpoint maxima.
* `OrientedLines.le_of_sq_div_le`: the Young step that turns the tested inequality into a
  bound for the Dirichlet form.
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

/-- the Dirichlet form of `W(f)^{k/2}` is at most `k²/4` times that of `Ψ(f)`: the second
difference inequality, summed over the edges. -/
theorem dirichletWpow_le {a : ℝ} (ha : a ≠ 0) {k : ℝ} (hk : 2 ≤ k) {m : V → ℝ} {c : V → V → ℝ}
    (hmc : ∀ x y, 0 ≤ m x * c x y) (f : V → ℝ) :
    jumpDirichlet m c (fun x => moserW a (f x) ^ (k / 2))
      ≤ k ^ 2 / 4 * jumpDirichlet m c (fun x => moserPsi k a (f x)) := by
  rw [jumpDirichlet, jumpDirichlet, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have h := abs_moserWpow_sub_le ha hk (f x) (f y)
  have hsq : (moserW a (f y) ^ (k / 2) - moserW a (f x) ^ (k / 2)) ^ 2
      ≤ k ^ 2 / 4 * (moserPsi k a (f y) - moserPsi k a (f x)) ^ 2 := by
    have h1 := abs_nonneg (moserW a (f y) ^ (k / 2) - moserW a (f x) ^ (k / 2))
    have h2 : (0:ℝ) ≤ k / 2 * |moserPsi k a (f y) - moserPsi k a (f x)| :=
      mul_nonneg (by linarith) (abs_nonneg _)
    have h3 := mul_self_le_mul_self h1 h
    rw [abs_mul_abs_self] at h3
    nlinarith [h3, sq_abs (moserPsi k a (f y) - moserPsi k a (f x))]
  calc m x * c x y * (moserW a (f y) ^ (k / 2) - moserW a (f x) ^ (k / 2)) ^ 2
      ≤ m x * c x y * (k ^ 2 / 4 * (moserPsi k a (f y) - moserPsi k a (f x)) ^ 2) :=
        mul_le_mul_of_nonneg_left hsq (hmc x y)
    _ = k ^ 2 / 4 * (m x * c x y * (moserPsi k a (f y) - moserPsi k a (f x)) ^ 2) := by ring

/-- the Dirichlet form in terms of the symmetric edge weight `w(e) = m(x)c(x,y) + m(y)c(y,x)`
of the manuscript. -/
theorem jumpDirichlet_eq_half {m : V → ℝ} {c w : V → V → ℝ}
    (hw : ∀ x y, m x * c x y + m y * c y x = w x y) (g : V → ℝ) :
    jumpDirichlet m c g = 1 / 2 * ∑ x, ∑ y, w x y * (g y - g x) ^ 2 := by
  have hswap : ∑ x, ∑ y, m y * c y x * (g y - g x) ^ 2
      = ∑ x, ∑ y, m x * c x y * (g y - g x) ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by ring
  have hadd : ∑ x, ∑ y, w x y * (g y - g x) ^ 2
      = (∑ x, ∑ y, m x * c x y * (g y - g x) ^ 2)
        + ∑ x, ∑ y, m y * c y x * (g y - g x) ^ 2 := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun y _ => by rw [← hw x y]; ring
  rw [jumpDirichlet, hadd, hswap]
  ring

/-- **the perturbing generator**: rates whose size is `ε` times a symmetric weight move the
test `⟨Φ'(f), Lf⟩` by at most `8k³ ε` times the corresponding form of `Ψ(f)`. The rates are
not assumed nonnegative, as the manuscript applies this to a difference of two generators. -/
theorem abs_sum_mul_jumpGenerator_le {a : ℝ} (ha : a ≠ 0) {k : ℝ} (hk : 2 ≤ k) {m : V → ℝ}
    {c w : V → V → ℝ} {ε : ℝ} (hm : IsStationaryRate m c)
    (hb : ∀ x y, |m x * c x y| ≤ ε * w x y) (f : V → ℝ) :
    |∑ x, m x * moserPhi' k a (f x) * jumpGenerator c f x|
      ≤ 8 * k ^ 3 * ε
        * ∑ x, ∑ y, w x y * (moserPsi k a (f y) - moserPsi k a (f x)) ^ 2 := by
  have hid := neg_sum_mul_jumpGenerator hm (moserPhi k a) (moserPhi' k a) f
  rw [← abs_neg, hid, Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun x _ => ?_)
  rw [Finset.mul_sum]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum fun y _ => ?_)
  have hD := moserTaylor_nonneg' ha hk (f x) (f y)
  have hDle := moserTaylor_le ha hk (f x) (f y)
  rw [abs_mul, abs_of_nonneg hD]
  calc |m x * c x y| * (moserPhi k a (f y) - moserPhi k a (f x)
        - moserPhi' k a (f x) * (f y - f x))
      ≤ (ε * w x y) * (8 * k ^ 3 * (moserPsi k a (f y) - moserPsi k a (f x)) ^ 2) :=
        mul_le_mul (hb x y) hDle hD (le_trans (abs_nonneg _) (hb x y))
    _ = 8 * k ^ 3 * ε * (w x y * (moserPsi k a (f y) - moserPsi k a (f x)) ^ 2) := by ring

/-- **the absorption step of the Moser iteration**: when the perturbing rates are small enough,
half of the lower bound survives. -/
theorem dirichletPsi_le_of_small {a : ℝ} (ha : a ≠ 0) {k : ℝ} (hk : 2 ≤ k) {m : V → ℝ}
    {c c' w : V → V → ℝ} {ε : ℝ} (hm : IsStationaryRate m c) (hm' : IsStationaryRate m c')
    (hmc : ∀ x y, 0 ≤ m x * c x y) (hwdef : ∀ x y, m x * c x y + m y * c y x = w x y)
    (hb : ∀ x y, |m x * c' x y| ≤ ε * w x y) (hsmall : 32768 * k ^ 4 * ε ≤ 1) (f : V → ℝ) :
    jumpDirichlet m c (fun x => moserPsi k a (f x))
      ≤ 2048 * k * -∑ x, m x * moserPhi' k a (f x)
          * (jumpGenerator c f x + jumpGenerator c' f x) := by
  have hk0 : (0:ℝ) < k := by linarith
  have hE := dirichletPsi_le ha hk hm hmc f
  have hpert := abs_sum_mul_jumpGenerator_le ha hk hm' hb f
  have hhalf := jumpDirichlet_eq_half hwdef (fun x => moserPsi k a (f x))
  have hsum : ∑ x, m x * moserPhi' k a (f x) * (jumpGenerator c f x + jumpGenerator c' f x)
      = (∑ x, m x * moserPhi' k a (f x) * jumpGenerator c f x)
        + ∑ x, m x * moserPhi' k a (f x) * jumpGenerator c' f x := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by ring
  have hEnn : 0 ≤ jumpDirichlet m c (fun x => moserPsi k a (f x)) := by
    refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => ?_
    exact mul_nonneg (hmc x y) (sq_nonneg _)
  have hbound : |∑ x, m x * moserPhi' k a (f x) * jumpGenerator c' f x|
      ≤ 16 * k ^ 3 * ε * jumpDirichlet m c (fun x => moserPsi k a (f x)) := by
    rw [hhalf]
    linarith [hpert]
  have hkey : 1024 * k * (16 * k ^ 3 * ε
      * jumpDirichlet m c (fun x => moserPsi k a (f x)))
      ≤ 1 / 2 * jumpDirichlet m c (fun x => moserPsi k a (f x)) := by
    have h1 : 32768 * k ^ 4 * ε * jumpDirichlet m c (fun x => moserPsi k a (f x))
        ≤ 1 * jumpDirichlet m c (fun x => moserPsi k a (f x)) :=
      mul_le_mul_of_nonneg_right hsmall hEnn
    nlinarith [h1]
  have hS' : (∑ x, m x * moserPhi' k a (f x) * jumpGenerator c' f x)
      ≤ 16 * k ^ 3 * ε * jumpDirichlet m c (fun x => moserPsi k a (f x)) :=
    le_of_abs_le hbound
  have hmulS' : 1024 * k * (∑ x, m x * moserPhi' k a (f x) * jumpGenerator c' f x)
      ≤ 1024 * k * (16 * k ^ 3 * ε * jumpDirichlet m c (fun x => moserPsi k a (f x))) :=
    mul_le_mul_of_nonneg_left hS' (by linarith)
  rw [hsum]
  linarith [hE, hkey, hmulS']

theorem sum_prod_eq (F : V → V → ℝ) : ∑ p : V × V, F p.1 p.2 = ∑ x, ∑ y, F x y := by
  rw [← Finset.univ_product_univ, Finset.sum_product]

theorem max_rpow_le_add {u v q : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    max u v ^ q ≤ u ^ q + v ^ q := by
  rcases le_total u v with h | h
  · rw [max_eq_right h]
    have : (0:ℝ) ≤ u ^ q := Real.rpow_nonneg hu q
    linarith
  · rw [max_eq_left h]
    have : (0:ℝ) ≤ v ^ q := Real.rpow_nonneg hv q
    linarith

/-- **the edge sum of the first difference inequality**, with Cauchy–Schwarz: this is the
manuscript's `∑_e w(e)|∇Φ'(f)(e)| ≤ C k² ⟨W(f)^{k-2}⟩^{1/2} ‖∇Ψ(f)‖₂`, in squared form, with
the sum of the endpoint maxima written out. -/
theorem sq_sum_abs_moserPhi'_sub_le {a : ℝ} (ha : a ≠ 0) {k : ℝ} (hk : 2 ≤ k) {w : V → V → ℝ}
    (hw : ∀ x y, 0 ≤ w x y) (f : V → ℝ) :
    (∑ x, ∑ y, w x y * |moserPhi' k a (f y) - moserPhi' k a (f x)|) ^ 2
      ≤ k ^ 4 * (∑ x, ∑ y, w x y * (moserW a (f x) ^ (k - 2) + moserW a (f y) ^ (k - 2)))
        * ∑ x, ∑ y, w x y * (moserPsi k a (f y) - moserPsi k a (f x)) ^ 2 := by
  have hp : (0:ℝ) ≤ (k - 2) / 2 := by linarith
  have hq : (0:ℝ) ≤ k - 2 := by linarith
  have hkey : ∀ p : V × V,
      (w p.1 p.2 * |moserPhi' k a (f p.2) - moserPhi' k a (f p.1)|) ^ 2
        ≤ (k ^ 4 * (w p.1 p.2
            * (moserW a (f p.1) ^ (k - 2) + moserW a (f p.2) ^ (k - 2))))
          * (w p.1 p.2 * (moserPsi k a (f p.2) - moserPsi k a (f p.1)) ^ 2) := by
    rintro ⟨x, y⟩
    have hM : moserW a (f x) ^ ((k - 2) / 2) ⊔ moserW a (f y) ^ ((k - 2) / 2)
        = max (moserW a (f x)) (moserW a (f y)) ^ ((k - 2) / 2) := by
      rcases le_total (moserW a (f x)) (moserW a (f y)) with h | h
      · rw [max_eq_right h, sup_eq_right.2 (Real.rpow_le_rpow (moserW_nonneg _) h hp)]
      · rw [max_eq_left h, sup_eq_left.2 (Real.rpow_le_rpow (moserW_nonneg _) h hp)]
    have hsq : max (moserW a (f x)) (moserW a (f y)) ^ ((k - 2) / 2)
        * max (moserW a (f x)) (moserW a (f y)) ^ ((k - 2) / 2)
        = max (moserW a (f x)) (moserW a (f y)) ^ (k - 2) := by
      rw [← Real.rpow_add (lt_of_lt_of_le (moserW_pos ha (f x)) (le_max_left _ _))]
      congr 1
      ring
    have h1 := abs_moserPhi'_sub_le ha hk (f x) (f y)
    have h2 : (moserPhi' k a (f y) - moserPhi' k a (f x)) ^ 2
        ≤ k ^ 4 * max (moserW a (f x)) (moserW a (f y)) ^ (k - 2)
          * (moserPsi k a (f y) - moserPsi k a (f x)) ^ 2 := by
      have h3 := mul_self_le_mul_self
        (abs_nonneg (moserPhi' k a (f y) - moserPhi' k a (f x))) h1
      rw [abs_mul_abs_self] at h3
      calc (moserPhi' k a (f y) - moserPhi' k a (f x)) ^ 2
          = (moserPhi' k a (f y) - moserPhi' k a (f x))
            * (moserPhi' k a (f y) - moserPhi' k a (f x)) := pow_two _
        _ ≤ (k ^ 2 * max (moserW a (f x)) (moserW a (f y)) ^ ((k - 2) / 2)
              * |moserPsi k a (f y) - moserPsi k a (f x)|)
            * (k ^ 2 * max (moserW a (f x)) (moserW a (f y)) ^ ((k - 2) / 2)
              * |moserPsi k a (f y) - moserPsi k a (f x)|) := h3
        _ = k ^ 4 * (max (moserW a (f x)) (moserW a (f y)) ^ ((k - 2) / 2)
              * max (moserW a (f x)) (moserW a (f y)) ^ ((k - 2) / 2))
            * (|moserPsi k a (f y) - moserPsi k a (f x)|
              * |moserPsi k a (f y) - moserPsi k a (f x)|) := by ring
        _ = k ^ 4 * max (moserW a (f x)) (moserW a (f y)) ^ (k - 2)
            * (moserPsi k a (f y) - moserPsi k a (f x)) ^ 2 := by
              rw [hsq, abs_mul_abs_self]
              ring
    have hmax := max_rpow_le_add (q := k - 2) (moserW_nonneg (a := a) (f x))
      (moserW_nonneg (a := a) (f y))
    have habs : |moserPhi' k a (f y) - moserPhi' k a (f x)| ^ 2
        = (moserPhi' k a (f y) - moserPhi' k a (f x)) ^ 2 := sq_abs _
    simp only []
    rw [mul_pow, habs]
    have hc : (0:ℝ) ≤ k ^ 4 * (moserPsi k a (f y) - moserPsi k a (f x)) ^ 2 :=
      mul_nonneg (by positivity) (sq_nonneg _)
    have hstep : (moserPhi' k a (f y) - moserPhi' k a (f x)) ^ 2
        ≤ k ^ 4 * (moserW a (f x) ^ (k - 2) + moserW a (f y) ^ (k - 2))
          * (moserPsi k a (f y) - moserPsi k a (f x)) ^ 2 := by
      calc (moserPhi' k a (f y) - moserPhi' k a (f x)) ^ 2
          ≤ k ^ 4 * max (moserW a (f x)) (moserW a (f y)) ^ (k - 2)
            * (moserPsi k a (f y) - moserPsi k a (f x)) ^ 2 := h2
        _ = k ^ 4 * (moserPsi k a (f y) - moserPsi k a (f x)) ^ 2
            * max (moserW a (f x)) (moserW a (f y)) ^ (k - 2) := by ring
        _ ≤ k ^ 4 * (moserPsi k a (f y) - moserPsi k a (f x)) ^ 2
            * (moserW a (f x) ^ (k - 2) + moserW a (f y) ^ (k - 2)) :=
              mul_le_mul_of_nonneg_left hmax hc
        _ = k ^ 4 * (moserW a (f x) ^ (k - 2) + moserW a (f y) ^ (k - 2))
            * (moserPsi k a (f y) - moserPsi k a (f x)) ^ 2 := by ring
    calc w x y ^ 2 * (moserPhi' k a (f y) - moserPhi' k a (f x)) ^ 2
        ≤ w x y ^ 2 * (k ^ 4 * (moserW a (f x) ^ (k - 2) + moserW a (f y) ^ (k - 2))
            * (moserPsi k a (f y) - moserPsi k a (f x)) ^ 2) :=
          mul_le_mul_of_nonneg_left hstep (sq_nonneg _)
      _ = k ^ 4 * (w x y * (moserW a (f x) ^ (k - 2) + moserW a (f y) ^ (k - 2)))
          * (w x y * (moserPsi k a (f y) - moserPsi k a (f x)) ^ 2) := by ring
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (Finset.univ : Finset (V × V))
    (r := fun p => w p.1 p.2 * |moserPhi' k a (f p.2) - moserPhi' k a (f p.1)|)
    (f := fun p => k ^ 4 * (w p.1 p.2
      * (moserW a (f p.1) ^ (k - 2) + moserW a (f p.2) ^ (k - 2))))
    (g := fun p => w p.1 p.2 * (moserPsi k a (f p.2) - moserPsi k a (f p.1)) ^ 2)
    (fun p _ => mul_nonneg (by positivity) (mul_nonneg (hw p.1 p.2)
      (add_nonneg (Real.rpow_nonneg (moserW_nonneg _) _)
        (Real.rpow_nonneg (moserW_nonneg _) _))))
    (fun p _ => mul_nonneg (hw p.1 p.2) (sq_nonneg _))
    (fun p _ => hkey p)
  rw [sum_prod_eq (fun x y => w x y * |moserPhi' k a (f y) - moserPhi' k a (f x)|),
    sum_prod_eq (fun x y => k ^ 4 * (w x y
      * (moserW a (f x) ^ (k - 2) + moserW a (f y) ^ (k - 2)))),
    sum_prod_eq (fun x y => w x y * (moserPsi k a (f y) - moserPsi k a (f x)) ^ 2)] at hcs
  have hfac : ∑ x, ∑ y, k ^ 4 * (w x y
        * (moserW a (f x) ^ (k - 2) + moserW a (f y) ^ (k - 2)))
      = k ^ 4 * ∑ x, ∑ y, w x y * (moserW a (f x) ^ (k - 2) + moserW a (f y) ^ (k - 2)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
  rw [hfac] at hcs
  exact hcs

/-- **the Young step**: an inequality of the shape `(E/(2048k))² ≤ S² k⁴ Q E` bounds `E`. -/
theorem le_of_sq_div_le {E Q S k : ℝ} (hk : 2 ≤ k) (hE : 0 ≤ E) (hQ : 0 ≤ Q)
    (hroot : (E / (2048 * k)) ^ 2 ≤ S ^ 2 * (k ^ 4 * Q * E)) :
    E ≤ 2048 ^ 2 * k ^ 6 * S ^ 2 * Q := by
  have hk0 : (0:ℝ) < k := by linarith
  rcases eq_or_lt_of_le hE with hzero | hpos
  · rw [← hzero]
    exact mul_nonneg (by positivity) hQ
  · rw [div_pow, div_le_iff₀ (by positivity)] at hroot
    have h : E * E ≤ 2048 ^ 2 * k ^ 6 * S ^ 2 * Q * E := by nlinarith [hroot]
    exact le_of_mul_le_mul_right h hpos

end OrientedLines
