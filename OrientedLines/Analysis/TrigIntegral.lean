module

public import Mathlib.Analysis.Complex.Poisson
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import OrientedLines.Analysis.Renormalisation
public import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The elementary integral of a trigonometric quadratic

Lemma `reference` evaluates two integrals over a period by "differentiating the elementary
integral of its reciprocal". That elementary integral is

`∫₀^{2π} dt / (a cos²t + b sin²t) = 2π / √(ab)`,  `a, b > 0`,

and it is proved here. The route is the Poisson integral formula, which Mathlib has: the average
of the Poisson kernel of the unit disc over the circle is `1`, which says

`∫₀^{2π} dθ / (1 - 2r cos θ + r²) = 2π / (1 - r²)`,  `|r| < 1`.

Every quadratic `A + B cos θ` with `A > |B|` is a positive multiple of one of those, with
`r = -B/(A + √(A²-B²))`, and `a cos²t + b sin²t` becomes one after doubling the angle.

## Main results

* `OrientedLines.integral_inv_one_sub_two_mul_cos`: the Poisson case.
* `OrientedLines.integral_inv_add_mul_cos`: the general linear-in-`cos` case.
* `OrientedLines.integral_inv_trig_quadratic`: the integral the manuscript calls elementary.
* `OrientedLines.hasDerivAt_integral_inv_linear`: differentiation under the integral sign for a
  denominator affine in the parameter.
* `OrientedLines.integral_cos_sq_div_sq` and `OrientedLines.integral_sin_sq_div_sq`: the two
  transverse integrals of Lemma `reference`.
* `OrientedLines.integral_inv_trig_quadratic_sq`: their sum, which is what the manuscript
  records.
-/

@[expose] public section

namespace OrientedLines

open Real Complex intervalIntegral MeasureTheory Metric

theorem norm_circleMap_sub_sq (r θ : ℝ) :
    ‖circleMap 0 1 θ - (r : ℂ)‖ ^ 2 = 1 - 2 * r * Real.cos θ + r ^ 2 := by
  have h1 : circleMap 0 1 θ - (r : ℂ)
      = Complex.ofReal (Real.cos θ - r) + Complex.ofReal (Real.sin θ) * Complex.I := by
    rw [circleMap, Complex.exp_mul_I]
    push_cast
    simp [Complex.ext_iff]
  rw [h1, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
  nlinarith [Real.sin_sq_add_cos_sq θ]

/-- **the Poisson case**: the average of the Poisson kernel of the unit disc over the circle
is one. -/
theorem integral_inv_one_sub_two_mul_cos {r : ℝ} (hr : |r| < 1) :
    ∫ θ in (0:ℝ)..(2 * π), (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2) = 2 * π := by
  have hw : (r : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs]
    exact hr
  have hf : DiffContOnCl ℂ (fun _ : ℂ => (1 : ℂ)) (ball (0:ℂ) 1) :=
    ⟨differentiableOn_const _, continuousOn_const⟩
  have hpi : (2:ℝ) * π ≠ 0 := by positivity
  have h := hf.circleAverage_poissonKernel_smul' hw
  rw [Real.circleAverage_def] at h
  simp only [sub_zero] at h
  have hpt : (fun θ : ℝ =>
      ((‖circleMap 0 1 θ‖ ^ 2 - ‖(r : ℂ)‖ ^ 2) / ‖circleMap 0 1 θ - (r : ℂ)‖ ^ 2) • (1 : ℂ))
      = fun θ : ℝ => ((1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2) : ℝ) • (1 : ℂ) := by
    funext θ
    congr 1
    rw [norm_circleMap_sub_sq r θ, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp
  rw [hpt, intervalIntegral.integral_smul_const, smul_smul, Complex.real_smul, mul_one,
    Complex.ofReal_eq_one] at h
  field_simp at h
  linarith

theorem integral_inv_poisson {r : ℝ} (hr : |r| < 1) :
    ∫ θ in (0:ℝ)..(2 * π), (1 - 2 * r * Real.cos θ + r ^ 2)⁻¹ = 2 * π / (1 - r ^ 2) := by
  have hr' := abs_lt.1 hr
  have hne : (1:ℝ) - r ^ 2 ≠ 0 := by nlinarith [hr'.1, hr'.2]
  have h := integral_inv_one_sub_two_mul_cos hr
  have hc : (∫ θ in (0:ℝ)..(2 * π), (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2))
      = (1 - r ^ 2) * ∫ θ in (0:ℝ)..(2 * π), (1 - 2 * r * Real.cos θ + r ^ 2)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun θ _ => by rw [div_eq_mul_inv]
  rw [hc] at h
  rw [eq_div_iff hne]
  linarith [h]

/-- **the general linear case**: every `A + B cos θ` with `A > |B|` is a positive multiple of a
Poisson denominator. -/
theorem integral_inv_add_mul_cos {A B : ℝ} (hAB : |B| < A) :
    ∫ θ in (0:ℝ)..(2 * π), (A + B * Real.cos θ)⁻¹
      = 2 * π / Real.sqrt (A ^ 2 - B ^ 2) := by
  have hA : 0 < A := lt_of_le_of_lt (abs_nonneg B) hAB
  have hsq : 0 < A ^ 2 - B ^ 2 := by nlinarith [abs_nonneg B, sq_abs B, hAB]
  set D : ℝ := Real.sqrt (A ^ 2 - B ^ 2) with hDdef
  have hDpos : 0 < D := Real.sqrt_pos.2 hsq
  have hD2 : D ^ 2 = A ^ 2 - B ^ 2 := Real.sq_sqrt hsq.le
  have hAD : 0 < A + D := by linarith
  set r : ℝ := -B / (A + D) with hrdef
  set c : ℝ := (A + D) / 2 with hcdef
  have hcpos : 0 < c := by rw [hcdef]; linarith
  have hrabs : |r| < 1 := by
    rw [hrdef, abs_div, abs_neg, abs_of_pos hAD, div_lt_one hAD]
    linarith
  have hone : 1 + r ^ 2 = 2 * A / (A + D) := by
    rw [hrdef]
    field_simp
    nlinarith [hD2]
  have hone' : 1 - r ^ 2 = 2 * D / (A + D) := by
    rw [hrdef]
    field_simp
    nlinarith [hD2]
  have hcone : c * (1 + r ^ 2) = A := by
    rw [hcdef, hone]
    field_simp
  have hcr : -2 * (c * r) = B := by
    rw [hcdef, hrdef]
    field_simp
  have hcone' : c * (1 - r ^ 2) = D := by
    rw [hcdef, hone']
    field_simp
  have hpoint : ∀ θ : ℝ, A + B * Real.cos θ = c * (1 - 2 * r * Real.cos θ + r ^ 2) := by
    intro θ
    rw [show c * (1 - 2 * r * Real.cos θ + r ^ 2)
        = c * (1 + r ^ 2) + (-2 * (c * r)) * Real.cos θ from by ring, hcone, hcr]
  have hint : (∫ θ in (0:ℝ)..(2 * π), (A + B * Real.cos θ)⁻¹)
      = c⁻¹ * ∫ θ in (0:ℝ)..(2 * π), (1 - 2 * r * Real.cos θ + r ^ 2)⁻¹ := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [hpoint θ, mul_inv]
  rw [hint, integral_inv_poisson hrabs, ← hcone']
  field_simp

/-- **the integral the manuscript calls elementary**: doubling the angle turns
`a cos²t + b sin²t` into a quadratic linear in the cosine, and the period halves. -/
theorem integral_inv_trig_quadratic {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in (0:ℝ)..(2 * π), (a * Real.cos t ^ 2 + b * Real.sin t ^ 2)⁻¹
      = 2 * π / Real.sqrt (a * b) := by
  set A : ℝ := (a + b) / 2 with hAdef
  set B : ℝ := (a - b) / 2 with hBdef
  have hAB : |B| < A := by
    rw [hBdef, hAdef, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2), div_lt_div_iff_of_pos_right
      (by norm_num : (0:ℝ) < 2)]
    rcases abs_cases (a - b) with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith
  have hApos : 0 < A := lt_of_le_of_lt (abs_nonneg B) hAB
  set g : ℝ → ℝ := fun s => (A + B * Real.cos s)⁻¹ with hgdef
  have hden : ∀ s : ℝ, 0 < A + B * Real.cos s := by
    intro s
    have h1 := Real.neg_one_le_cos s
    have h2 := Real.cos_le_one s
    rcases abs_cases B with ⟨hB, _⟩ | ⟨hB, _⟩
    · nlinarith [abs_lt.1 hAB]
    · nlinarith [abs_lt.1 hAB]
  have hcont : Continuous g := by
    rw [hgdef]
    exact (continuous_const.add (continuous_const.mul Real.continuous_cos)).inv₀
      fun s => ne_of_gt (hden s)
  have hper : Function.Periodic g (2 * π) := by
    intro s
    rw [hgdef]
    simp only []
    rw [Real.cos_add_two_pi]
  -- the integrand is the doubled-angle quadratic
  have hpoint : ∀ t : ℝ, (a * Real.cos t ^ 2 + b * Real.sin t ^ 2)⁻¹ = g (2 * t) := by
    intro t
    rw [hgdef]
    congr 1
    rw [Real.cos_two_mul', hAdef, hBdef]
    nlinarith [Real.sin_sq_add_cos_sq t]
  have hstep1 : (∫ t in (0:ℝ)..(2 * π), (a * Real.cos t ^ 2 + b * Real.sin t ^ 2)⁻¹)
      = ∫ t in (0:ℝ)..(2 * π), g (2 * t) :=
    intervalIntegral.integral_congr fun t _ => hpoint t
  have hstep2 : (∫ t in (0:ℝ)..(2 * π), g (2 * t))
      = (2:ℝ)⁻¹ • ∫ s in (2 * (0:ℝ))..(2 * (2 * π)), g s :=
    intervalIntegral.integral_comp_mul_left g (by norm_num)
  have hsplit : (∫ s in (2 * (0:ℝ))..(2 * (2 * π)), g s)
      = 2 * ∫ s in (0:ℝ)..(2 * π), g s := by
    have h0 : (2 * (0:ℝ)) = 0 := by ring
    have h4 : (2 * (2 * π)) = 2 * π + 2 * π := by ring
    rw [h0, h4]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable 0 (2 * π)) (hcont.intervalIntegrable (2 * π) (2 * π + 2 * π))]
    have htail : (∫ s in (2 * π)..(2 * π + 2 * π), g s) = ∫ s in (0:ℝ)..(2 * π), g s := by
      have := hper.intervalIntegral_add_eq (2 * π) 0
      rw [zero_add] at this
      exact this
    rw [htail]
    ring
  have hval : (∫ s in (0:ℝ)..(2 * π), g s) = 2 * π / Real.sqrt (A ^ 2 - B ^ 2) :=
    integral_inv_add_mul_cos hAB
  have hab : A ^ 2 - B ^ 2 = a * b := by rw [hAdef, hBdef]; ring
  rw [hstep1, hstep2, hsplit, hval, hab, smul_eq_mul]
  field_simp

/-- **differentiation under the integral sign** for a denominator affine in the parameter and
bounded below on a ball. The bound on the derivative is uniform, so dominated convergence
applies with a constant dominating function. -/

theorem hasDerivAt_integral_inv_linear {c d : ℝ → ℝ} (hc : Continuous c) (hd : Continuous d)
    {x₀ ε m : ℝ} (hε : 0 < ε) (hm : 0 < m)
    (hlow : ∀ x ∈ Metric.ball x₀ ε, ∀ t, m ≤ x * c t + d t)
    (hcb : ∀ t, |c t| ≤ 1) :
    HasDerivAt (fun x : ℝ => ∫ t in (0:ℝ)..(2 * π), (x * c t + d t)⁻¹)
      (∫ t in (0:ℝ)..(2 * π), -c t / (x₀ * c t + d t) ^ 2) x₀ := by
  have hx₀ : x₀ ∈ Metric.ball x₀ ε := Metric.mem_ball_self hε
  have hne : ∀ x ∈ Metric.ball x₀ ε, ∀ t, x * c t + d t ≠ 0 := fun x hx t =>
    ne_of_gt (lt_of_lt_of_le hm (hlow x hx t))
  have hcontF : ∀ x ∈ Metric.ball x₀ ε, Continuous (fun t => (x * c t + d t)⁻¹) := fun x hx =>
    ((continuous_const.mul hc).add hd).inv₀ (hne x hx)
  have hcontF' : Continuous (fun t => -c t / (x₀ * c t + d t) ^ 2) :=
    hc.neg.div (((continuous_const.mul hc).add hd).pow 2)
      (fun t => pow_ne_zero 2 (hne x₀ hx₀ t))
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun x t => (x * c t + d t)⁻¹) (F' := fun x t => -c t / (x * c t + d t) ^ 2)
    (s := Metric.ball x₀ ε) (bound := fun _ => m⁻¹ ^ 2) (a := 0) (b := 2 * π)
    (Metric.ball_mem_nhds x₀ hε)
    (Filter.eventually_of_mem (Metric.ball_mem_nhds x₀ hε)
      fun x hx => (hcontF x hx).aestronglyMeasurable)
    ((hcontF x₀ hx₀).intervalIntegrable _ _)
    hcontF'.aestronglyMeasurable ?_ (intervalIntegrable_const) ?_).2
  · refine Filter.Eventually.of_forall fun t _ x hx => ?_
    have hd2 : m ^ 2 ≤ (x * c t + d t) ^ 2 := by
      have := hlow x hx t
      nlinarith [hm]
    rw [Real.norm_eq_abs, abs_div, abs_neg, abs_of_nonneg (sq_nonneg (x * c t + d t))]
    rw [div_le_iff₀ (by nlinarith [hm] : (0:ℝ) < (x * c t + d t) ^ 2)]
    have hminv : m⁻¹ ^ 2 * m ^ 2 = 1 := by field_simp
    nlinarith [hcb t, abs_nonneg (c t), sq_nonneg (x * c t + d t), hd2,
      mul_pos (pow_pos (inv_pos.2 hm) 2) (pow_pos hm 2)]
  · refine Filter.Eventually.of_forall fun t _ x hx => ?_
    have h1 : HasDerivAt (fun y : ℝ => y * c t + d t) (c t) x := by
      simpa using ((hasDerivAt_id x).mul_const (c t)).add_const (d t)
    exact h1.inv (hne x hx t)

/-- the lower bound a positive combination of `cos²` and `sin²` obeys -/
theorem min_le_mul_cos_sq_add_mul_sin_sq {p q : ℝ} (_hp : 0 ≤ p) (_hq : 0 ≤ q) (t : ℝ) :
    min p q ≤ p * Real.cos t ^ 2 + q * Real.sin t ^ 2 := by
  have h := Real.sin_sq_add_cos_sq t
  have h1 : min p q * Real.cos t ^ 2 ≤ p * Real.cos t ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left p q) (sq_nonneg _)
  have h2 : min p q * Real.sin t ^ 2 ≤ q * Real.sin t ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_right p q) (sq_nonneg _)
  have h3 : min p q * Real.cos t ^ 2 + min p q * Real.sin t ^ 2 = min p q := by
    rw [show min p q * Real.cos t ^ 2 + min p q * Real.sin t ^ 2
        = min p q * (Real.sin t ^ 2 + Real.cos t ^ 2) from by ring, h, mul_one]
  linarith [h1, h2, h3]

/-- **the first transverse integral of Lemma `reference`**, by differentiating the elementary
integral in `a`. -/
theorem integral_cos_sq_div_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in (0:ℝ)..(2 * π), Real.cos t ^ 2 / (a * Real.cos t ^ 2 + b * Real.sin t ^ 2) ^ 2
      = π / (a * Real.sqrt a * Real.sqrt b) := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have hsa2 : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  set m : ℝ := min (a / 2) b with hmdef
  have hm : 0 < m := lt_min (by linarith) hb
  have hlow : ∀ x ∈ Metric.ball a (a / 2), ∀ t : ℝ,
      m ≤ x * Real.cos t ^ 2 + b * Real.sin t ^ 2 := by
    intro x hx t
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    have hx2 : a / 2 ≤ x := by linarith [hx.1]
    have hmin := min_le_mul_cos_sq_add_mul_sin_sq (by linarith : (0:ℝ) ≤ a / 2) hb.le t
    linarith [hmin, mul_le_mul_of_nonneg_right hx2 (sq_nonneg (Real.cos t))]
  have hcb : ∀ t : ℝ, |Real.cos t ^ 2| ≤ 1 := by
    intro t
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.sin t)]
  have hderiv := hasDerivAt_integral_inv_linear
    (c := fun t => Real.cos t ^ 2) (d := fun t => b * Real.sin t ^ 2)
    (Real.continuous_cos.pow 2) (continuous_const.mul (Real.continuous_sin.pow 2))
    (x₀ := a) (ε := a / 2) (m := m) (by linarith) hm hlow hcb
  -- the integral is known on the positive half-line
  have hEq : (fun x : ℝ => ∫ t in (0:ℝ)..(2 * π), (x * Real.cos t ^ 2 + b * Real.sin t ^ 2)⁻¹)
      =ᶠ[nhds a] fun y : ℝ => 2 * π / Real.sqrt b * (Real.sqrt y)⁻¹ := by
    refine (lt_mem_nhds ha).mono fun x hx => ?_
    dsimp only
    rw [integral_inv_trig_quadratic hx hb, Real.sqrt_mul (le_of_lt hx) b]
    field_simp
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt a)) a :=
    Real.hasDerivAt_sqrt (ne_of_gt ha)
  have hinv : HasDerivAt (fun y : ℝ => (Real.sqrt y)⁻¹)
      (-(1 / (2 * Real.sqrt a)) / Real.sqrt a ^ 2) a := hsqrt.inv (ne_of_gt hsa)
  have hf : HasDerivAt (fun y : ℝ => 2 * π / Real.sqrt b * (Real.sqrt y)⁻¹)
      (2 * π / Real.sqrt b * (-(1 / (2 * Real.sqrt a)) / Real.sqrt a ^ 2)) a :=
    hinv.const_mul _
  have hf' := hf.congr_of_eventuallyEq hEq
  have huniq := hderiv.unique hf'
  have hval : 2 * π / Real.sqrt b * (-(1 / (2 * Real.sqrt a)) / Real.sqrt a ^ 2)
      = -(π / (a * Real.sqrt a * Real.sqrt b)) := by
    rw [hsa2]
    field_simp
  rw [hval] at huniq
  have hneg : (∫ t in (0:ℝ)..(2 * π),
      -Real.cos t ^ 2 / (a * Real.cos t ^ 2 + b * Real.sin t ^ 2) ^ 2)
      = -∫ t in (0:ℝ)..(2 * π),
        Real.cos t ^ 2 / (a * Real.cos t ^ 2 + b * Real.sin t ^ 2) ^ 2 := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ => by rw [neg_div]
  rw [hneg] at huniq
  linarith [huniq]

/-- **the second transverse integral**, by differentiating in `b` instead. -/
theorem integral_sin_sq_div_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in (0:ℝ)..(2 * π), Real.sin t ^ 2 / (a * Real.cos t ^ 2 + b * Real.sin t ^ 2) ^ 2
      = π / (Real.sqrt a * (b * Real.sqrt b)) := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have hsb2 : Real.sqrt b ^ 2 = b := Real.sq_sqrt hb.le
  set m : ℝ := min (b / 2) a with hmdef
  have hm : 0 < m := lt_min (by linarith) ha
  have hlow : ∀ x ∈ Metric.ball b (b / 2), ∀ t : ℝ,
      m ≤ x * Real.sin t ^ 2 + a * Real.cos t ^ 2 := by
    intro x hx t
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hx
    have hx2 : b / 2 ≤ x := by linarith [hx.1]
    have hmin := min_le_mul_cos_sq_add_mul_sin_sq ha.le (by linarith : (0:ℝ) ≤ b / 2) t
    rw [hmdef, min_comm]
    linarith [hmin, mul_le_mul_of_nonneg_right hx2 (sq_nonneg (Real.sin t))]
  have hcb : ∀ t : ℝ, |Real.sin t ^ 2| ≤ 1 := by
    intro t
    rw [abs_of_nonneg (sq_nonneg _)]
    nlinarith [Real.sin_sq_add_cos_sq t, sq_nonneg (Real.cos t)]
  have hderiv := hasDerivAt_integral_inv_linear
    (c := fun t => Real.sin t ^ 2) (d := fun t => a * Real.cos t ^ 2)
    (Real.continuous_sin.pow 2) (continuous_const.mul (Real.continuous_cos.pow 2))
    (x₀ := b) (ε := b / 2) (m := m) (by linarith) hm hlow hcb
  have hEq : (fun x : ℝ => ∫ t in (0:ℝ)..(2 * π), (x * Real.sin t ^ 2 + a * Real.cos t ^ 2)⁻¹)
      =ᶠ[nhds b] fun y : ℝ => 2 * π / Real.sqrt a * (Real.sqrt y)⁻¹ := by
    refine (lt_mem_nhds hb).mono fun x hx => ?_
    dsimp only
    rw [show (fun t : ℝ => (x * Real.sin t ^ 2 + a * Real.cos t ^ 2)⁻¹)
        = fun t : ℝ => (a * Real.cos t ^ 2 + x * Real.sin t ^ 2)⁻¹ from by
      funext t; rw [add_comm]]
    rw [integral_inv_trig_quadratic ha hx, Real.sqrt_mul ha.le x]
    field_simp
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt b)) b :=
    Real.hasDerivAt_sqrt (ne_of_gt hb)
  have hinv : HasDerivAt (fun y : ℝ => (Real.sqrt y)⁻¹)
      (-(1 / (2 * Real.sqrt b)) / Real.sqrt b ^ 2) b := hsqrt.inv (ne_of_gt hsb)
  have hf : HasDerivAt (fun y : ℝ => 2 * π / Real.sqrt a * (Real.sqrt y)⁻¹)
      (2 * π / Real.sqrt a * (-(1 / (2 * Real.sqrt b)) / Real.sqrt b ^ 2)) b :=
    hinv.const_mul _
  have huniq := hderiv.unique (hf.congr_of_eventuallyEq hEq)
  have hval : 2 * π / Real.sqrt a * (-(1 / (2 * Real.sqrt b)) / Real.sqrt b ^ 2)
      = -(π / (Real.sqrt a * (b * Real.sqrt b))) := by
    rw [hsb2]
    field_simp
  rw [hval] at huniq
  have hswap : (∫ t in (0:ℝ)..(2 * π),
      -Real.sin t ^ 2 / (b * Real.sin t ^ 2 + a * Real.cos t ^ 2) ^ 2)
      = -∫ t in (0:ℝ)..(2 * π),
        Real.sin t ^ 2 / (a * Real.cos t ^ 2 + b * Real.sin t ^ 2) ^ 2 := by
    rw [← intervalIntegral.integral_neg]
    exact intervalIntegral.integral_congr fun t _ => by rw [neg_div, add_comm]
  rw [hswap] at huniq
  linarith [huniq]

/-- **the sum of the two transverse integrals**, which is the quantity Lemma `reference`
records: `∫₀^{2π} dt/(a cos²t + b sin²t)² = π(a+b)/(ab)^{3/2}`. -/
theorem integral_inv_trig_quadratic_sq {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    ∫ t in (0:ℝ)..(2 * π), ((a * Real.cos t ^ 2 + b * Real.sin t ^ 2) ^ 2)⁻¹
      = π * (a + b) / (a * b * (Real.sqrt a * Real.sqrt b)) := by
  have hne : ∀ t : ℝ, (a * Real.cos t ^ 2 + b * Real.sin t ^ 2) ^ 2 ≠ 0 := by
    intro t
    refine pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le ?_ (min_le_mul_cos_sq_add_mul_sin_sq
      ha.le hb.le t)))
    exact lt_min ha hb
  have hcont : Continuous
      fun t : ℝ => ((a * Real.cos t ^ 2 + b * Real.sin t ^ 2) ^ 2)⁻¹ :=
    (((continuous_const.mul (Real.continuous_cos.pow 2)).add
      (continuous_const.mul (Real.continuous_sin.pow 2))).pow 2).inv₀ hne
  have hc : Continuous
      fun t : ℝ => Real.cos t ^ 2 / (a * Real.cos t ^ 2 + b * Real.sin t ^ 2) ^ 2 :=
    (Real.continuous_cos.pow 2).div
      (((continuous_const.mul (Real.continuous_cos.pow 2)).add
        (continuous_const.mul (Real.continuous_sin.pow 2))).pow 2) hne
  have hs : Continuous
      fun t : ℝ => Real.sin t ^ 2 / (a * Real.cos t ^ 2 + b * Real.sin t ^ 2) ^ 2 :=
    (Real.continuous_sin.pow 2).div
      (((continuous_const.mul (Real.continuous_cos.pow 2)).add
        (continuous_const.mul (Real.continuous_sin.pow 2))).pow 2) hne
  have hsplit : (∫ t in (0:ℝ)..(2 * π), ((a * Real.cos t ^ 2 + b * Real.sin t ^ 2) ^ 2)⁻¹)
      = (∫ t in (0:ℝ)..(2 * π),
          Real.cos t ^ 2 / (a * Real.cos t ^ 2 + b * Real.sin t ^ 2) ^ 2)
        + ∫ t in (0:ℝ)..(2 * π),
          Real.sin t ^ 2 / (a * Real.cos t ^ 2 + b * Real.sin t ^ 2) ^ 2 := by
    rw [← intervalIntegral.integral_add (hc.intervalIntegrable _ _) (hs.intervalIntegrable _ _)]
    refine intervalIntegral.integral_congr fun t _ => ?_
    have hone : Real.cos t ^ 2 + Real.sin t ^ 2 = 1 := by
      linarith [Real.sin_sq_add_cos_sq t]
    rw [show Real.cos t ^ 2 / (a * Real.cos t ^ 2 + b * Real.sin t ^ 2) ^ 2
        + Real.sin t ^ 2 / (a * Real.cos t ^ 2 + b * Real.sin t ^ 2) ^ 2
        = (Real.cos t ^ 2 + Real.sin t ^ 2) / (a * Real.cos t ^ 2 + b * Real.sin t ^ 2) ^ 2
      from by ring, hone, one_div]
  rw [hsplit, integral_cos_sq_div_sq ha hb, integral_sin_sq_div_sq ha hb,
    transverse_integral_sum a b ha hb]

/-! ### The two angular integrals of `(varband)` -/

/-- **the first angular integral of `(varband)`**: with numerator `a²cos²t` the integral is
`π√(a/b)`, which for `a = s̄` and `b = ν` is the manuscript's `π√(s̄/ν)`. -/
theorem integral_varband_cos {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    a ^ 2 * ∫ t in (0:ℝ)..(2 * π),
        Real.cos t ^ 2 / (a * Real.cos t ^ 2 + b * Real.sin t ^ 2) ^ 2
      = π * Real.sqrt (a / b) := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have hsa2 : Real.sqrt a * Real.sqrt a = a := Real.mul_self_sqrt ha.le
  rw [integral_cos_sq_div_sq ha hb, Real.sqrt_div ha.le b]
  field_simp
  nlinarith [hsa2, hsa, hsb]

/-- **the second angular integral of `(varband)`**: with numerator `b²sin²t` the integral is
`π√(b/a)`, the manuscript's `π√(ν/s̄)`. -/
theorem integral_varband_sin {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    b ^ 2 * ∫ t in (0:ℝ)..(2 * π),
        Real.sin t ^ 2 / (a * Real.cos t ^ 2 + b * Real.sin t ^ 2) ^ 2
      = π * Real.sqrt (b / a) := by
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.2 hb
  have hsb2 : Real.sqrt b * Real.sqrt b = b := Real.mul_self_sqrt hb.le
  rw [integral_sin_sq_div_sq ha hb, Real.sqrt_div hb.le a]
  field_simp
  nlinarith [hsb2, hsa, hsb]

end OrientedLines

namespace OrientedLines
open MeasureTheory Set Real

/-- Separate an arbitrary function of the squared radius from the angular integral. -/
theorem integral_radial_inv_anisotropic_annulus (f : ℝ → ℝ) {a b r R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hR : r ≤ R) :
    (∫ p in {p : ℝ × ℝ | p.1^2+p.2^2 ∈ Icc (r^2) (R^2)},
      f (p.1^2+p.2^2)*(a*p.1^2+b*p.2^2)⁻¹) =
      (∫ s in Icc r R, f (s^2)*s⁻¹) * (2*Real.pi / Real.sqrt (a*b)) := by
  let A := {p : ℝ × ℝ | p.1^2+p.2^2 ∈ Icc (r^2) (R^2)}
  let g : ℝ → ℝ := fun θ => (a*Real.cos θ^2+b*Real.sin θ^2)⁻¹
  have hA : MeasurableSet A :=
    (measurable_fst.pow_const 2 |>.add (measurable_snd.pow_const 2)) measurableSet_Icc
  change (∫ p in A, f (p.1^2+p.2^2)*(a*p.1^2+b*p.2^2)⁻¹) = _
  rw [← integral_indicator hA, ← integral_comp_polarCoord_symm]
  have hpoint : ∀ p ∈ polarCoord.target,
      p.1 • A.indicator (fun p : ℝ × ℝ => f (p.1^2+p.2^2)*(a*p.1^2+b*p.2^2)⁻¹) (polarCoord.symm p) =
      (Icc r R).indicator (fun s : ℝ => f (s^2)*s⁻¹) p.1 * g p.2 := by
    intro p hp
    have hp0 : 0 < p.1 := hp.1
    have hsq : (p.1 * Real.cos p.2)^2 + (p.1*Real.sin p.2)^2 = p.1^2 := by
      nlinarith only [congrArg (fun x : ℝ => p.1^2*x) (Real.sin_sq_add_cos_sq p.2)]
    have hm : polarCoord.symm p ∈ A ↔ p.1 ∈ Icc r R := by
      change (p.1 * Real.cos p.2)^2 + (p.1*Real.sin p.2)^2 ∈ Icc (r^2) (R^2) ↔ _
      rw [hsq]
      simp only [mem_Icc]
      constructor
      · intro h
        constructor <;> nlinarith only [h.1,h.2,hr,hR,hp0]
      · intro h
        constructor <;> nlinarith only [h.1,h.2,hr,hR,hp0]
    by_cases h : p.1 ∈ Icc r R
    · rw [indicator_of_mem (hm.mpr h), indicator_of_mem h, smul_eq_mul]
      change p.1 * (f ((p.1*Real.cos p.2)^2+(p.1*Real.sin p.2)^2)*(a*(p.1*Real.cos p.2)^2+b*(p.1*Real.sin p.2)^2)⁻¹) = f (p.1^2)*p.1⁻¹ * g p.2
      rw [hsq,show a*(p.1*Real.cos p.2)^2+b*(p.1*Real.sin p.2)^2 =
        p.1^2*(a*Real.cos p.2^2+b*Real.sin p.2^2) by ring, mul_inv, pow_two, mul_inv]
      unfold g
      field_simp
    · rw [indicator_of_notMem (mt hm.mp h), indicator_of_notMem h, smul_zero, zero_mul]
  rw [setIntegral_congr_fun polarCoord.open_target.measurableSet hpoint]
  change (∫ p in Ioi (0:ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
    (Icc r R).indicator (fun s : ℝ => f (s^2)*s⁻¹) p.1 * g p.2) = _
  rw [show (volume : Measure (ℝ × ℝ)) = (volume : Measure ℝ).prod volume from rfl, setIntegral_prod_mul, integral_indicator measurableSet_Icc,
    Measure.restrict_restrict measurableSet_Icc,
    show Icc r R ∩ Ioi (0:ℝ) = Icc r R from inter_eq_left.mpr (fun x hx => hr.trans_le hx.1)]
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
  have hper : Function.Periodic g (2*Real.pi) := by
    intro θ
    simp [g, Real.cos_add_two_pi,Real.sin_add_two_pi]
  have heq := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi+2*Real.pi=Real.pi by ring, zero_add] at heq
  rw [heq]
  exact congrArg (fun t : ℝ => (∫ s in Icc r R, f (s^2)*s⁻¹)*t) (integral_inv_trig_quadratic ha hb)

/-- The anisotropic reciprocal quadratic has logarithmic radial integral on a planar annulus. -/
theorem integral_inv_anisotropic_annulus {a b r R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hR : r ≤ R) :
    (∫ p in {p : ℝ × ℝ | p.1^2+p.2^2 ∈ Icc (r^2) (R^2)},
      (a*p.1^2+b*p.2^2)⁻¹) =
      Real.log (R/r) * (2*Real.pi / Real.sqrt (a*b)) := by
  have h := integral_radial_inv_anisotropic_annulus (fun _ => 1) ha hb hr hR
  simp only [one_mul] at h
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR,
    integral_inv_of_pos hr (hr.trans_le hR)] at h
  exact h

/-- The radial error has order R² with the same dependence on a and b. -/
theorem integral_radius_sq_inv_anisotropic_annulus {a b r R : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hr : 0 < r) (hR : r ≤ R) :
    (∫ p in {p : ℝ × ℝ | p.1^2+p.2^2 ∈ Icc (r^2) (R^2)},
      (p.1^2+p.2^2)*(a*p.1^2+b*p.2^2)⁻¹) =
      (R^2-r^2)/2 * (2*Real.pi / Real.sqrt (a*b)) := by
  have h := integral_radial_inv_anisotropic_annulus (fun t => t) ha hb hr hR
  have hrad : (∫ s in Icc r R, s^2*s⁻¹) = (R^2-r^2)/2 := by
    have he (s : ℝ) : s^2*s⁻¹ = s := by
      by_cases hs : s = 0
      · simp [hs]
      · field_simp
    simp_rw [he]
    rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hR,integral_id]
  rw [hrad] at h
  exact h

end OrientedLines
