module

public import Mathlib.Probability.Moments.SubGaussian

/-!
# Moments of a sub-Gaussian variable

The estimates `(signmom)` of Section 3 pair an exponential bound with the moment bounds it
gives: a variable whose moment generating function is at most `e^{c t² / 2}` has

`𝐄 |X|^k ≤ C_k c^{k/2}`

for every `k`, with a constant depending on `k` alone. Mathlib proves that such a variable
lies in every `L^p` but gives no bound on the norm, so this module supplies one. The route
is the elementary one: a single term of the exponential series bounds a power, and the
exponential of `t |X|` is at most the sum of those of `t X` and `-t X`, so that

`t^k 𝐄 |X|^k ≤ k! (𝐄 e^{t X} + 𝐄 e^{-t X}) ≤ 2 k! e^{c t² / 2}`

for every `t > 0`; the choice `t = c^{-1/2}` gives the bound with `C_k = 2 √e k!`.

## Main results

* `OrientedLines.pow_le_factorial_mul_exp`: a power is bounded by a term of the
  exponential series.
* `OrientedLines.integral_abs_pow_le`: the moment bound at a free parameter `t > 0`.
* `OrientedLines.integral_abs_pow_le_sqrt`: the moment bound `(signmom)` itself, with the
  constant `2 √e k!`.
* `OrientedLines.integral_sup_abs_pow_le`: the same for the maximum of finitely many such
  variables, where their number enters only through a factor in front — the second bound of
  `(rough)`, which the manuscript obtains by a union bound.
-/

public section

open MeasureTheory ProbabilityTheory Real
open scoped Nat

namespace OrientedLines

/-- a power of a nonnegative real is at most the matching term of the exponential series,
cleared of its denominator. -/
theorem pow_le_factorial_mul_exp {x : ℝ} (hx : 0 ≤ x) (k : ℕ) :
    x ^ k ≤ (k ! : ℝ) * Real.exp x := by
  have hsum := Real.sum_le_exp_of_nonneg hx (k + 1)
  have hmem : k ∈ Finset.range (k + 1) := Finset.self_mem_range_succ k
  have hle : x ^ k / (k ! : ℝ) ≤ ∑ i ∈ Finset.range (k + 1), x ^ i / (i ! : ℝ) :=
    Finset.single_le_sum (f := fun i : ℕ => x ^ i / (i ! : ℝ))
      (fun i _ => div_nonneg (pow_nonneg hx i) (Nat.cast_nonneg _)) hmem
  have hfac : (0:ℝ) < (k ! : ℝ) := by exact_mod_cast Nat.factorial_pos k
  rw [div_le_iff₀ hfac] at hle
  calc x ^ k ≤ (∑ i ∈ Finset.range (k + 1), x ^ i / (i ! : ℝ)) * (k ! : ℝ) := hle
    _ ≤ Real.exp x * (k ! : ℝ) := by gcongr
    _ = (k ! : ℝ) * Real.exp x := mul_comm _ _

variable {Ω : Type*} {m : MeasurableSpace Ω} {μ : Measure Ω} {X : Ω → ℝ} {c : NNReal}

/-- **the moment bound at a free parameter**: a sub-Gaussian variable satisfies
`t^k 𝐄 |X|^k ≤ 2 k! e^{c t² / 2}` for every `t > 0`. -/
theorem integral_abs_pow_le (hX : HasSubgaussianMGF X c μ) (k : ℕ) {t : ℝ} (ht : 0 < t) :
    ∫ ω, |X ω| ^ k ∂μ ≤ (k ! : ℝ) / t ^ k * (2 * Real.exp (c * t ^ 2 / 2)) := by
  have htk : (0:ℝ) < t ^ k := pow_pos ht k
  have hfac : (0:ℝ) ≤ (k ! : ℝ) := Nat.cast_nonneg _
  set g : Ω → ℝ :=
    fun ω => (k ! : ℝ) / t ^ k * (Real.exp (t * X ω) + Real.exp ((-t) * X ω)) with hgdef
  have hgi : Integrable g μ :=
    ((hX.integrable_exp_mul t).add (hX.integrable_exp_mul (-t))).const_mul _
  have hpt : ∀ ω, |X ω| ^ k ≤ g ω := by
    intro ω
    have habs : (0:ℝ) ≤ t * |X ω| := by positivity
    have h1 : (t * |X ω|) ^ k ≤ (k ! : ℝ) * Real.exp (t * |X ω|) :=
      pow_le_factorial_mul_exp habs k
    have h2 : Real.exp (t * |X ω|) ≤ Real.exp (t * X ω) + Real.exp ((-t) * X ω) := by
      rcases abs_cases (X ω) with ⟨he, _⟩ | ⟨he, _⟩
      · rw [he]
        have hp : (0:ℝ) < Real.exp ((-t) * X ω) := Real.exp_pos _
        linarith
      · rw [he, show t * -X ω = (-t) * X ω by ring]
        have hp : (0:ℝ) < Real.exp (t * X ω) := Real.exp_pos _
        linarith
    have hkey : |X ω| ^ k * t ^ k
        ≤ (k ! : ℝ) * (Real.exp (t * X ω) + Real.exp ((-t) * X ω)) := by
      calc |X ω| ^ k * t ^ k = (t * |X ω|) ^ k := by rw [mul_pow]; ring
        _ ≤ (k ! : ℝ) * Real.exp (t * |X ω|) := h1
        _ ≤ (k ! : ℝ) * (Real.exp (t * X ω) + Real.exp ((-t) * X ω)) := by gcongr
    simp only [hgdef]
    rw [div_mul_eq_mul_div, le_div_iff₀ htk]
    exact hkey
  have hint : ∫ ω, g ω ∂μ ≤ (k ! : ℝ) / t ^ k * (2 * Real.exp (c * t ^ 2 / 2)) := by
    rw [hgdef, integral_const_mul]
    have hsplit : ∫ ω, (Real.exp (t * X ω) + Real.exp ((-t) * X ω)) ∂μ
        = mgf X μ t + mgf X μ (-t) :=
      integral_add (hX.integrable_exp_mul t) (hX.integrable_exp_mul (-t))
    rw [hsplit]
    have h2 := hX.mgf_le (-t)
    rw [show (c : ℝ) * (-t) ^ 2 / 2 = (c : ℝ) * t ^ 2 / 2 by ring] at h2
    have hsum : mgf X μ t + mgf X μ (-t) ≤ 2 * Real.exp ((c : ℝ) * t ^ 2 / 2) := by
      have h1 := hX.mgf_le t
      linarith
    gcongr
  exact le_trans
    (integral_mono_of_nonneg (.of_forall fun ω => by positivity) hgi (.of_forall hpt)) hint

/-- **the moment bound** `(signmom)`: a variable whose moment generating function is at most
`e^{c t² / 2}` has `𝐄 |X|^k ≤ 2 √e k! c^{k/2}` for every `k`. -/
theorem integral_abs_pow_le_sqrt (hX : HasSubgaussianMGF X c μ) (hc : 0 < c) (k : ℕ) :
    ∫ ω, |X ω| ^ k ∂μ ≤ 2 * Real.exp (1 / 2) * (k ! : ℝ) * Real.sqrt c ^ k := by
  have hcR : (0:ℝ) < (c : ℝ) := hc
  have hs : (0:ℝ) < Real.sqrt c := Real.sqrt_pos.2 hcR
  have h := integral_abs_pow_le hX k (t := (Real.sqrt c)⁻¹) (by positivity)
  have hexp : (c : ℝ) * ((Real.sqrt c)⁻¹) ^ 2 / 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt hcR.le]
    field_simp
  have hpow : (k ! : ℝ) / ((Real.sqrt c)⁻¹) ^ k = (k ! : ℝ) * Real.sqrt c ^ k := by
    rw [inv_pow, div_inv_eq_mul]
  rw [hexp, hpow] at h
  calc ∫ ω, |X ω| ^ k ∂μ
      ≤ (k ! : ℝ) * Real.sqrt c ^ k * (2 * Real.exp (1 / 2)) := h
    _ = 2 * Real.exp (1 / 2) * (k ! : ℝ) * Real.sqrt c ^ k := by ring

/-! ### The maximum of finitely many -/

variable {ι : Type*}

/-- **the moment bound for a maximum**: for finitely many sub-Gaussian variables the same
argument applies to their maximum, the exponential of the maximum being at most the sum of
the exponentials, so their number enters only as a factor in front. This is the second bound
of `(rough)`, which the manuscript obtains by a union bound. -/
theorem integral_sup_abs_pow_le {X : ι → Ω → ℝ} {c : NNReal} (s : Finset ι)
    (hs : s.Nonempty) (hX : ∀ j ∈ s, HasSubgaussianMGF (X j) c μ) (k : ℕ) {t : ℝ}
    (ht : 0 < t) :
    ∫ ω, (s.sup' hs fun j => |X j ω|) ^ k ∂μ
      ≤ (k ! : ℝ) / t ^ k * (2 * s.card * Real.exp (c * t ^ 2 / 2)) := by
  classical
  have htk : (0:ℝ) < t ^ k := pow_pos ht k
  have hfac : (0:ℝ) ≤ (k ! : ℝ) := Nat.cast_nonneg _
  set g : Ω → ℝ :=
    fun ω => (k ! : ℝ) / t ^ k * ∑ j ∈ s, (Real.exp (t * X j ω) + Real.exp ((-t) * X j ω))
    with hgdef
  have hgi : Integrable g μ :=
    (integrable_finsetSum s fun j hj =>
      ((hX j hj).integrable_exp_mul t).add ((hX j hj).integrable_exp_mul (-t))).const_mul _
  have hpt : ∀ ω, (s.sup' hs fun j => |X j ω|) ^ k ≤ g ω := by
    intro ω
    obtain ⟨j₀, hj₀, hj₀eq⟩ := Finset.exists_mem_eq_sup' hs fun j => |X j ω|
    have habs : (0:ℝ) ≤ t * |X j₀ ω| := by positivity
    have h1 : (t * |X j₀ ω|) ^ k ≤ (k ! : ℝ) * Real.exp (t * |X j₀ ω|) :=
      pow_le_factorial_mul_exp habs k
    have h2 : Real.exp (t * |X j₀ ω|)
        ≤ Real.exp (t * X j₀ ω) + Real.exp ((-t) * X j₀ ω) := by
      rcases abs_cases (X j₀ ω) with ⟨he, _⟩ | ⟨he, _⟩
      · rw [he]
        have hp : (0:ℝ) < Real.exp ((-t) * X j₀ ω) := Real.exp_pos _
        linarith
      · rw [he, show t * -X j₀ ω = (-t) * X j₀ ω by ring]
        have hp : (0:ℝ) < Real.exp (t * X j₀ ω) := Real.exp_pos _
        linarith
    have h3 : Real.exp (t * X j₀ ω) + Real.exp ((-t) * X j₀ ω)
        ≤ ∑ j ∈ s, (Real.exp (t * X j ω) + Real.exp ((-t) * X j ω)) :=
      Finset.single_le_sum (f := fun j => Real.exp (t * X j ω) + Real.exp ((-t) * X j ω))
        (fun j _ => by positivity) hj₀
    have hkey : (s.sup' hs fun j => |X j ω|) ^ k * t ^ k
        ≤ (k ! : ℝ) * ∑ j ∈ s, (Real.exp (t * X j ω) + Real.exp ((-t) * X j ω)) := by
      calc (s.sup' hs fun j => |X j ω|) ^ k * t ^ k
          = (t * |X j₀ ω|) ^ k := by rw [hj₀eq, mul_pow]; ring
        _ ≤ (k ! : ℝ) * Real.exp (t * |X j₀ ω|) := h1
        _ ≤ (k ! : ℝ) * ∑ j ∈ s, (Real.exp (t * X j ω) + Real.exp ((-t) * X j ω)) := by
            gcongr
            linarith [h2, h3]
    simp only [hgdef]
    rw [div_mul_eq_mul_div, le_div_iff₀ htk]
    exact hkey
  have hint : ∫ ω, g ω ∂μ ≤ (k ! : ℝ) / t ^ k * (2 * s.card * Real.exp (c * t ^ 2 / 2)) := by
    rw [hgdef, integral_const_mul]
    have hsplit : ∫ ω, (∑ j ∈ s, (Real.exp (t * X j ω) + Real.exp ((-t) * X j ω))) ∂μ
        = ∑ j ∈ s, (mgf (X j) μ t + mgf (X j) μ (-t)) := by
      have e1 : ∫ ω, (∑ j ∈ s, (Real.exp (t * X j ω) + Real.exp ((-t) * X j ω))) ∂μ
          = ∑ j ∈ s, ∫ ω, (Real.exp (t * X j ω) + Real.exp ((-t) * X j ω)) ∂μ :=
        integral_finsetSum s fun j hj =>
          ((hX j hj).integrable_exp_mul t).add ((hX j hj).integrable_exp_mul (-t))
      rw [e1]
      exact Finset.sum_congr rfl fun j hj =>
        integral_add ((hX j hj).integrable_exp_mul t) ((hX j hj).integrable_exp_mul (-t))
    rw [hsplit]
    have hterm : ∀ j ∈ s, mgf (X j) μ t + mgf (X j) μ (-t)
        ≤ 2 * Real.exp ((c : ℝ) * t ^ 2 / 2) := by
      intro j hj
      have h1 := (hX j hj).mgf_le t
      have h2 := (hX j hj).mgf_le (-t)
      rw [show (c : ℝ) * (-t) ^ 2 / 2 = (c : ℝ) * t ^ 2 / 2 by ring] at h2
      linarith
    have hsum : ∑ j ∈ s, (mgf (X j) μ t + mgf (X j) μ (-t))
        ≤ 2 * s.card * Real.exp ((c : ℝ) * t ^ 2 / 2) := by
      calc ∑ j ∈ s, (mgf (X j) μ t + mgf (X j) μ (-t))
          ≤ ∑ _j ∈ s, 2 * Real.exp ((c : ℝ) * t ^ 2 / 2) := Finset.sum_le_sum hterm
        _ = 2 * s.card * Real.exp ((c : ℝ) * t ^ 2 / 2) := by
            rw [Finset.sum_const, nsmul_eq_mul]
            ring
    gcongr
  have hsupnn : ∀ ω, (0:ℝ) ≤ s.sup' hs fun j => |X j ω| := by
    intro ω
    obtain ⟨j, hj⟩ := hs
    exact le_trans (abs_nonneg (X j ω)) (Finset.le_sup' (fun j => |X j ω|) hj)
  exact le_trans
    (integral_mono_of_nonneg (.of_forall fun ω => pow_nonneg (hsupnn ω) k) hgi
      (.of_forall hpt)) hint

end OrientedLines
