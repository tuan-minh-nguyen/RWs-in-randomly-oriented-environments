module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The Taylor coefficients of `(profiles)`

The spatial comparison in Section 4 compares the coarse coefficients with the fine response at each spatial point by
expanding a coarse multiplier on a cell `Q` of side `R`,

`e^{iξ·(x - x_Q)} = ∑_α ((iRξ)^α/α!)((x - x_Q)/R)^α`,

and then observes: *for `x ∈ Q`, the sum of the absolute Taylor coefficients is at most
`exp(∑_j R|ξ_j|) ≤ e³`.* This file proves that observation. Each coordinate contributes a
one-dimensional series whose partial sums are bounded by `exp(R|ξ_j|)`, because the point lies
in the cell and so `|x_j - x_{Q,j}|/R ≤ 1`; the three multiply to `exp(∑_j R|ξ_j|)`, and on the
range of frequencies the multiplier is cut off to, each `R|ξ_j| ≤ 1`.

## Main results

* `OrientedLines.Analysis.sum_abs_taylor_le`: the one-dimensional bound.
* `OrientedLines.Analysis.prod_exp_le_exp_three`: the three-dimensional bound by `e³`.
* The exact multivariate Taylor series and its absolute factorial bound.
-/

@[expose] public section

namespace OrientedLines.Analysis

open Finset

/-- **the absolute Taylor coefficients of one coordinate** sum to at most `exp a`, for a point
of the cell. -/
theorem sum_abs_taylor_le {a t : ℝ} (ha : 0 ≤ a) (ht : |t| ≤ 1) (n : ℕ) :
    ∑ k ∈ range n, a ^ k / (Nat.factorial k) * |t| ^ k ≤ Real.exp a := by
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) (Real.sum_le_exp_of_nonneg ha n)
  have hpow : |t| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
  have hnn : (0:ℝ) ≤ a ^ k / (Nat.factorial k) := by positivity
  calc a ^ k / (Nat.factorial k) * |t| ^ k
      ≤ a ^ k / (Nat.factorial k) * 1 := mul_le_mul_of_nonneg_left hpow hnn
    _ = a ^ k / (Nat.factorial k) := mul_one _

/-- **the three coordinates multiply**: on the range of frequencies the multiplier is cut off
to, with `R|ξ_j| ≤ 1`, the product of the three bounds is at most `e³`. -/
theorem prod_exp_le_exp_three {a₁ a₂ a₃ : ℝ} (h₁ : a₁ ≤ 1) (h₂ : a₂ ≤ 1) (h₃ : a₃ ≤ 1) :
    Real.exp a₁ * Real.exp a₂ * Real.exp a₃ ≤ Real.exp 3 := by
  rw [← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

end OrientedLines.Analysis

open scoped Topology
open Finset Filter
namespace OrientedLines.Analysis
set_option maxHeartbeats 500000

theorem tendsto_exp_profile_rect (w₁ w₂ w₃ : ℂ) (t₁ t₂ t₃ : ℝ) :
    Tendsto (fun N : ℕ => ∑ a ∈ (range N) ×ˢ ((range N) ×ˢ (range N)),
      ((w₁^a.1 / a.1.factorial)*(w₂^a.2.1 / a.2.1.factorial)*(w₃^a.2.2 / a.2.2.factorial)) *
        ((t₁:ℂ)^a.1*(t₂:ℂ)^a.2.1*(t₃:ℂ)^a.2.2)) atTop
      (𝓝 (Complex.exp (w₁*t₁+w₂*t₂+w₃*t₃))) := by
  let f := fun (w : ℂ) (t : ℝ) (j : ℕ) => (w*t)^j / (j.factorial:ℂ)
  have ht (w : ℂ) (t : ℝ) : Tendsto (fun N : ℕ => ∑ j ∈ range N, f w t j) atTop (𝓝 (Complex.exp (w*t))) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (w*(t:ℂ))).tendsto_sum_nat
  have h := (ht w₁ t₁).mul ((ht w₂ t₂).mul (ht w₃ t₃))
  rw [Complex.exp_add,Complex.exp_add]
  simp only [mul_assoc] at *
  apply h.congr
  intro N
  rw [Finset.sum_mul,Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h₁ : f w₁ t₁ a * (∑ j ∈ range N, f w₂ t₂ j) = ∑ j ∈ range N, f w₁ t₁ a * f w₂ t₂ j := Finset.mul_sum _ _ _
  rw [← mul_assoc,h₁,Finset.sum_mul,Finset.sum_product]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [f,mul_pow,div_eq_mul_inv]
  ring
theorem hasSum_profile_factorial :
    HasSum (fun a : ℕ × ℕ × ℕ => (1:ℝ)/a.1.factorial/a.2.1.factorial/a.2.2.factorial)
      (Real.exp 3) := by
  have h : HasSum (fun j : ℕ => (1:ℝ)/j.factorial) (Real.exp 1) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [one_pow] using NormedSpace.expSeries_div_hasSum_exp (1:ℝ)
  have hnorm : Summable fun j : ℕ => ‖(1:ℝ)/j.factorial‖ := by
    simpa only [one_pow] using NormedSpace.norm_expSeries_div_summable (1:ℝ)
  have hh : HasSum (fun a : ℕ × ℕ => (1:ℝ)/a.1.factorial * (1/a.2.factorial)) (Real.exp 1 * Real.exp 1) :=
    h.mul h (summable_mul_of_summable_norm hnorm hnorm)
  have hp : HasSum (fun a : ℕ × ℕ × ℕ => (1:ℝ)/a.1.factorial * ((1/a.2.1.factorial)*(1/a.2.2.factorial)))
    (Real.exp 1 * (Real.exp 1 * Real.exp 1)) :=
    h.mul hh (summable_mul_of_summable_norm hnorm (hnorm.mul_norm hnorm))
  have he : Real.exp 3 = Real.exp 1 * (Real.exp 1 * Real.exp 1) := by
    rw [← Real.exp_add,← Real.exp_add]; norm_num
  rw [he]
  exact hp.congr_fun fun a => by
    simp only [div_eq_mul_inv,one_mul]
    ring

theorem norm_profile_term_le (w₁ w₂ w₃ : ℂ) (h₁ : ‖w₁‖≤1) (h₂ : ‖w₂‖≤1) (h₃ : ‖w₃‖≤1)
    (a : ℕ × ℕ × ℕ) :
    ‖(w₁^a.1 / a.1.factorial)*(w₂^a.2.1 / a.2.1.factorial)*(w₃^a.2.2 / a.2.2.factorial)‖≤
      (1:ℝ)/a.1.factorial/a.2.1.factorial/a.2.2.factorial := by
  simp only [norm_mul,norm_div,norm_pow,Complex.norm_natCast]
  have ha : ‖w₁‖^a.1≤1 := pow_le_one₀ (norm_nonneg _) h₁
  have hb : ‖w₂‖^a.2.1≤1 := pow_le_one₀ (norm_nonneg _) h₂
  have hc : ‖w₃‖^a.2.2≤1 := pow_le_one₀ (norm_nonneg _) h₃
  calc
    _ ≤ (1/(a.1.factorial:ℝ))*(1/(a.2.1.factorial:ℝ))*(1/(a.2.2.factorial:ℝ)) := by gcongr
    _ = _ := by ring


theorem hasSum_spatial_profile (w₁ w₂ w₃ : ℂ) (t₁ t₂ t₃ : ℝ)
    (h₁ : ‖w₁‖≤1) (h₂ : ‖w₂‖≤1) (h₃ : ‖w₃‖≤1)
    (ht₁ : |t₁|≤1) (ht₂ : |t₂|≤1) (ht₃ : |t₃|≤1) :
    HasSum (fun a : ℕ × ℕ × ℕ =>
      ((w₁^a.1 / a.1.factorial)*(w₂^a.2.1 / a.2.1.factorial)*(w₃^a.2.2 / a.2.2.factorial)) *
        ((t₁:ℂ)^a.1*(t₂:ℂ)^a.2.1*(t₃:ℂ)^a.2.2))
      (Complex.exp (w₁*t₁+w₂*t₂+w₃*t₃)) := by
  apply hasSum_of_subseq_of_summable _ _ (tendsto_exp_profile_rect w₁ w₂ w₃ t₁ t₂ t₃)
  · apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hasSum_profile_factorial.summable
    intro a
    rw [norm_mul]
    have hta : ‖(t₁:ℂ)^a.1*(t₂:ℂ)^a.2.1*(t₃:ℂ)^a.2.2‖ ≤ 1 := by
      simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
      have ha := pow_le_one₀ (abs_nonneg t₁) ht₁ (n:=a.1)
      have hb := pow_le_one₀ (abs_nonneg t₂) ht₂ (n:=a.2.1)
      have hc := pow_le_one₀ (abs_nonneg t₃) ht₃ (n:=a.2.2)
      calc
        _ ≤ (1:ℝ)*1*1 := by gcongr
        _ = 1 := by ring
    exact (mul_le_of_le_one_right (norm_nonneg _) hta).trans (norm_profile_term_le w₁ w₂ w₃ h₁ h₂ h₃ a)
  · have hpair : Tendsto (fun N : ℕ => (range N,range N)) atTop (atTop : Filter (Finset ℕ × Finset ℕ)) := by
      rw [← prod_atTop_atTop_eq]
      exact tendsto_finset_range.prodMk tendsto_finset_range
    have hprod : Tendsto (fun N : ℕ => (range N) ×ˢ (range N)) atTop atTop :=
      tendsto_finsetProd_atTop.comp hpair
    have hpair' : Tendsto (fun N : ℕ => (range N,range N ×ˢ range N)) atTop
      (atTop : Filter (Finset ℕ × Finset (ℕ × ℕ))) := by
      rw [← prod_atTop_atTop_eq]
      exact tendsto_finset_range.prodMk hprod
    exact tendsto_finsetProd_atTop.comp hpair'
end OrientedLines.Analysis
