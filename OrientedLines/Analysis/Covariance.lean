module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# The limiting covariance of `(covlim)`

Lemma 6.2 turns the spatial asymptotics `(asym)`,

`s̄_{R,*}(D_R)/(log R)^γ → (3/π)^{2/3}`  (two oriented directions),
`s̄_{R,*}(D_R)/√(log R) → 2/√π`  (three),

into the limit `(covlim)` along the time scales, because `log R_n/log T_n → 1/2`. That step is
a composition of limits, and the constants it produces are exactly the entries of `Σ`:

`(3/π)^{2/3}·(1/2)^{2/3} = (3/(2π))^{2/3)}`,  `(2/√π)·(1/2)^{1/2} = √(2/π)`.

Both the composition and the two constants are proved here.

## Main results

* `OrientedLines.Analysis.tendsto_div_rpow_of_tendsto`: the composition of limits.
* `OrientedLines.Analysis.covlim_two`: the constant for two oriented directions.
* `OrientedLines.Analysis.covlim_three`: the constant for three.
-/

@[expose] public section

namespace OrientedLines.Analysis

open Filter Topology

/-- **the composition of limits of `(covlim)`**: rescaling the denominator from `L` to `M`
multiplies the limit by the limit of `(L/M)^γ`. -/
theorem tendsto_div_rpow_of_tendsto {γ A r : ℝ} (hr : 0 < r)
    {x L M : ℕ → ℝ} (hL : ∀ n, 0 < L n) (hM : ∀ n, 0 < M n)
    (hx : Tendsto (fun n => x n / L n ^ γ) atTop (𝓝 A))
    (hratio : Tendsto (fun n => L n / M n) atTop (𝓝 r)) :
    Tendsto (fun n => x n / M n ^ γ) atTop (𝓝 (A * r ^ γ)) := by
  have hpow : Tendsto (fun n => (L n / M n) ^ γ) atTop (𝓝 (r ^ γ)) :=
    (Real.continuousAt_rpow_const r γ (Or.inl (ne_of_gt hr))).tendsto.comp hratio
  have hprod := hx.mul hpow
  refine hprod.congr fun n => ?_
  have hLn := hL n
  have hMn := hM n
  rw [Real.div_rpow hLn.le hMn.le]
  field_simp

/-- **the constant for two oriented directions**. -/
theorem covlim_two :
    (3 / Real.pi) ^ ((2:ℝ) / 3) * ((1:ℝ) / 2) ^ ((2:ℝ) / 3)
      = (3 / (2 * Real.pi)) ^ ((2:ℝ) / 3) := by
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  rw [← Real.mul_rpow (by positivity) (by norm_num)]
  congr 1
  field_simp

/-- **the constant for three oriented directions**. -/
theorem covlim_three :
    2 / Real.sqrt Real.pi * ((1:ℝ) / 2) ^ ((1:ℝ) / 2) = Real.sqrt (2 / Real.pi) := by
  have hpi : (0:ℝ) < Real.pi := Real.pi_pos
  have hspi : 0 < Real.sqrt Real.pi := Real.sqrt_pos.2 hpi
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.2 (by norm_num)
  have hs2sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  rw [show ((1:ℝ) / 2) ^ ((1:ℝ) / 2) = Real.sqrt (1 / 2) from (Real.sqrt_eq_rpow _).symm,
    show (1:ℝ) / 2 = (2:ℝ)⁻¹ from by norm_num, Real.sqrt_inv,
    Real.sqrt_div (by norm_num : (0:ℝ) ≤ 2) Real.pi]
  field_simp
  linarith [hs2sq]

end OrientedLines.Analysis
