module

public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.LiminfLimsup
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# The union bound of `(spmax)` and `(onespmax)`

Step 2 of Lemma 6.2 and Step 3 of Section 6.3 both remove the corrector in space by the same
argument: a pointwise tail bound holds at every site, *taking a union over the sites of the
relevant projection of the ball* turns it into a bound on the maximum, and the cardinality of
that projection is the factor in front.

This file proves the step in that form, and records the two-sided tail that the manuscript
reaches by applying its one-sided bound to the field and to its negative.

## Main results

* `OrientedLines.Analysis.measureReal_biUnion_le_card_mul`: the union bound.
* `OrientedLines.Analysis.measureReal_abs_gt_le`: the two-sided tail from the one-sided one.
* `OrientedLines.Analysis.measureReal_le_integral_div`: Chebyshev at a fixed moment.
* `OrientedLines.Analysis.limsup_measureReal_le_of_subset`: the step `(exitbound)` takes.
-/

@[expose] public section

namespace OrientedLines.Analysis

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- **the union bound**: if every one of finitely many events has probability at most `b`,
their union has probability at most the number of them times `b`. -/
theorem measureReal_biUnion_le_card_mul {ι : Type*} (s : Finset ι) (A : ι → Set Ω) {b : ℝ}
    (hb : ∀ i ∈ s, μ.real (A i) ≤ b) :
    μ.real (⋃ i ∈ s, A i) ≤ s.card * b := by
  refine (measureReal_biUnion_finset_le s A).trans ?_
  calc ∑ i ∈ s, μ.real (A i) ≤ ∑ _i ∈ s, b := Finset.sum_le_sum hb
    _ = s.card * b := by rw [Finset.sum_const, nsmul_eq_mul]

/-- **the two-sided tail**: a bound on the upper tail of a field and of its negative bounds the
tail of its absolute value. -/
theorem measureReal_abs_gt_le [IsFiniteMeasure μ] {X : Ω → ℝ} {z b : ℝ}
    (hpos : μ.real {ω | z < X ω} ≤ b) (hneg : μ.real {ω | z < -X ω} ≤ b) :
    μ.real {ω | z < |X ω|} ≤ 2 * b := by
  have hsub : {ω | z < |X ω|} ⊆ {ω | z < X ω} ∪ {ω | z < -X ω} := by
    intro ω hω
    rcases abs_cases (X ω) with ⟨heq, _⟩ | ⟨heq, _⟩
    · left
      simpa [heq] using hω
    · right
      simpa [heq] using hω
  refine (measureReal_mono hsub).trans ?_
  refine (measureReal_union_le _ _).trans ?_
  linarith

/-! ### Chebyshev at a fixed moment -/

/-- **Chebyshev's inequality at the `k`-th absolute moment**, which is how `(spmax)` converts
the cell moment bound of `(maxmom)` into a tail bound before the union over the sites. -/
theorem measureReal_le_integral_div [IsFiniteMeasure μ] {X : Ω → ℝ} {z : ℝ}
    (hz : 0 < z) (k : ℕ)
    (hX : Integrable (fun ω => |X ω| ^ k) μ) :
    μ.real {ω | z ≤ |X ω|} ≤ (∫ ω, |X ω| ^ k ∂μ) / z ^ k := by
  have hzk : (0:ℝ) < z ^ k := by positivity
  have hsub : {ω | z ≤ |X ω|} ⊆ {ω | z ^ k ≤ |X ω| ^ k} := by
    intro ω hω
    exact pow_le_pow_left₀ hz.le hω k
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (μ := μ) (f := fun ω => |X ω| ^ k) (ae_of_all _ fun ω => by positivity) hX (z ^ k)
  have hmono : μ.real {ω | z ≤ |X ω|} ≤ μ.real {ω | z ^ k ≤ |X ω| ^ k} :=
    measureReal_mono hsub
  rw [le_div_iff₀ hzk]
  calc μ.real {ω | z ≤ |X ω|} * z ^ k ≤ μ.real {ω | z ^ k ≤ |X ω| ^ k} * z ^ k :=
        mul_le_mul_of_nonneg_right hmono hzk.le
    _ = z ^ k * μ.real {ω | z ^ k ≤ |X ω| ^ k} := by ring
    _ ≤ ∫ ω, |X ω| ^ k ∂μ := hmarkov

/-! ### The exit bound `(exitbound)` -/

/-- **`(exitbound)`**: an inclusion of events at every scale passes to the upper limits of
their probabilities, which is the step by which the exit time of the walk is controlled by the
maximum of the martingale. -/
theorem limsup_measureReal_le_of_subset [IsProbabilityMeasure μ] {A B : ℕ → Set Ω}
    (h : ∀ n, A n ⊆ B n) :
    Filter.limsup (fun n => μ.real (A n)) Filter.atTop
      ≤ Filter.limsup (fun n => μ.real (B n)) Filter.atTop := by
  refine Filter.limsup_le_limsup (Filter.Eventually.of_forall fun n => measureReal_mono (h n))
    ?_ ?_
  · exact Filter.isCoboundedUnder_le_of_le Filter.atTop (x := 0)
      (fun _ => measureReal_nonneg)
  · exact Filter.isBoundedUnder_of ⟨1, fun n => measureReal_le_one⟩

end OrientedLines.Analysis
