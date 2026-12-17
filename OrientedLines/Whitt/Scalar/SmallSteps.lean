-- Ported to the Lean module system from RWs-in-square-ice, SquareIce/Probability/Whitt/Scalar/SmallSteps.lean.
module

public import OrientedLines.Whitt.Scalar.MartingaleCLT

/-!
# The largest increment under the conditional Lindeberg condition

Fix a positive threshold. We sum the squared increments above this threshold
only while the sum of their conditional expectations, including the current
term, stays below a deterministic bound. We can decide whether to include
each term before observing that increment.
-/

@[expose] public section

open MeasureTheory Filter ProbabilityTheory
open scoped Topology

namespace OrientedLines.Whitt.Scalar.MartDiffArray

variable {Ω : Type*} {m : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]

private lemma sum_until_le (x : ℕ → ℝ) (hx : ∀ j, 0 ≤ x j) {δ : ℝ} (hδ : 0 ≤ δ)
    (k : ℕ) :
    (∑ i ∈ Finset.range k, if (∑ j ∈ Finset.range (i + 1), x j) ≤ δ then x i else 0) ≤ δ := by
  induction k with
  | zero => simpa using hδ
  | succ k ih =>
    by_cases hk : (∑ j ∈ Finset.range (k + 1), x j) ≤ δ
    · refine le_trans (Finset.sum_le_sum fun i _ ↦ ?_) hk
      split_ifs <;> first | exact le_rfl | exact hx i
    · rw [Finset.sum_range_succ, if_neg hk, add_zero]
      exact ih

private lemma measure_largeStep_le (A : MartDiffArray P) (n : ℕ) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) :
    P.real {ω | ∃ i < A.k n, ε < |A.d n i ω|} ≤
      P.real {ω | δ ≤ dist (A.lindeberg n ε ω) 0} + δ / ε ^ 2 := by
  let D (i : ℕ) := {ω | ε < |A.d n i ω|}.indicator (fun ω ↦ A.d n i ω ^ 2)
  let V (i : ℕ) := P[D i | A.𝓕 n i]
  let G (i : ℕ) := {ω | ∑ j ∈ Finset.range (i + 1), V j ω ≤ δ}
  let S (ω : Ω) := ∑ i ∈ Finset.range (A.k n), (G i).indicator (D i) ω
  have hd (i) : Integrable (D i) P := (A.integrable_sq n i).indicator
    (measurableSet_lt measurable_const (A.measurable_d n i).abs)
  have hd0 (i) (ω) : 0 ≤ D i ω := Set.indicator_nonneg (fun _ _ ↦ sq_nonneg _) ω
  have hv : ∀ᵐ ω ∂P, ∀ i, 0 ≤ V i ω :=
    ae_all_iff.mpr fun i ↦ condExp_nonneg (ae_of_all _ (hd0 i))
  have hg (i) : MeasurableSet[A.𝓕 n i] (G i) := by
    have hm : Measurable[A.𝓕 n i] (fun ω ↦ ∑ j ∈ Finset.range (i + 1), V j ω) := by
      refine Finset.measurable_sum _ fun j hj ↦ ?_
      have hji : j ≤ i := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
      exact stronglyMeasurable_condExp.measurable.mono ((A.𝓕 n).mono hji) le_rfl
    exact hm measurableSet_Iic
  have hg' (i) : MeasurableSet (G i) := (A.𝓕 n).le i _ (hg i)
  have hs : Integrable S P := integrable_finsetSum _ fun i _ ↦ (hd i).indicator (hg' i)
  have hs0 (i) (ω) : 0 ≤ (G i).indicator (D i) ω :=
    Set.indicator_nonneg (fun _ _ ↦ hd0 i _) ω
  have hmean : (∫ ω, S ω ∂P) ≤ δ := by
    have he (i) : (∫ ω, (G i).indicator (D i) ω ∂P) =
        ∫ ω, (G i).indicator (V i) ω ∂P := by
      rw [integral_indicator (hg' i), integral_indicator (hg' i)]
      exact (setIntegral_condExp ((A.𝓕 n).le i) (hd i) (hg i)).symm
    unfold S
    rw [integral_finsetSum _ (fun i _ ↦ (hd i).indicator (hg' i))]
    simp_rw [he]
    rw [← integral_finsetSum _ (fun i _ ↦ integrable_condExp.indicator (hg' i))]
    refine le_trans (integral_mono_ae
      (integrable_finsetSum _ (fun i _ ↦ integrable_condExp.indicator (hg' i)))
      (integrable_const δ) ?_) (by simp)
    filter_upwards [hv] with ω hω
    simpa only [G, Set.indicator, Set.mem_ofPred_eq] using
      sum_until_le (fun j ↦ V j ω) hω hδ.le (A.k n)
  let U : Set Ω := {ω | δ ≤ dist (A.lindeberg n ε ω) 0} ∪ {ω | ε ^ 2 ≤ S ω}
  have hsub : {ω | ∃ i < A.k n, ε < |A.d n i ω|} ≤ᵐ[P] U := by
    filter_upwards [hv] with ω hω
    rintro ⟨i, hi, hbig⟩
    by_cases h : δ ≤ dist (A.lindeberg n ε ω) 0
    · exact Or.inl h
    right
    have hm : ω ∈ G i := by
      rw [Real.dist_eq, sub_zero] at h
      refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (show i + 1 ≤ A.k n from hi)) (fun j _ _ ↦ hω j)) ?_
      exact (le_abs_self _).trans (not_le.mp h).le
    refine le_trans ?_ (Finset.single_le_sum (f := fun j ↦ (G j).indicator (D j) ω)
      (fun j _ ↦ hs0 j ω) (Finset.mem_range.mpr hi))
    rw [Set.indicator_of_mem hm, show D i ω = A.d n i ω ^ 2 from
      Set.indicator_of_mem (show ω ∈ {x | ε < |A.d n i x|} from hbig) _, ← sq_abs (A.d n i ω)]
    exact pow_le_pow_left₀ hε.le hbig.le 2
  refine (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)).trans
    ((measureReal_union_le _ _).trans (add_le_add le_rfl ?_))
  rw [le_div_iff₀ (sq_pos_of_pos hε), mul_comm]
  have hs' : 0 ≤ᵐ[P] S := ae_of_all _ fun ω ↦ Finset.sum_nonneg fun i _ ↦ hs0 i ω
  exact (mul_meas_ge_le_integral_of_nonneg hs' hs _).trans hmean

/-- Under the conditional Lindeberg condition, the largest absolute increment
of each row converges to zero in probability. -/
theorem smallSteps_of_lindeberg (A : MartDiffArray P)
    (hL : ∀ ε, 0 < ε → TendstoInMeasure P (fun n ↦ A.lindeberg n ε) atTop 0) :
    ∀ ε : ℝ, 0 < ε →
      Tendsto (fun n ↦ P {ω | ∃ i < A.k n, ε < |A.d n i ω|}) atTop (𝓝 0) := by
  intro ε hε
  rw [← ENNReal.tendsto_toReal_zero_iff (fun _ ↦ measure_ne_top _ _)]
  refine tendsto_order.mpr ⟨fun b hb ↦ Eventually.of_forall fun _ ↦
    hb.trans_le ENNReal.toReal_nonneg, fun b hb ↦ ?_⟩
  let δ := b / 2 * ε ^ 2
  have hδ : 0 < δ := by unfold δ; positivity
  have h := tendstoInMeasure_iff_measureReal_dist.mp (hL ε hε) δ hδ
  filter_upwards [h.eventually (gt_mem_nhds (half_pos hb))] with n hn
  refine (measure_largeStep_le A n hε hδ).trans_lt ?_
  rw [show δ / ε ^ 2 = b / 2 from mul_div_cancel_right₀ _ (by positivity)]
  exact (add_lt_add_left hn _).trans_eq (add_halves b)

end OrientedLines.Whitt.Scalar.MartDiffArray
