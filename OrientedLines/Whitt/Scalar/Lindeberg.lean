-- Ported to the Lean module system from RWs-in-square-ice, SquareIce/Probability/Whitt/Scalar/Lindeberg.lean.
module

public import OrientedLines.Whitt.Scalar.MartingaleCLT

/-!
# Conditional Lindeberg condition from the maximal squared increment

For each threshold, we stop the sum of the squared increments above the
threshold at the first such increment. Its expectation is bounded by the
expectation of the maximal squared increment. Until that first exceedance,
the conditional expectations in the stopped sum agree with those in the
conditional Lindeberg sum.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace OrientedLines.Whitt.Scalar.MartDiffArray

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsFiniteMeasure P]
  (A : MartDiffArray P)

private lemma first_sum_le_maxSq {d : ℕ → ℝ} {y ε : ℝ} {k : ℕ}
    (hy : 0 ≤ y) (hb : ∀ i, i < k → d i ^ 2 ≤ y) (w : ℕ → ℝ)
    (hw : ∀ i, w i = if (∀ j < i, |d j| ≤ ε) ∧ ε < |d i| then d i ^ 2 else 0) :
    ∑ i ∈ Finset.range k, w i ≤ y := by
  by_cases h : ∃ i < k, (∀ j < i, |d j| ≤ ε) ∧ ε < |d i|
  · obtain ⟨i, hi, hfirst⟩ := h
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_range.mpr hi), hw i, if_pos hfirst]
    · exact hb i hi
    intro j _ hji
    rw [hw, if_neg]
    intro hj
    rcases lt_or_gt_of_ne hji with hlt | hgt
    · exact hj.2.not_ge (hfirst.1 j hlt)
    · exact hfirst.2.not_ge (hj.1 i hgt)
  · rw [Finset.sum_eq_zero]
    · exact hy
    intro i hi
    rw [hw, if_neg (fun he => h ⟨i, Finset.mem_range.mp hi, he⟩)]

/-- We may take any integrable nonnegative upper bound `Y n` on the
squared increments in row `n`. In particular we may take the maximum. -/
theorem lindeberg_of_maxSq {Y : ℕ → Ω → ℝ}
    (hY : ∀ n, Integrable (Y n) P) (h0 : ∀ n, 0 ≤ᵐ[P] Y n)
    (hbound : ∀ n i, i < A.k n → (fun ω => A.d n i ω ^ 2) ≤ᵐ[P] Y n)
    (hlim : Tendsto (fun n => ∫ ω, Y n ω ∂P) atTop (𝓝 0)) :
    ∀ ε, 0 < ε → TendstoInMeasure P (fun n => A.lindeberg n ε) atTop 0 := by
  intro ε hε
  rw [tendstoInMeasure_iff_measureReal_dist]
  intro δ hδ
  let c := min δ (ε ^ 2)
  have hc : 0 < c := lt_min hδ (sq_pos_of_pos hε)
  have hlim' := (hlim.add hlim).div_const c
  rw [zero_add, zero_div] at hlim'
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n => ?_) hlim'
  let G (i : ℕ) := {ω | ∀ j < i, |A.d n j ω| ≤ ε}
  let D (i : ℕ) := {ω | ε < |A.d n i ω|}.indicator (fun ω => A.d n i ω ^ 2)
  let W (i : ℕ) := (G i).indicator (D i)
  let T (ω : Ω) := ∑ i ∈ Finset.range (A.k n), (P[W i | A.𝓕 n i]) ω
  have hg (i : ℕ) : MeasurableSet[A.𝓕 n i] (G i) := by
    unfold G
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro j
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro hj
    let _ := A.𝓕 n i
    exact measurableSet_le (((A.adapted n j).mono ((A.𝓕 n).mono hj)).measurable.abs)
      measurable_const
  have hd (i) : Integrable (D i) P :=
    (A.integrable_sq n i).indicator (measurableSet_lt measurable_const (A.measurable_d n i).abs)
  have hw (i) : Integrable (W i) P :=
    (hd i).indicator ((A.𝓕 n).le i _ (hg i))
  have ht : Integrable T P := integrable_finsetSum _ fun _ _ => integrable_condExp
  have ht0 : 0 ≤ᵐ[P] T := by
    have hpos (i) : 0 ≤ᵐ[P] P[W i | A.𝓕 n i] :=
      condExp_nonneg (ae_of_all _ fun ω => Set.indicator_nonneg
        (fun x _ => Set.indicator_nonneg (fun _ _ => sq_nonneg _) x) ω)
    filter_upwards [ae_all_iff.mpr hpos] with ω hω
    exact Finset.sum_nonneg fun i _ => hω i
  have hb : ∀ᵐ ω ∂P, ∀ i < A.k n, A.d n i ω ^ 2 ≤ Y n ω :=
    ae_all_iff.mpr fun i => ae_all_iff.mpr (hbound n i)
  have htY : (∫ ω, T ω ∂P) ≤ ∫ ω, Y n ω ∂P := by
    unfold T
    rw [integral_finsetSum _ (fun _ _ => integrable_condExp)]
    simp_rw [integral_condExp ((A.𝓕 n).le _)]
    rw [← integral_finsetSum _ (fun i _ => hw i)]
    refine integral_mono_ae (integrable_finsetSum _ (fun i _ => hw i)) (hY n) ?_
    filter_upwards [hb, h0 n] with ω hω hy
    refine first_sum_le_maxSq (d := fun i => A.d n i ω) (ε := ε) hy hω (fun i => W i ω) ?_
    intro i
    simp only [W, D, G, Set.indicator, Set.mem_ofPred_eq, ite_and]
  have hsub : {ω | δ ≤ dist (A.lindeberg n ε ω) (0 : ℝ)} ≤ᵐ[P]
      {ω | c ≤ T ω + Y n ω} := by
    have heq (i) : P[W i | A.𝓕 n i] =ᵐ[P] (G i).indicator (P[D i | A.𝓕 n i]) :=
      condExp_indicator (hd i) (hg i)
    filter_upwards [ae_all_iff.mpr heq, ht0, h0 n, hb, A.lindeberg_nonneg n ε]
      with ω he htω hy hω hL
    intro h
    change δ ≤ dist (A.lindeberg n ε ω) (0 : ℝ) at h
    change c ≤ T ω + Y n ω
    by_cases hbig : ε ^ 2 ≤ Y n ω
    · exact (min_le_right _ _).trans (hbig.trans (le_add_of_nonneg_left htω))
    have hgω (i : ℕ) (hi : i < A.k n) : ω ∈ G i := by
      intro j hj
      by_contra! hx
      apply hbig
      refine le_trans ?_ (hω j (hj.trans hi))
      rw [← sq_abs (A.d n j ω)]
      exact pow_le_pow_left₀ hε.le hx.le 2
    have hT : T ω = A.lindeberg n ε ω := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [he i, Set.indicator_of_mem (hgω i (Finset.mem_range.mp hi))]
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hL] at h
    rw [hT]
    exact (min_le_left _ _).trans (h.trans (le_add_of_nonneg_right hy))
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae hsub)) ?_
  rw [le_div_iff₀ hc, mul_comm]
  have hsum : 0 ≤ᵐ[P] T + Y n := by
    filter_upwards [ht0, h0 n] with ω htω hy
    exact add_nonneg htω hy
  refine (mul_meas_ge_le_integral_of_nonneg hsum (ht.add (hY n)) c).trans ?_
  rw [integral_add' ht (hY n)]
  exact add_le_add_left htY _

end OrientedLines.Whitt.Scalar.MartDiffArray
