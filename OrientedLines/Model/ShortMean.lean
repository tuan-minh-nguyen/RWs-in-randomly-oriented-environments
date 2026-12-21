module

public import OrientedLines.Model.DyadicTrace

/-! # The upper mean estimate and the trace at the fine scale -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

private theorem adjointSum_compare {l j : ℕ} {hν : 0 < ν} {a : Axis → ℝ}
    {m m' : StreamMultipliers dfix (2*Real.pi)} {E : ℝ}
    (h : ∀ x, dyadicEnergy l hν m a x ≤ dyadicEnergy j hν m' a x + E*(∑ i, x i^2)) :
    adjointSum l hν m a ≤ adjointSum j hν m' a + 6*E := by
  rw [adjointSum_eq_sum_energy,adjointSum_eq_sum_energy,
    show 6*E = ∑ _ : Axis, E*2 by simp; ring,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  let x := Sum.elim (Pi.single i 1 : Axis → ℝ) (Pi.single i 1 : Axis → ℝ)
  have hx : ∑ j, (x j)^2 = 2 := by
    simp [x,Fintype.sum_sum_type,Pi.single_apply]
    norm_num
  have h1 := h x
  rw [hx] at h1
  exact (sub_le_sub_right h1 2).trans_eq (by ring)

/-- Lemma 4.4 in a form which can be summed against Proposition 4.1.
The comparison of the two traces uses the upper cutoff on both cubes. -/
theorem exists_dyadic_trace_comparison (hdim : dfix = 2 ∨ dfix = 3)
    (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
    ∃ C S₀ : ℝ, 0 ≤ C ∧ 1 ≤ S₀ ∧
      ∀ (l n : ℕ) (ν : ℝ) (hν : 3 ≤ ν),
      let hd : 0 < dfix := by omega
      let hν₀ : 0 < ν := by linarith
      let S := dyadicDiffusivity hd hν₀ l
      let δ := dyadicDefect hd hν₀ l
      let a := lineWeights dfix S ν
      let m := dyadicMultipliers dfix (dyadicDiffusivity_pos hd hν₀ l) hν₀ (l+n)
      let b := meanStepB dfix S ν n
      let E := C*(b+meanStepT dfix S ν+δ/ν^2)
      S₀ ≤ S → dyadicRange dfix c₀ C₀ S ν l → δ ≤ 1 → b ≤ 1 →
      (∀ x, dyadicEnergy (l+n) hν₀ m a x ≤ (1+(δ+E))*(∑ i,x i^2)) ∧
      adjointSum (l+n) hν₀ m a ≤ adjointSum l hν₀ m a ∧
      adjointSum l hν₀ m a ≤ δ+6*E := by
  obtain ⟨e⟩ := nonempty_lineIndex_equiv_nat (dfix:=dfix) (by omega)
  obtain ⟨C,S₀,hC,hS₀,hm⟩ :=
    exists_dyadic_mean_comparison_constant e hdim c₀ (C₀+Real.pi) hc₀ (by positivity)
  refine ⟨C,S₀,hC,hS₀,?_⟩
  intro l n ν hν hd hν₀ S δ a m b E hlarge hrange hδ hb
  have hs := dyadicDiffusivity_ge hd hν₀ l
  have hs₀ := dyadicDiffusivity_pos hd hν₀ l
  let m₀ := dyadicMultipliers dfix hs₀ hν₀ l
  have hc := dyadic_canonical hd hν₀ l hs₀
  have ha := lineWeights_pos dfix hs₀ hν₀
  have hlog := log_dyadic_cutoff_le (l:=l) (n:=n) (R:=2^l) (dfix:=dfix) rfl hC₀ hν hs
    (by push_cast; exact hrange.2) hb
  have hcomp := hm (dyadicBox (l+n)) (dyadicBox l) l n (fun _ => rfl) (fun _ => rfl)
    S ν hν hs hlarge hrange.1 hlog hc.1 hc.2 hδ
  have h₁ (x) : dyadicEnergy (l+n) hν₀ m a x ≤ dyadicEnergy l hν₀ m a x := (hcomp x).1
  have h₂ (x) : dyadicEnergy l hν₀ m a x ≤ dyadicEnergy l hν₀ m₀ a x + E*(∑ i,x i^2) :=
    (hcomp x).2
  refine ⟨?_,?_,?_⟩
  · intro x
    have h := ((normalized_mean_matrix_bounds (dyadicBox l) (dyadicBox_pos l) hν₀ m₀ a
      ha hc.1 hc.2).2.1 x).2
    rw [dot_expected_normalizedCoarseMatrix (dyadicBox l) (dyadicBox_pos l) hν₀ m₀ a x] at h
    change dyadicEnergy l hν₀ m₀ a x ≤ (1+δ)*(∑ i,x i^2) at h
    exact (h₁ x).trans ((h₂ x).trans ((add_le_add_left h _).trans_eq (by ring)))
  · simpa using adjointSum_compare (E:=0) (j:=l) (m':=m) (l:=l+n) (hν:=hν₀) (m:=m)
      (a:=a) (by simpa using h₁)
  · have hh := adjointSum_compare h₂
    rw [adjointSum_eq_defect l hν₀ m₀ a ha hc] at hh
    exact hh

end OrientedLines
