module

public import OrientedLines.Model.WideNormalization
public import OrientedLines.Model.WideScale

/-! # Proposition 4.2, the wide comparison from the upper trial estimate -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S T ν : ℝ}

private theorem exists_wide_threshold {K Cstar : ℝ} (hK : 0 < K) (hstar : 0 < Cstar) :
    ∃ ν₀ : ℝ, 3 ≤ ν₀ ∧ ∀ {S ν : ℝ} {n : ℕ}, ν₀ ≤ ν → ν ≤ S →
      ∀ dfix : ℕ, (n:ℝ)*Real.log 2 ≤ wideGap dfix S →
      let b := meanStepB dfix S ν n
      let t := meanStepT dfix S ν
      Cstar*meanStepF dfix S ν ≤ 1 ∧ b ≤ 1/2 ∧
      b^2+Real.sqrt t ≤ 17*wideRate dfix S ν ∧ K*(b^2+Real.sqrt t) ≤ 1/2 := by
  let η := min (1/64:ℝ) (1/(34*K))
  have hη : 0 < η := by unfold η; positivity
  have h := tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/4)
  obtain ⟨A,hA⟩ := eventually_atTop.1 ((tendsto_order.1 h).2 η hη)
  refine ⟨max 3 (max (2*Cstar) A),le_max_left _ _,?_⟩
  intro S ν n hlarge hs dfix hh b t
  have hν : 3 ≤ ν := (le_max_left _ _).trans hlarge
  have hν₀ : 0 < ν := by linarith
  have h₁ : 2*Cstar ≤ ν := (le_max_left _ _).trans ((le_max_right _ _).trans hlarge)
  have h₂ : A ≤ S := (le_max_right _ _).trans ((le_max_right _ _).trans (hlarge.trans hs))
  have h3 : Cstar*meanStepF dfix S ν ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (meanStepF_bounds dfix hν hs).2 hstar.le).trans ?_
    rw [← mul_assoc,← div_eq_mul_inv,div_le_iff₀ hν₀]
    linarith
  obtain ⟨ht,hw⟩ := wideRate_bounds dfix hν hs
  have hw' : wideRate dfix S ν ≤ η := hw.trans (by rw [neg_div]; exact (hA S h₂).le)
  have hb : b^2 ≤ 16*wideRate dfix S ν := meanStepB_sq_le_wideRate dfix hν hs hh
  have he : b^2+Real.sqrt t ≤ 17*wideRate dfix S ν := by
    change Real.sqrt t ≤ wideRate dfix S ν at ht
    linarith only [hb,ht]
  refine ⟨h3,?_,he,?_⟩
  · have hw₁ : wideRate dfix S ν ≤ 1/64 := hw'.trans (min_le_left _ _)
    nlinarith only [hw₁,hb]
  · have hw₂ : wideRate dfix S ν ≤ 1/(34*K) := hw'.trans (min_le_right _ _)
    have h4 := (le_div_iff₀ (by positivity : 0 < 34*K)).mp hw₂
    linarith only [mul_le_mul_of_nonneg_left he hK.le,h4]

/-- In the full range of (wide) the only outstanding input here is the
one-sided trial-energy inequality of Lemma 4.6 for gaps where the linear
bound from Lemma 4.4 is too large. -/
theorem proposition_4_2_wide_of_trial (hdim : dfix = 2 ∨ dfix = 3)
    (c₀ C₀ Cstar K : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hstar : 0 < Cstar) (hK : 0 < K) :
    ∃ ν₀ C : ℝ, 3 ≤ ν₀ ∧ 0 < C ∧ ∀ {ν : ℝ} (hν : 0 < ν), ν₀ ≤ ν → ∀ l n : ℕ,
      let hd : 0 < dfix := by omega
      let S := dyadicDiffusivity hd hν l
      let T := dyadicDiffusivity hd hν (l+n)
      let a := lineWeights dfix S ν
      let m := dyadicMultipliers dfix (dyadicDiffusivity_pos hd hν l) hν (l+n)
      let b := meanStepB dfix S ν n
      let t := meanStepT dfix S ν
      dyadicRange dfix c₀ C₀ S ν l → dyadicDefect hd hν l ≤ Cstar*meanStepF dfix S ν →
      (n:ℝ)*Real.log 2 ≤ wideGap dfix S →
      (800*(b^2+Real.sqrt t) < b → ReferenceUpper (l+n) hν m a b (K*(b^2+Real.sqrt t))) →
      |T/S-1-b|+dyadicDefect hd hν (l+n) ≤ C*wideRate dfix S ν := by
  obtain ⟨D,S₀,hD,_,hmean⟩ := lemma_4_6_mean_range hdim c₀ C₀ Cstar hc₀ hC₀ hstar
  obtain ⟨G,hG,hnorm⟩ := exists_wide_normalization_constant
  obtain ⟨ν₀,h₀,hsmall⟩ := exists_wide_threshold (add_pos hD hK) hstar
  refine ⟨max ν₀ S₀,16*(D+K)*17+G,h₀.trans (le_max_left _ _),by positivity,?_⟩
  intro ν hν₀ hlarge l n hd S T a m b t hrange hδ hh htrial
  have hν : 3 ≤ ν := h₀.trans ((le_max_left _ _).trans hlarge)
  have hs : ν ≤ S := dyadicDiffusivity_ge hd hν₀ l
  have hb : 0 ≤ b := meanStepB_nonneg dfix n hν hs
  obtain ⟨hd',hb',he,hsmall'⟩ := hsmall ((le_max_left _ _).trans hlarge) hs dfix hh
  let E := b^2+Real.sqrt t
  have hE : 0 ≤ E := by unfold E; positivity
  have hu : ReferenceUpper (l+n) hν₀ m a b ((D+K)*E) := by
    rcases le_or_gt b (800*E) with h|h
    · have hM := hmean l n ν hν ((le_max_right _ _).trans (hlarge.trans hs)) hrange
        (hδ.trans hd') (hb'.trans (by norm_num)) hδ h
      exact referenceUpper_of_norm (hM.trans
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hK.le) hE))
    · intro x
      exact (htrial h x).trans (add_le_add_right (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hD.le) hE)
        (Finset.sum_nonneg fun _ _ => sq_nonneg _)) _)
  have h1 := hnorm hdim (l+n) S ν b ((D+K)*E) (by linarith) hs hb hb' (by positivity) hsmall' hu
  refine h1.trans ?_
  have ht := (wideRate_bounds dfix hν hs).1
  change E ≤ 17*wideRate dfix S ν at he
  linarith only [mul_le_mul_of_nonneg_left he (add_pos hD hK).le,
    mul_le_mul_of_nonneg_left ht hG]

/-- Both dimensions of (wide) in the range where Lemma 4.4 controls b,
with no additional trial estimate. -/
theorem proposition_4_2_wide_mean_range (hdim : dfix = 2 ∨ dfix = 3)
    (c₀ C₀ Cstar : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hstar : 0 < Cstar) :
    ∃ ν₀ C : ℝ, 3 ≤ ν₀ ∧ 0 < C ∧ ∀ {ν : ℝ} (hν : 0 < ν), ν₀ ≤ ν → ∀ l n : ℕ,
      let hd : 0 < dfix := by omega
      let S := dyadicDiffusivity hd hν l
      let T := dyadicDiffusivity hd hν (l+n)
      let b := meanStepB dfix S ν n
      let t := meanStepT dfix S ν
      dyadicRange dfix c₀ C₀ S ν l → dyadicDefect hd hν l ≤ Cstar*meanStepF dfix S ν →
      (n:ℝ)*Real.log 2 ≤ wideGap dfix S → b ≤ 800*(b^2+Real.sqrt t) →
      |T/S-1-b|+dyadicDefect hd hν (l+n) ≤ C*wideRate dfix S ν := by
  obtain ⟨ν₀,C,h₀,hC,h⟩ := proposition_4_2_wide_of_trial hdim c₀ C₀ Cstar 1 hc₀ hC₀ hstar zero_lt_one
  refine ⟨ν₀,C,h₀,hC,?_⟩
  intro ν hν hlarge l n hd S T b t hrange hδ hh hb
  exact h hν hlarge l n hrange hδ hh fun ht => (not_lt_of_ge hb ht).elim

end OrientedLines
