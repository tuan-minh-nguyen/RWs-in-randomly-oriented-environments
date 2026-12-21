module

public import OrientedLines.Model.ReferenceMean

/-! # Changing normalization in the wide comparison -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S T ν : ℝ}

private theorem reference_product_error {w r e G G' z : ℝ}
    (hw : 1 ≤ w) (hw' : w ≤ 2) (hr : 0 ≤ r) (he : 0 ≤ e) (he' : e ≤ 1)
    (h₁ : G ≤ w+e) (h₂ : r ≤ w⁻¹+e) (h₃ : |G'-G| ≤ z) :
    r*G'-1 ≤ 4*e+2*z := by
  have hw₀ := zero_lt_one.trans_le hw
  have hi := inv_le_one_of_one_le₀ hw
  have h4 := mul_le_mul_of_nonneg_left h₁ hr
  have h5 := mul_le_mul_of_nonneg_right h₂ (by positivity : 0 ≤ w+e)
  have h6 : (w⁻¹+e)*(w+e) ≤ 1+4*e := by
    rw [add_mul,mul_add,inv_mul_cancel₀ hw₀.ne']
    linarith only [mul_le_mul_of_nonneg_right hi he,mul_le_mul_of_nonneg_left hw' he,
      mul_le_of_le_one_right he he']
  have hz := (abs_nonneg _).trans h₃
  have h7 := mul_le_mul_of_nonneg_left (abs_le.mp h₃).2 hr
  have h8 := mul_le_mul_of_nonneg_right (show r ≤ 2 by linarith) hz
  linarith only [h4,h5,h6,h7,h8]

/-- A one-sided reference estimate controls the new effective coefficient
and the full trace defect, including the change of Fourier parameter. -/
theorem exists_wide_normalization_constant :
    ∃ G : ℝ, 0 ≤ G ∧ ∀ {dfix : ℕ} (hdim : dfix = 2 ∨ dfix = 3) (l : ℕ)
      (S ν b e : ℝ) (hν : 1 ≤ ν) (hs : ν ≤ S),
      let hd : 0 < dfix := by omega
      let hν₀ : 0 < ν := zero_lt_one.trans_le hν
      let T := dyadicDiffusivity hd hν₀ l
      let a := lineWeights dfix S ν
      let m := dyadicMultipliers dfix (hν₀.trans_le hs) hν₀ l
      0 ≤ b → b ≤ 1/2 → 0 ≤ e → e ≤ 1/2 → ReferenceUpper l hν₀ m a b e →
      |T/S-1-b|+dyadicDefect hd hν₀ l ≤ 16*e+G*Real.sqrt (meanStepT dfix S ν) := by
  obtain ⟨C,hC,hg⟩ := exists_dyadic_gradient_change
  refine ⟨6*C,by positivity,?_⟩
  intro dfix hdim l S ν b e hν hs hd hν₀ T a m hb hb' he he' h
  have hs₀ := hν₀.trans_le hs
  have ht := dyadicDiffusivity_pos hd hν₀ l
  let u := lineWeights dfix T ν
  let m' := dyadicMultipliers dfix ht hν₀ l
  let z := C*Real.sqrt (meanStepT dfix S ν)
  have hz : 0 ≤ z := by unfold z; positivity
  have ha := lineWeights_pos dfix hs₀ hν₀
  have hu := lineWeights_pos dfix ht hν₀
  have hc := dyadic_canonical hd hν₀ l hs₀
  have hentry := h.entries ha hc
  have ht₁ : S/T ≤ (1+b)⁻¹+e ∧ T/S ≤ 1+b+e := by
    simpa [a,T,lineWeights,hd] using (hentry 0).2
  have ht₂ : 1+b-4*e ≤ T/S := by
    simpa [a,T,lineWeights,hd] using (h.ratio_bounds ha hu hc hb (by linarith) he 0).1
  have hratio : |T/S-1-b| ≤ 4*e := abs_le.mpr ⟨by linarith,by linarith [ht₁.2]⟩
  have hchange := hg hdim l S T ν 1 hν hs ht zero_le_one le_rfl
    (by linarith [ht₁.2]) (by linarith [ht₁.1,inv_le_one_of_one_le₀ (by linarith : 1 ≤ 1+b)])
  have hδ : dyadicDefect hd hν₀ l ≤ 3*(4*e+2*z) := by
    change (dyadicBox l).meanGradientDefect (dyadicBox_pos l) hν₀ m' u ≤ _
    rw [defect_eq_sum_gradientEntry l hν₀ m' u hu,
      show (3:ℝ)*(4*e+2*z) = ∑ _ : Axis, (4*e+2*z) by simp; ring]
    apply Finset.sum_le_sum
    intro i _
    obtain ⟨hw,hw'⟩ := reference_weight_bounds dfix hb i
    obtain ⟨hG,hr,_⟩ := hentry i
    have hG' : gradientEntry l hν₀ m a i ≤ 2 := hG.trans (by linarith)
    have hg' : |gradientEntry l hν₀ m' a i-gradientEntry l hν₀ m a i| ≤ z := by
      refine (hchange i hG').trans ?_
      split
      · rw [mul_one]
      · exact hz
    rw [gradientEntry_change l hν₀ m' a u ha]
    exact reference_product_error hw (by linarith) (div_nonneg (ha i).le (hu i).le)
      he (by linarith) hG hr hg'
  unfold z at hδ
  linarith only [hratio,hδ]

end OrientedLines
