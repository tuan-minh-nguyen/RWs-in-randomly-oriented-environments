module

public import OrientedLines.Model.DyadicReference
public import OrientedLines.Model.ShortEstimates

/-! # Lemma 4.6 in the range controlled by the mean comparison -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S T ν : ℝ}

theorem meanStepF_le_sqrt (dfix : ℕ) (hν : 3 ≤ ν) (hs : ν ≤ S) :
    meanStepF dfix S ν ≤ 2*Real.sqrt (meanStepT dfix S ν) ∧
    meanStepF dfix S ν/ν^2 ≤ meanStepT dfix S ν := by
  let t := meanStepT dfix S ν
  have hs₀ : 0 < S := by linarith
  have hν₀ : 0 < ν := by linarith
  have ht : 0 < t := lt_of_lt_of_le (by positivity) (meanStepT_bounds hν hs dfix).1
  have hlog : ν*Real.log S/S ≤ ν := (div_le_iff₀ hs₀).mpr
    (mul_le_mul_of_nonneg_left (by linarith [Real.log_le_sub_one_of_pos hs₀]) hν₀.le)
  have hf : meanStepF dfix S ν ≤ t*(1+ν) :=
    mul_le_mul_of_nonneg_left (add_le_add_right hlog _) ht.le
  constructor
  · have h₀ : Real.sqrt t ≤ ν⁻¹ := meanStepT_sqrt_le dfix hν₀ hs
    have h₁ : Real.sqrt t*(1+ν) ≤ 2 := by
      refine (mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ 1+ν)).trans ?_
      rw [inv_mul_le_iff₀ hν₀]
      linarith
    have h₂ := mul_le_mul_of_nonneg_left h₁ (Real.sqrt_nonneg t)
    rw [← mul_assoc,Real.mul_self_sqrt ht.le,mul_comm _ 2] at h₂
    exact hf.trans h₂
  · exact (div_le_iff₀ (by positivity)).mpr (hf.trans (mul_le_mul_of_nonneg_left (by nlinarith) ht.le))

/-- All logarithmic gaps of the short comparison satisfy this stronger
smallness condition on b. -/
theorem meanStepB_le_sqrt_of_short (dfix : ℕ) (hν : 3 ≤ ν) (hs : ν ≤ S) {n : ℕ}
    (hgap : (n:ℝ)*Real.log 2 ≤ 198*Real.log S+Real.log 2) :
    meanStepB dfix S ν n ≤ 800*Real.sqrt (meanStepT dfix S ν) := by
  have hs₀ : 0 < S := by linarith
  have ht : 0 < meanStepT dfix S ν := lt_of_lt_of_le (by positivity) (meanStepT_bounds hν hs dfix).1
  linarith only [ht,meanStepB_add_T_le dfix hν hs hgap,(meanStepF_le_sqrt dfix hν hs).1]

/-- With the Fourier parameter and normalization fixed at the initial
scale, use Lemma 4.4 when the linear error in b is already admissible. -/
theorem lemma_4_6_mean_range (hdim : dfix = 2 ∨ dfix = 3)
    (c₀ C₀ Cstar : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (hstar : 0 < Cstar) :
    ∃ C S₀ : ℝ, 0 < C ∧ 1 ≤ S₀ ∧
      ∀ (l n : ℕ) (ν : ℝ) (hν : 3 ≤ ν),
      let hd : 0 < dfix := by omega
      let hν₀ : 0 < ν := by linarith
      let S := dyadicDiffusivity hd hν₀ l
      let δ := dyadicDefect hd hν₀ l
      let a := lineWeights dfix S ν
      let m := dyadicMultipliers dfix (dyadicDiffusivity_pos hd hν₀ l) hν₀ (l+n)
      let b := meanStepB dfix S ν n
      let t := meanStepT dfix S ν
      S₀ ≤ S → dyadicRange dfix c₀ C₀ S ν l → δ ≤ 1 → b ≤ 1 →
      δ ≤ Cstar*meanStepF dfix S ν → b ≤ 800*(b^2+Real.sqrt t) →
      ‖(dyadicMeanMatrix (l+n) hν₀ m a-referenceMatrix dfix b).toEuclideanLin.toContinuousLinearMap‖
        ≤ C*(b^2+Real.sqrt t) := by
  obtain ⟨C,S₀,hC,hS₀,hmean⟩ := exists_dyadic_trace_comparison hdim c₀ C₀ hc₀ hC₀
  let D := 2*Cstar+C*(800+1+Cstar)+800
  refine ⟨4*D,S₀,by unfold D; positivity,hS₀,?_⟩
  intro l n ν hν hd hν₀ S δ a m b t hlarge hrange hδ hb hd' hb'
  have hs : ν ≤ S := dyadicDiffusivity_ge hd hν₀ l
  have hs₀ := hν₀.trans_le hs
  have ht : 0 < t := lt_of_lt_of_le (by positivity) (meanStepT_bounds hν hs dfix).1
  have hb₀ : 0 ≤ b := meanStepB_nonneg dfix n hν hs
  have hd₀ : 0 ≤ δ := dyadicDefect_nonneg hd hν₀ l
  have h := (hmean l n ν hν hlarge hrange hδ hb).1
  have hc := dyadic_canonical hd hν₀ (l+n) hs₀
  have hg := (referenceUpper_of_identity hb₀ h).norm_le
    (lineWeights_pos dfix hs₀ hν₀) (lineWeights_pos dfix (dyadicDiffusivity_pos hd hν₀ (l+n)) hν₀)
    hc hb₀ hb (by change 0 ≤ δ+C*(b+t+δ/ν^2)+b; positivity)
  refine hg.trans ?_
  let E := b^2+Real.sqrt t
  have hrt : Real.sqrt t ≤ E := le_add_of_nonneg_left (sq_nonneg b)
  have ht₁ : t ≤ E := le_trans
    ((Real.le_sqrt ht.le ht.le).mpr (by have : t ≤ 1 := (meanStepT_bounds hν hs dfix).2.2; nlinarith))
    hrt
  obtain ⟨hf,hf'⟩ := meanStepF_le_sqrt dfix hν hs
  have hd₁ : δ ≤ 2*Cstar*E := by
    change meanStepF dfix S ν ≤ 2*Real.sqrt t at hf
    linarith only [hd',mul_le_mul_of_nonneg_left hf hstar.le,mul_le_mul_of_nonneg_left hrt hstar.le]
  have hd₂ : δ/ν^2 ≤ Cstar*E := by
    refine (div_le_div_of_nonneg_right hd' (by positivity : 0 ≤ ν^2)).trans ?_
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left (hf'.trans ht₁) hstar.le
  change b ≤ 800*E at hb'
  have hX : b+t+δ/ν^2 ≤ (800+1+Cstar)*E := by linarith only [hb',ht₁,hd₂]
  change 4*(δ+C*(b+t+δ/ν^2)+b) ≤ 4*D*E
  unfold D
  linarith only [hd₁,hb',mul_le_mul_of_nonneg_left hX hC]

end OrientedLines
