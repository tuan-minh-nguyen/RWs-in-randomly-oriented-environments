module

public import OrientedLines.Model.IterationThreshold

/-! # One short step with all intermediate dyadic cutoffs -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S T ν : ℝ}

theorem iteration_ratio_bounds (hs : 0 < S) (h : |T/S-1| ≤ 1/2) :
    S ≤ 2*T ∧ T ≤ 2*S := by
  have hlo : 1/2 ≤ T/S := by linarith [(abs_le.mp h).1]
  have hhi : T/S ≤ 2 := by linarith [(abs_le.mp h).2]
  exact ⟨by linarith [(le_div_iff₀ hs).mp hlo],(div_le_iff₀ hs).mp hhi⟩

private theorem ratio_triangle (hs : 0 < S) (ht : 0 < T) (hle : T ≤ 2*S) (U : ℝ) :
    |U/S-1| ≤ |T/S-1|+2*|U/T-1| := by
  have he : U/S-1 = T/S-1+(T/S)*(U/T-1) := by field_simp; ring
  rw [he]
  refine (abs_add_le _ _).trans (add_le_add_right ?_ _)
  rw [abs_mul,abs_of_pos (by positivity : 0 < T/S)]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hs).mpr hle) (abs_nonneg _)

/-- The weight H satisfies 2C+Hθ ≤ H. After adding the change of the
coefficient to H times the contracted defect, only a multiple of f remains. -/
theorem ShortComparison.iteration_step {hd : 0 < dfix} {hν₀ : 0 < ν} {θ C H : ℝ}
    (hc : ShortComparison hd hν₀ (1/2) 64 θ C)
    (hν : 3 ≤ ν) (hC : 0 < C) (hH : 1 ≤ H) (hH' : 2*C+H*θ ≤ H) (hθ : 0 < θ)
    (hs : ν ≤ S) (j : ℕ)
    (hr : dyadicRange dfix (1/2) 64 (dyadicDiffusivity hd hν₀ j) ν j)
    (hclose : |dyadicDiffusivity hd hν₀ j/S-1| ≤ 1/2)
    (hdj : dyadicDefect hd hν₀ j ≤ S^(-(1:ℝ)/8)/2) :
    let s := dyadicDiffusivity hd hν₀
    let δ := dyadicDefect hd hν₀
    let f := meanStepF dfix S ν
    let J := (2+H)*(8*C)
    ∃ n : ℕ, (n:ℝ)*Real.log 2 ≤ 400*Real.log S ∧
      δ (j+n) ≤ θ*δ j+8*C*f ∧
      |s (j+n)/S-1|+H*δ (j+n) ≤ |s j/S-1|+H*δ j+J*f ∧
      ∀ m ≤ n, |s (j+m)/S-1|+δ (j+m) ≤ |s j/S-1|+H*δ j+J*f := by
  intro s δ f J
  have hs₀ := hν₀.trans_le hs
  have ht : ν ≤ s j := dyadicDiffusivity_ge hd hν₀ j
  have ht₀ : 0 < s j := hν₀.trans_le ht
  have hd₀ (i : ℕ) : 0 ≤ δ i := dyadicDefect_nonneg hd hν₀ i
  have hH₀ : 0 < H := by linarith
  have hf : 0 < f := (meanStepF_bounds dfix hν hs).1
  obtain ⟨h₁,h₂⟩ := iteration_ratio_bounds hs₀ hclose
  change S ≤ 2*s j at h₁
  change s j ≤ 2*S at h₂
  have hd' : δ j ≤ (s j)^(-(1:ℝ)/8) :=
    hdj.trans (iteration_small_defect (by linarith) ht₀ h₂)
  have hf' : C*meanStepF dfix (s j) ν ≤ 8*C*f := by
    have hh := meanStepF_comparable dfix hν hs ht h₁ h₂
    change meanStepF dfix (s j) ν ≤ 8*f at hh
    linarith only [mul_le_mul_of_nonneg_left hh hC.le]
  obtain ⟨n,hn,hn'⟩ := exists_iteration_increment (by linarith : 2 ≤ S)
    (by linarith : 1 ≤ s j) h₂
  have hcon : δ (j+n) ≤ θ*δ j+8*C*f := ((hc j n hr hd').1 hn).trans (add_le_add_right hf' _)
  have hstep (m : ℕ) (hm : m ≤ n) :
      |s (j+m)/S-1|+δ (j+m) ≤ |s j/S-1|+2*C*δ j+2*(8*C)*f := by
    have hg : (m:ℝ)*Real.log 2 ≤ 198*Real.log (s j)+Real.log 2 := by
      have hmn := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm : (m:ℝ) ≤ n)
        (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
      linarith only [hmn,(abs_le.mp hn).2]
    have hh : δ (j+m)+|s (j+m)/s j-1| ≤ C*(δ j+meanStepF dfix (s j) ν) :=
      (hc j m hr hd').2 hg
    linarith only [ratio_triangle hs₀ ht₀ h₂ (s (j+m)),hh,hd₀ (j+m),hf']
  refine ⟨n,hn',hcon,?_,?_⟩
  · unfold J
    linarith only [hstep n le_rfl,hd₀ (j+n),mul_le_mul_of_nonneg_left hcon hH₀.le,
      mul_le_mul_of_nonneg_right hH' (hd₀ j)]
  · intro m hm
    unfold J
    have hH₂ : 2*C ≤ H := by linarith [mul_pos hH₀ hθ]
    linarith only [hstep m hm,mul_le_mul_of_nonneg_right hH₂ (hd₀ j),
      mul_pos (mul_pos hH₀ hC) hf]

end OrientedLines
