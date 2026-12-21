module

public import OrientedLines.Model.IterationInduction

/-! # Lemma 4.8. Iteration of the contraction estimate -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S T ν : ℝ}

/-- Lemma 4.8. Starting at A = 2^l, we reach a dyadic B = 2^j at which
the hypothesis on the defect for the wide comparison holds. The last
estimate is simultaneous for all dyadic radii between A and B. -/
theorem lemma_4_8 (hdim : dfix = 2 ∨ dfix = 3) :
    ∃ ν₀ C Cstar : ℝ, 3 ≤ ν₀ ∧ 0 < C ∧ 0 < Cstar ∧
      ∀ {ν : ℝ} (hν : 0 < ν), ν₀ ≤ ν → ∀ l : ℕ,
      let hd : 0 < dfix := by omega
      let s := dyadicDiffusivity hd hν
      let δ := dyadicDefect hd hν
      let S := s l
      2*S^(3/2:ℝ) ≤ Real.log ((2:ℝ)^l) →
      Real.log ((2:ℝ)^l) ≤ 4*iterationHeight dfix S ν →
      δ l ≤ S^(-(1:ℝ)/6) →
      ∃ j : ℕ, l ≤ j ∧ Real.log ((2:ℝ)^j/2^l) ≤ C*(Real.log S)^2 ∧
        δ j ≤ Cstar*meanStepF dfix (s j) ν ∧
        ∀ r, l ≤ r → r ≤ j →
          |s r/S-1|+δ r ≤ C*(δ l+meanStepF dfix S ν*Real.log S) := by
  obtain ⟨ν₁,θ,C,hν₁,hθ,hθ',hC,hstep⟩ :=
    proposition_4_2_short hdim (1/2) 64 (by norm_num) (by norm_num)
  have hθ₁ : 0 < 1-θ := sub_pos.mpr hθ'
  let H := 1+2*C/(1-θ)
  let D := 8*C/(1-θ)
  let J := (2+H)*(8*C)
  have hH : 1 ≤ H := le_add_of_nonneg_right (by positivity)
  have hH₀ : 0 < H := by linarith
  have hD : 0 < D := by unfold D; positivity
  have hJ : 0 < J := by unfold J; positivity
  have hH' : 2*C+H*θ ≤ H := by
    unfold H
    field_simp
    nlinarith [sq_nonneg (1-θ)]
  have hD' : θ*D+8*C ≤ D := by unfold D; field_simp; linarith
  obtain ⟨R,hR,hcount⟩ := exists_iteration_count hθ hθ'
  obtain ⟨S₀,_,hscale⟩ := exists_iteration_threshold hH₀ hJ hR
  let K := H+R*J+400*R
  refine ⟨max ν₁ S₀,K,8*(1+D),hν₁.trans (le_max_left _ _),by unfold K; positivity,by positivity,?_⟩
  intro ν hν₀ hlarge l hd s δ S hlo hhi hδ
  have hν := hν₁.trans ((le_max_left _ _).trans hlarge)
  have hs : ν ≤ S := dyadicDiffusivity_ge hd hν₀ l
  have hs₀ : 0 < S := hν₀.trans_le hs
  obtain ⟨hl,hsmall⟩ := hscale ((le_max_right _ _).trans (hlarge.trans hs)) hν hs
  obtain ⟨k,hk,hpow⟩ := hcount S hs₀ hl
  have hbound (i : ℕ) (hi : i ≤ k) :=
    hsmall dfix i (δ l) ((Nat.cast_le.mpr hi).trans hk) hδ
  have hc := hstep hν₀ ((le_max_left _ _).trans hlarge)
  obtain ⟨j,hlj,hj,hgeom,hend,hm⟩ :=
    hc.iterate hν hC hH hH' hθ hD hD' l k hlo hhi hbound
  let f := meanStepF dfix S ν
  have hf : 0 < f := (meanStepF_bounds dfix hν hs).1
  have hd₀ (i : ℕ) : 0 ≤ δ i := dyadicDefect_nonneg hd hν₀ i
  have hl₀ : 0 ≤ Real.log S := by linarith
  refine ⟨j,hlj,?_,?_,?_⟩
  · rw [Real.log_div (by positivity) (by positivity)]
    change Real.log ((2:ℝ)^j) ≤ Real.log ((2:ℝ)^l)+(k:ℝ)*(400*Real.log S) at hj
    have hK : 400*R ≤ K := le_add_of_nonneg_left (by positivity)
    linarith only [hj,mul_le_mul_of_nonneg_right hk hl₀,
      mul_le_mul_of_nonneg_right hK (sq_nonneg (Real.log S))]
  · have hs₁ : 1 ≤ S := by linarith
    have hclose : |s j/S-1| ≤ 1/2 := by
      have h1 : S^(-(1:ℝ)/8) ≤ 1 :=
        Real.rpow_le_one_of_one_le_of_nonpos hs₁ (by norm_num)
      exact (le_add_of_nonneg_right (mul_nonneg hH₀.le (hd₀ j))).trans
        (hend.trans ((hbound k le_rfl).2.trans (by linarith)))
    obtain ⟨h₁,h₂⟩ := iteration_ratio_bounds hs₀ hclose
    have ht : ν ≤ s j := dyadicDiffusivity_ge hd hν₀ j
    have hcomp := meanStepF_comparable dfix hν ht hs h₂ h₁
    have hδ₁ : δ l ≤ 1 := hδ.trans (Real.rpow_le_one_of_one_le_of_nonpos hs₁ (by norm_num))
    have hg : θ^k*δ l ≤ f := (mul_le_of_le_one_right (by positivity) hδ₁).trans
      (hpow.trans (meanStepF_lower dfix hν hs))
    change δ j ≤ θ^k*δ l+D*f at hgeom
    exact (hgeom.trans (add_le_add_left hg _)).trans (by
      change f ≤ 8*meanStepF dfix (s j) ν at hcomp
      linarith only [hcomp,mul_le_mul_of_nonneg_left hcomp hD.le])
  · intro r hlr hrj
    have hE : |s r/S-1|+δ r ≤ H*δ l+(k:ℝ)*J*f := hm r hlr hrj
    have hK : H ≤ K := by unfold K; linarith [mul_pos hR hJ]
    have hK' : R*J ≤ K := by unfold K; linarith
    have h1 := mul_le_mul_of_nonneg_right hK (hd₀ l)
    have h2 := mul_le_mul_of_nonneg_right hk (mul_pos hJ hf).le
    have h3 := mul_le_mul_of_nonneg_right hK' (mul_nonneg hf.le hl₀)
    change |s r/S-1|+δ r ≤ K*(δ l+f*Real.log S)
    linarith only [hE,h1,h2,h3]

end OrientedLines
