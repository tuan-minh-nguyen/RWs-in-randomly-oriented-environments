module

public import OrientedLines.Model.IterationStep

/-! # The induction in Lemma 4.8 -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S T ν : ℝ}

/-- Iterate on the logarithmic scale. At the last cutoff we retain the
geometric bound and the weighted estimate needed for the next step. -/
theorem ShortComparison.iterate {hd : 0 < dfix} {hν₀ : 0 < ν} {θ C H D : ℝ}
    (hc : ShortComparison hd hν₀ (1/2) 64 θ C)
    (hν : 3 ≤ ν) (hC : 0 < C) (hH : 1 ≤ H) (hH' : 2*C+H*θ ≤ H) (hθ : 0 < θ)
    (hD : 0 < D) (hD' : θ*D+8*C ≤ D)
    (l k : ℕ) :
    let s := dyadicDiffusivity hd hν₀
    let δ := dyadicDefect hd hν₀
    let S := s l
    let f := meanStepF dfix S ν
    let J := (2+H)*(8*C)
    let E := fun i : ℕ => H*δ l+(i:ℝ)*J*f
    2*S^(3/2:ℝ) ≤ Real.log ((2:ℝ)^l) →
    Real.log ((2:ℝ)^l) ≤ 4*iterationHeight dfix S ν →
    (∀ i ≤ k, 1+(i:ℝ)*(400*Real.log S) ≤ S ∧ E i ≤ S^(-(1:ℝ)/8)/2) →
    ∃ j : ℕ, l ≤ j ∧
      Real.log ((2:ℝ)^j) ≤ Real.log ((2:ℝ)^l)+(k:ℝ)*(400*Real.log S) ∧
      δ j ≤ θ^k*δ l+D*f ∧ |s j/S-1|+H*δ j ≤ E k ∧
      ∀ r, l ≤ r → r ≤ j → |s r/S-1|+δ r ≤ E k := by
  intro s δ S f J E hlo hhi hsmall
  have hs (i : ℕ) : ν ≤ s i := dyadicDiffusivity_ge hd hν₀ i
  have hs₀ : 0 < S := hν₀.trans_le (hs l)
  have hs₁ : 1 ≤ S := by linarith [show ν ≤ S from hs l]
  have hd₀ (i : ℕ) : 0 ≤ δ i := dyadicDefect_nonneg hd hν₀ i
  have hH₀ : 0 < H := by linarith
  have hf : 0 < f := (meanStepF_bounds dfix hν (hs l)).1
  have hJ : 0 < J := by unfold J; positivity
  induction k with
  | zero =>
    have hl : |s l/S-1| = 0 := by rw [show s l = S from rfl,div_self hs₀.ne',sub_self,abs_zero]
    refine ⟨l,le_rfl,by simp,?_,?_,?_⟩
    · simpa using (mul_pos hD hf).le
    · simp [hl,E]
    · intro r hlr hrl
      have hr := le_antisymm hrl hlr
      rw [hr,hl]
      simpa [E] using (le_mul_of_one_le_left (hd₀ l) hH)
  | succ k ih =>
    obtain ⟨j,hlj,hj,hgeom,hend,hm⟩ := ih (fun i hi => hsmall i (by omega))
    obtain ⟨hsmall₁,hsmall₂⟩ := hsmall k (by omega)
    have he₁ : E k ≤ 1/2 := hsmall₂.trans (by
      gcongr
      exact Real.rpow_le_one_of_one_le_of_nonpos hs₁ (by norm_num))
    have hclose : |s j/S-1| ≤ 1/2 :=
      (le_add_of_nonneg_right (mul_nonneg hH₀.le (hd₀ j))).trans (hend.trans he₁)
    have hδ : δ j ≤ S^(-(1:ℝ)/8)/2 := (le_mul_of_one_le_left (hd₀ j) hH).trans
      ((le_add_of_nonneg_left (abs_nonneg _)).trans (hend.trans hsmall₂))
    obtain ⟨h₁,h₂⟩ := iteration_ratio_bounds hs₀ hclose
    have hr := dyadicRange_near_initial hν (hs l) (hs j) h₁ h₂ hlo hhi hlj
      (by change 1+Real.log ((2:ℝ)^j) ≤ Real.log ((2:ℝ)^l)+S; linarith only [hj,hsmall₁])
    obtain ⟨n,hn,hcon,hstep,hinter⟩ :=
      hc.iteration_step hν hC hH hH' hθ (hs l) j hr hclose hδ
    change (n:ℝ)*Real.log 2 ≤ 400*Real.log S at hn
    change δ (j+n) ≤ θ*δ j+8*C*f at hcon
    have hE : E (k+1) = E k+J*f := by unfold E; push_cast; ring
    have hnext := add_le_add_left hend (J*f)
    refine ⟨j+n,by omega,?_,?_,?_,?_⟩
    · rw [pow_add,Real.log_mul (by positivity) (by positivity),Real.log_pow (2:ℝ) n]
      push_cast
      linarith only [hj,hn]
    · rw [pow_succ]
      linarith only [hcon,mul_le_mul_of_nonneg_left hgeom hθ.le,mul_le_mul_of_nonneg_right hD' hf.le]
    · rw [hE]
      exact hstep.trans hnext
    · intro r hlr hr
      rw [hE]
      rcases le_total r j with hrj|hjr
      · exact (hm r hlr hrj).trans (le_add_of_nonneg_right (by positivity))
      · obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le hjr
        exact (hinter m (by omega)).trans hnext

end OrientedLines
