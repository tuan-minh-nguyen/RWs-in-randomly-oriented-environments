module

public import OrientedLines.Model.ShortEstimates
public import OrientedLines.Model.ShortMean
public import OrientedLines.Model.ShortNormalization

/-! # Proposition 4.2, both inequalities in (short) -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

/-- The two short comparisons at R = 2^l and L = 2^(l+n). The logarithmic
step multiplier is 198, five more than the length exponent in Lemma 4.5. -/
def ShortComparison (hd : 0 < dfix) (hν : 0 < ν) (c₀ C₀ θ C : ℝ) : Prop :=
  ∀ l n : ℕ,
    let S := dyadicDiffusivity hd hν l
    let T := dyadicDiffusivity hd hν (l+n)
    let δ := dyadicDefect hd hν l
    let δ' := dyadicDefect hd hν (l+n)
    let f := meanStepF dfix S ν
    let h := (n:ℝ)*Real.log 2
    dyadicRange dfix c₀ C₀ S ν l → δ ≤ S^(-(1:ℝ)/8) →
    (|h-198*Real.log S| ≤ Real.log 2 → δ' ≤ θ*δ+C*f) ∧
    (h ≤ 198*Real.log S+Real.log 2 → δ'+|T/S-1| ≤ C*(δ+f))

private theorem exists_short_tolerance {A K θ : ℝ} (hA : 0 < A) (hK : 0 < K)
    (hθ : θ < 1) :
    ∃ η : ℝ, 0 < η ∧ 800*η ≤ 1 ∧ 3*A*η ≤ 1 ∧ K*η ≤ (1-θ)/2 := by
  let η := min (1/800:ℝ) (min (1/(3*A)) ((1-θ)/2/K))
  have hη : 0 < η := by dsimp [η]; have := sub_pos.mpr hθ; positivity
  have h₁ : η ≤ 1/800 := min_le_left _ _
  have h₂ : η ≤ 1/(3*A) := (min_le_right _ _).trans (min_le_left _ _)
  have h₃ : η ≤ (1-θ)/2/K := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨η,hη,by linarith,by linarith [(le_div_iff₀ (by positivity : 0 < 3*A)).mp h₂],
    by linarith [(le_div_iff₀ hK).mp h₃]⟩

/-- Proposition 4.2, equation (short), for the canonical mean of the cutoff
stream in either dimension. No matrix estimate is assumed. -/
theorem proposition_4_2_short (hdim : dfix = 2 ∨ dfix = 3)
    (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
    ∃ ν₀ θ C : ℝ, 3 ≤ ν₀ ∧ 0 < θ ∧ θ < 1 ∧ 0 < C ∧
      ∀ {ν : ℝ} (hν : 0 < ν), ν₀ ≤ ν →
        ShortComparison (dfix:=dfix) (by omega) hν c₀ C₀ θ C := by
  obtain ⟨θ,D,S₀,hθ,hθ',hD,_,hcon⟩ := exists_short_adjoint_contraction hdim c₀ C₀ hc₀ hC₀
  obtain ⟨C,S₁,hC,_,hmean⟩ := exists_dyadic_trace_comparison hdim c₀ C₀ hc₀ hC₀
  obtain ⟨G,hG,hnorm⟩ := exists_short_normalization_constant
  let A := 1+400*C
  let P := (9*A+G)*A
  let K := 2400*C+401*D+P
  have hA : 0 < A := by unfold A; positivity
  have hP : 0 < P := by unfold P; positivity
  have hK : 0 < K := by unfold K; positivity
  obtain ⟨η,hη,hsmall,hscale,habs⟩ := exists_short_tolerance hA hK hθ'
  obtain ⟨ν₀,h₀,hsmall'⟩ := exists_short_threshold hη
  refine ⟨max ν₀ (max S₀ S₁),(1+θ)/2,1+A+K,h₀.trans (le_max_left _ _),by positivity,
    by linarith,by positivity,?_⟩
  intro ν hν₀ hlarge l n S T δ δ' f h hrange hδ
  have hν : 3 ≤ ν := h₀.trans ((le_max_left _ _).trans hlarge)
  have hd : 0 < dfix := by omega
  have hs : ν ≤ S := dyadicDiffusivity_ge hd hν₀ l
  have hs₀ : 0 < S := hν₀.trans_le hs
  have hδ₀ : 0 ≤ δ := dyadicDefect_nonneg hd hν₀ l
  have hlarge' := (le_max_right _ _).trans (hlarge.trans hs)
  have hη' := hsmall' ((le_max_left _ _).trans hlarge) hs
  obtain ⟨hf,hf'⟩ := meanStepF_bounds dfix hν hs
  change 0 < f at hf
  let b := meanStepB dfix S ν n
  let t := meanStepT dfix S ν
  let X := b+t+δ/ν^2
  let Y := η*δ+f
  let E := C*X
  let e := δ+E
  have hb : 0 ≤ b := meanStepB_nonneg dfix n hν hs
  have ht : 0 < t := lt_of_lt_of_le (by positivity) (meanStepT_bounds hν hs dfix).1
  have hY : 0 ≤ Y := by unfold Y; positivity
  by_cases hgap : h ≤ 198*Real.log S + Real.log 2
  · obtain ⟨hδ₁,hb₁,he,he₁,heA,hx,hx',herr⟩ :=
      short_step_errors hC hG hν₀ hδ₀ hb ht hf (meanStepB_add_T_le dfix hν hs hgap)
        (hδ.trans hη'.1) hη'.2 (hf'.trans (by gcongr; exact hη'.2)) hsmall hscale
    change e ≤ A*(δ+f) at heA
    change X ≤ 400*Y at hx
    change δ^2+X ≤ 401*Y at hx'
    change 3*e^2+G*e/ν ≤ P*Y at herr
    obtain ⟨hu,hL,hR⟩ := hmean l n ν hν ((le_max_right _ _).trans hlarge') hrange hδ₁ hb₁
    obtain ⟨hT,hdef⟩ := hnorm hdim (l+n) S ν e (by linarith) hs he he₁ hu
    have hE : 6*E ≤ 2400*C*Y := by
      unfold E
      linarith only [mul_le_mul_of_nonneg_left hx hC]
    let m := dyadicMultipliers dfix hs₀ hν₀ (l+n)
    let a := lineWeights dfix S ν
    let u := adjointSum (l+n) hν₀ m a
    let v := adjointSum l hν₀ m a
    change u ≤ v at hL
    change v ≤ δ+6*E at hR
    change δ' ≤ u+3*e^2+G*e/ν at hdef
    change |T/S-1| ≤ e at hT
    have h1 : v ≤ δ+2400*C*Y := hR.trans (add_le_add_right hE _)
    have h2 : δ' ≤ u+P*Y := by linarith only [hdef,herr]
    constructor
    · intro hh
      have h3 := hcon l n ν hν ((le_max_left _ _).trans hlarge') hrange hδ hh
      change u ≤ θ*v+D*(δ^2+b+t+δ/ν^2) at h3
      have h4 : θ*v ≤ θ*δ+2400*C*Y := by
        have h5 : 0 ≤ 2400*C*Y := by positivity
        linarith only [mul_le_mul_of_nonneg_left h1 hθ.le,mul_le_of_le_one_left h5 hθ'.le]
      have h6 : δ' ≤ θ*δ+K*Y := by
        unfold K
        unfold X at hx'
        linarith only [h2,h3,h4,mul_le_mul_of_nonneg_left hx' hD.le]
      unfold Y at h6
      linarith only [h6,mul_le_mul_of_nonneg_right habs hδ₀,hf,mul_pos hA hf]
    · intro _
      have h3 : δ' ≤ δ+K*Y := by
        unfold K
        linarith only [hL,h1,h2,mul_nonneg hD.le hY]
      have h4 : Y ≤ δ+f := add_le_add_left (mul_le_of_le_one_left hδ₀ (by linarith)) _
      linarith only [h3,hT,heA,hf,mul_le_mul_of_nonneg_left h4 hK.le]
  · exact ⟨fun hh => (hgap (by linarith [(abs_le.mp hh).2])).elim,fun hh => (hgap hh).elim⟩

end OrientedLines
