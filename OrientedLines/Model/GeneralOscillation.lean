module

public import OrientedLines.Model.WideErrorIntegral

/-! # The local estimate (osc.general) for the two dyadic cutoffs -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

private theorem collect_oscillation_terms {E X Y Z K T J C t : ℝ} (hv : 0 < ν) (hS : ν ≤ S)
    (hx : 0 ≤ X) (h : E ≤ X + (4*Y+8*K+8*T+2*J)/ν)
    (hk : K ≤ S * (864*Real.pi^2*X))
    (ht : T ≤ S * (864*(12*(2*Real.pi*Real.log 2*ν*t/S))*Z))
    (hj : J ≤ S * (864*(10*Real.pi*C)*X)) :
    E ≤ (1+8*864*Real.pi^2+2*864*(10*Real.pi*C)) * (S/ν*X) +
      4*(Y/ν) + (8*864*12*2*Real.pi*Real.log 2) * (t*Z) := by
  have hs := hv.trans_le hS
  have h₁ : X ≤ S/ν*X := le_mul_of_one_le_left hx ((one_le_div hv).mpr hS)
  refine h.trans ((add_le_add h₁ (div_le_div_of_nonneg_right
    (add_le_add (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hk (by norm_num)))
      (mul_le_mul_of_nonneg_left ht (by norm_num)))
        (mul_le_mul_of_nonneg_left hj (by norm_num))) hv.le)).trans_eq ?_)
  field_simp
  ring

/-- The added stream is the annulus from R to L. The trial gradient is
affine in the signs, and the flux need only have finite second moments. -/
theorem osc_general (d : ℕ) (hd : d = 2 ∨ d = 3)
    (hs : 0 < S) (hν : 0 < ν) (hv : 3 ≤ ν) (hS : ν ≤ S)
    {c C : ℝ} (hC : 0 < C) (l n : ℕ) (hR : dyadicRange d c C S ν l)
    (hb : meanStepB d S ν n ≤ 1)
    (Q : Box 3) (hQ : ∀ j, Q.size j = 2^l)
    (F G : Environment d → Box.EdgeField 3) (p : Axis → ℝ)
    (hp : ∀ x j, IsLineForm (fun ω => F ω x j - p j))
    (hg : ∀ x j, MemLp (fun ω => G ω x j) 2 (environmentLaw d)) :
    let W := weightedGradient (lineWeights d S ν) F
    let m₀ := dyadicMultipliers d hs hν l
    let m := referenceStream d hs hν l n
    (∫ ω, trialErrorSquare Q ν (multiplierPlaquette m₀ ω)
      (multiplierPlaquette m ω) (F ω) (G ω) ∂environmentLaw d) ≤
      (1+8*864*Real.pi^2+2*864*(10*Real.pi*C)) *
        (S/ν*expectedEdgeSquare Q (cellFluctuation W Q)) +
      4*(expectedEdgeSquare Q (cellFluctuation G Q)/ν) +
      (8*864*12*2*Real.pi*Real.log 2) * (meanStepT d S ν*expectedEdgeSquare Q W) := by
  intro W m₀ m
  let a := lineWeights d S ν
  let D := cellFluctuation F Q
  let P := fun ω => Q.edgeMean (F ω)
  have hV := Q.volume_pos_iff.mpr fun j => by rw [hQ]; positivity
  have ha := lineWeights_pos d hs hν
  have ha₁ (i : Axis) : ν ≤ a i := by unfold a lineWeights; split <;> first | assumption | exact le_rfl
  have ha₂ (i : Axis) : a i ≤ S := by unfold a lineWeights; split <;> first | assumption | exact le_rfl
  have ht : 0 < meanStepT d S ν := by unfold meanStepT; split <;> positivity
  have hf (x : Lattice) (j : Axis) : MemLp (fun ω => F ω x j) 2 (environmentLaw d) := by
    have hh := (hp x j).memLp_two.add (memLp_const (p j))
    simpa only [Pi.add_def,sub_add_cancel] using hh
  obtain ⟨hP,hD⟩ := isLineForm_centered Q F hV p hp
  have h := expected_trial_error_le Q F G hV hν a ha₁ m₀ m p hp hg
  dsimp only at h
  rw [weightedGradient_fluctuation] at h
  refine collect_oscillation_terms hν hS (expectedEdgeSquare_nonneg Q _) h ?_ ?_ ?_
  · have hh := expected_stream_action_le Q a m hV hs ha ha₂ (sq_nonneg Real.pi)
      (fun x i j => (reference_stream_coefficient_le d hs hν l n hd x i j).trans
        (mul_le_of_le_one_right (sq_nonneg _) hb)) D hD
    rw [show D = cellFluctuation F Q from rfl,weightedGradient_fluctuation] at hh
    exact hh
  · have hh := expected_corner_stream_le Q a m P p hV hs ha ha₂ (by positivity)
      (wide_corner_coefficient_le d hs hν l n hd Q hQ) hP
    exact hh.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (expected_weighted_mean_le Q hV a F hf)
        (by positivity)) hs.le)
  · have hh := expected_stream_action_le Q a m₀ hV hs ha ha₂ (by positivity)
      (wide_cutoff_coefficient_le d hs hν l hd hv hS hC hR) D hD
    rw [show D = cellFluctuation F Q from rfl,weightedGradient_fluctuation] at hh
    exact hh

end OrientedLines
