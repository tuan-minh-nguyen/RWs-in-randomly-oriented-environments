module

public import OrientedLines.Model.WideTrialError

/-! # The expected squared norm of the local correction in (correct) -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

local notation "μ" => environmentLaw dfix
variable (Q : Box 3) (F G : Environment dfix → Box.EdgeField 3)

theorem isLineForm_centered (hQ : 0 < Q.volume) (c : Axis → ℝ)
    (hc : ∀ x i, IsLineForm (fun ω => F ω x i - c i)) :
    (∀ i, IsLineForm (fun ω => Q.edgeMean (F ω) i - c i)) ∧
    (∀ x i, IsLineForm (fun ω => cellFluctuation F Q ω x i)) := by
  have h (i : Axis) : IsLineForm (fun ω => Q.edgeMean (F ω) i - c i) := by
    have he : Q.edgeMean (constField c) i = c i :=
      Q.edgeMean_of_const (Q.volume_pos_iff.mp hQ) i (fun _ => rfl)
    have hm := IsLineForm.edgeMean Q (fun ω => F ω - constField c) hc i
    simpa only [Q.edgeMean_sub,he] using hm
  refine ⟨h,?_⟩
  intro x i
  simpa only [cellFluctuation,constField,Pi.sub_apply,sub_sub_sub_cancel_right] using (hc x i).sub (h i)

private theorem integral_error_sum (W B K T J : Environment dfix → Box.EdgeField 3)
    (hW : ∀ x i, MemLp (fun ω => W ω x i) 2 μ)
    (hB : ∀ x i, MemLp (fun ω => B ω x i) 2 μ)
    (hK : ∀ x i, MemLp (fun ω => K ω x i) 2 μ)
    (hT : ∀ x i, MemLp (fun ω => T ω x i) 2 μ)
    (hJ : ∀ x i, MemLp (fun ω => J ω x i) 2 μ)
    (f : Environment dfix → ℝ) (hf : ∀ ω, 0 ≤ f ω)
    (h : ∀ ω, f ω ≤ Q.edgeInner (W ω) (W ω) +
      (4*Q.edgeInner (B ω) (B ω) + 8*Q.edgeInner (K ω) (K ω) +
       8*Q.edgeInner (T ω) (T ω) + 2*Q.edgeInner (J ω) (J ω)) / ν) :
    (∫ ω, f ω ∂μ) ≤ expectedEdgeSquare Q W +
      (4*expectedEdgeSquare Q B + 8*expectedEdgeSquare Q K +
       8*expectedEdgeSquare Q T + 2*expectedEdgeSquare Q J) / ν := by
  let X := fun (H : Environment dfix → Box.EdgeField 3) ω => Q.edgeInner (H ω) (H ω)
  have hw : Integrable (X W) μ := Q.integrable_edgeInner_self_of_memLp_two _ hW
  have hb : Integrable (fun ω => 4*X B ω) μ := (Q.integrable_edgeInner_self_of_memLp_two _ hB).const_mul _
  have hk : Integrable (fun ω => 8*X K ω) μ := (Q.integrable_edgeInner_self_of_memLp_two _ hK).const_mul _
  have ht : Integrable (fun ω => 8*X T ω) μ := (Q.integrable_edgeInner_self_of_memLp_two _ hT).const_mul _
  have hj : Integrable (fun ω => 2*X J ω) μ := (Q.integrable_edgeInner_self_of_memLp_two _ hJ).const_mul _
  have h₁ : Integrable (fun ω => 4*X B ω + 8*X K ω) μ := hb.add hk
  have h₂ : Integrable (fun ω => 4*X B ω + 8*X K ω + 8*X T ω) μ := h₁.add ht
  have h₃ : Integrable (fun ω => 4*X B ω + 8*X K ω + 8*X T ω + 2*X J ω) μ := h₂.add hj
  have hi : Integrable (fun ω => X W ω + (4*X B ω + 8*X K ω + 8*X T ω + 2*X J ω)/ν) μ :=
    hw.add (h₃.div_const _)
  refine (integral_mono_of_nonneg (ae_of_all _ hf) hi (ae_of_all _ h)).trans_eq ?_
  rw [integral_add hw (h₃.div_const _),integral_div,integral_add h₂ hj,integral_add h₁ ht,
    integral_add hb hk]
  simp only [integral_const_mul]
  rfl

theorem expected_trial_error_le (hQ : 0 < Q.volume) (hv : 0 < ν)
    (a : Axis → ℝ) (ha : ∀ i, ν ≤ a i)
    (m₀ m : StreamMultipliers dfix (2*Real.pi)) (c : Axis → ℝ)
    (hc : ∀ x i, IsLineForm (fun ω => F ω x i - c i))
    (hg : ∀ x i, MemLp (fun ω => G ω x i) 2 μ) :
    let D := cellFluctuation F Q
    let B := cellFluctuation G Q
    let p := fun ω => Q.edgeMean (F ω)
    (∫ ω, trialErrorSquare Q ν (multiplierPlaquette m₀ ω)
      (multiplierPlaquette m ω) (F ω) (G ω) ∂μ) ≤
      expectedEdgeSquare Q (weightedGradient a D) +
      (4*expectedEdgeSquare Q B + 8*expectedEdgeSquare Q (streamAction Q m D) +
       8*expectedEdgeSquare Q (cornerStreamAction Q m p) +
       2*expectedEdgeSquare Q (streamAction Q m₀ D)) / ν := by
  intro D B p
  obtain ⟨hp,hD⟩ := isLineForm_centered Q F hQ c hc
  exact integral_error_sum Q _ _ _ _ _
    (fun x i => (hD x i).memLp_two.const_mul _)
    (memLp_cellFluctuation G hg Q)
    (memLp_streamOp_lineForms Q m D hD)
    (memLp_cornerStreamAction Q m p c hp)
    (memLp_streamOp_lineForms Q m₀ D hD)
    _ (fun ω => trialErrorSquare_nonneg Q hv _ _ _ _)
    (fun ω => trialErrorSquare_le Q hQ hv a ha _ _
      (multiplierPlaquette_antisymm m ω Q.corner) (F ω) (G ω))

end OrientedLines
