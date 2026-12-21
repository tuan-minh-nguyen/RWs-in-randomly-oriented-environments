module
public import OrientedLines.Model.ShiftFamily

/-! # Quenched fourth-power jump estimates -/
@[expose] public section
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Topology
namespace OrientedLines
open Discrete Analysis ProbabilityTheory
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

variable {dfix R : ℕ} [NeZero R]

theorem measurable_mixedVectorJumpFourth
    (κ : Environment dfix→Site 3→Axis→Axis→ℝ)
    (hκ : ∀ x i j,Measurable (fun ω=>κ ω x i j)) (s a T : ℝ) (S : ℝ≥0) :
    Measurable (mixedVectorJumpFourth (R:=R) κ s a T S) := by
  unfold mixedVectorJumpFourth
  apply Measurable.tsum
  intro n
  have hn (i : Axis) : Measurable (fun p : ShiftedEnvironment dfix R×Choice=>mixedNormalizedReward κ s a T p.1 p.2 i) :=
    measurable_from_prod_countable_left fun c=>measurable_mixedNormalizedReward κ hκ s a T c i
  have hc : Measurable (fun q : ShiftedWalkSpace dfix R=>q.1.2.2 n) :=
    (measurable_pi_apply n).comp (measurable_snd.comp (measurable_snd.comp measurable_fst))
  have hsum : Measurable (fun q : ShiftedWalkSpace dfix R=>∑ i : Axis,
      (mixedNormalizedReward κ s a T (shiftedEnvAtJump n q) (q.1.2.2 n) i)^2) :=
    Finset.measurable_sum _ fun i _=>((hn i).comp ((measurable_shiftedEnvAtJump n).prodMk hc)).pow_const 2
  exact (ENNReal.measurable_ofReal.comp (hsum.pow_const 2)).mul
    ((measurable_jumpDuring 0 S n).comp (measurable_fst.comp (measurable_snd.comp measurable_fst)))

omit [NeZero R] in
theorem ae_shiftFamily_mixedVectorJumpFourth_zero (hd : dfix=2∨dfix=3)
    (A : ℕ) (hA : 107≤A) (m : ℝ≥0) :
    ∀ᵐ ω ∂environmentLaw dfix,∀ᵐ θ ∂dyadicShiftLaw,Tendsto (fun n : ℕ=>
      let T := (2:ℝ)^n
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      ∫⁻ z,mixedVectorJumpFourth (R:=R) κ s a T (T.toNNReal*m) ((ω,z),θ l) ∂quenchedLaw ω 0) atTop (𝓝 0) := by
  obtain ⟨N,hN⟩ := tsum_mixedVectorJumpFourth_lt_top hd A hA m
  let l (n : ℕ) := mixedCutoffIndex A ((2:ℝ)^(n+N))
  let F (n : ℕ) : ShiftedWalkSpace dfix (2^l n)→ℝ≥0∞ :=
      let T := (2:ℝ)^(n+N)
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      mixedVectorJumpFourth (R:=R) κ s a T (T.toNNReal*m)
  have hF (n : ℕ) : Measurable (F n) := by
    let T := (2:ℝ)^(n+N)
    let l := mixedCutoffIndex A T
    let R := 2^l
    letI : NeZero R := ⟨by dsimp [R];positivity⟩
    let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
    let κ := multiplierPlaquette (dyadicMultipliers dfix
      (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
    exact measurable_mixedVectorJumpFourth κ (measurable_multiplierPlaquette _) _ _ _ _
  filter_upwards [ae_shiftFamily_quenchedExpectation_tsum_lt_top l F hF hN] with ω hω
  filter_upwards [hω] with θ hθ
  rw [←tendsto_add_atTop_iff_nat N]
  exact ENNReal.tendsto_atTop_zero_of_tsum_ne_top hθ.ne

end OrientedLines
