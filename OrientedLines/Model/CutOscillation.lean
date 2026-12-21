module

public import OrientedLines.Model.CutOscillationSum

/-! # The cutoff oscillation (cutosc) for the admissible gradient -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S ν : ℝ}

/-- Equation (cutosc) holds for the whole range R ≤ L. -/
theorem cutosc (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : Box 3) (P : Partition Q) (l n : ℕ),
      (∀ i, Q.size i = 2^(l+n)) → (∀ b i, (P.cell b).size i = 2^l) →
      ∀ {s v : ℝ} (hs : 0 < s) (hv : 0 < v), v ≤ s → (d = 2 ∨ d = 3) →
      ∀ p q : Axis → ℝ, (∑ j, q j^2) ≤ 1 →
      let D := fun ω => Box.mulHom (fun _ i => Real.sqrt (lineWeights d s v i))
        (referenceDeltaF d hs hv l n Q p q ω)
      cellSecondMoment P (cellFluctuation D) ≤
        C * meanStepT d s v * ((2:ℝ)^l/2^(l+n)) := by
  obtain ⟨B,hB,h⟩ := cut_gradient_band_oscillation d
  refine ⟨9*B,by positivity,?_⟩
  intro Q P l n hn hQ s v hs hv hS hd p q hq D
  let F := fun k : ℕ => referenceGradientError Q (2^k) (lineWeights d s v)
    (bandCorrector d hs hv q k)
  have hF (k x i) : MemLp (fun ω => F k ω x i) 2 (environmentLaw d) :=
    memLp_referenceGradientError Q (2^k) _ _ x i
  have hl := Nat.le_add_right l n
  have he : ∀ᵐ ω ∂environmentLaw d, D ω = (∑ k ∈ Finset.Ioc l (l+n), F k) ω := by
    filter_upwards [ae_reference_gradient_field_sum d Q l (l+n) hs hv p q hl] with ω hω
    rw [Finset.sum_apply]
    exact hω
  have ht : 0 < meanStepT d s v := by unfold meanStepT; split <;> positivity
  rw [cellFluctuation_congr P he]
  refine (cellFluctuation_dyadic_sum P F hF hl (by positivity)
    (h Q P l (l+n) hn hQ hs hv hS hd q hq)).trans_eq ?_
  ring

/-- The gradient term of (osc.general) in the range L/R ≥ S. -/
theorem wide_trial_gradient_oscillation (d : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (Q : Box 3) (P : Partition Q) (l n : ℕ),
      (∀ i, Q.size i = 2^(l+n)) → (∀ b i, (P.cell b).size i = 2^l) →
      ∀ {s v : ℝ} (hs : 0 < s) (hv : 0 < v), 3 ≤ v → v ≤ s → (d = 2 ∨ d = 3) →
      Real.log s ≤ (n:ℝ) * Real.log 2 →
      ∀ p q : Axis → ℝ, (∑ j, p j^2) ≤ 1 → (∑ j, q j^2) ≤ 1 →
      let F := referenceLocalGradient d hs hv l n Q p q Q
      (s/v) * cellSecondMoment P (cellFluctuation F) ≤ C * meanStepT d s v := by
  obtain ⟨C,hC,h⟩ := cutosc d
  refine ⟨72+2*C,by positivity,?_⟩
  intro Q P l n hn hQ s v hs hv hv₃ hS hd hgap p q hp hq F
  let F₀ := normalizedStationaryGradient d hs hv l n p q
  let D := fun ω => Box.mulHom (fun _ i => Real.sqrt (lineWeights d s v i))
    (referenceDeltaF d hs hv l n Q p q ω)
  let t := meanStepT d s v
  have ht : 0 < t := by unfold t meanStepT; split <;> positivity
  have hD (x : Lattice) (i : Axis) : MemLp (fun ω => D ω x i) 2 (environmentLaw d) :=
    ((isLineForm_referenceGradientDifference d hs hv p q Q l (l+n) x i).const_mul
      (Real.sqrt (lineWeights d s v i))).memLp_two
  have hU := Q.volume_pos_iff.mpr fun i => by rw [hn]; positivity
  have h₀ := (wide_stationary_oscillation_sum d hs hv l n p q hd hS hp hq P hU hQ).1
  have h₁ := h Q P l n hn hQ hs hv hS hd p q hq
  have h₂ : ((2:ℝ)^l/2^(l+n)) ≤ v/s := by
    have hh : s ≤ (2:ℝ)^n := by
      rw [← Real.log_le_log_iff hs (by positivity),Real.log_pow]
      exact hgap
    rw [pow_add,div_mul_eq_div_div,div_self (by positivity),div_le_div_iff₀ (by positivity) hs,
      one_mul]
    exact hh.trans (le_mul_of_one_le_left (by positivity) (by linarith))
  have he : F = F₀ + D := by unfold F; rw [referenceLocalGradient_eq]; rfl
  rw [he]
  have h₃ := cellFluctuation_add_le P F₀ D
    (memLp_normalizedStationaryGradient d hs hv l n p q) hD
  refine (mul_le_mul_of_nonneg_left (h₃.trans
    (add_le_add (mul_le_mul_of_nonneg_left h₀ (by norm_num))
      (mul_le_mul_of_nonneg_left (h₁.trans (mul_le_mul_of_nonneg_left h₂
        (by positivity : 0 ≤ C*t))) (by norm_num)))) (by positivity : 0 ≤ s/v)).trans_eq ?_
  field_simp
  ring

end OrientedLines
