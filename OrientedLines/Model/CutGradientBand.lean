module

public import OrientedLines.Model.CutGradientStrip

/-! # Oscillation of one band of the cutoff correction -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S ν : ℝ}

variable {U : Box 3}

private theorem cut_band_weight {r t R L A : ℝ} (hr : 1 ≤ r) (ht : 0 ≤ t) (hL : 0 < L) :
    72*(4*r+1)/L * (3*R*(A*Real.sqrt t/r))^2 ≤
      (3240*A^2) * t * (R/L) * (R/r) := by
  have hr₀ : 0 < r := lt_of_lt_of_le one_pos hr
  have h₁ : 72*(4*r+1)/L ≤ 72*(5*r)/L := by
    exact div_le_div_of_nonneg_right (by linarith) hL.le
  refine (mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)).trans_eq ?_
  rw [mul_pow,div_pow,mul_pow A,Real.sq_sqrt ht]
  field_simp
  ring

/-- The factor R/ρ is squared in the corner estimate. The strip fraction
ρ/L reduces one of these factors to R/L. -/
theorem cut_gradient_band_oscillation (d : ℕ) :
    ∃ B : ℝ, 0 < B ∧ ∀ (Q : Box 3) (P : Partition Q) (l N : ℕ),
      (∀ i, Q.size i = 2^N) → (∀ a i, (P.cell a).size i = 2^l) →
      ∀ {s v : ℝ} (hs : 0 < s) (hv : 0 < v), v ≤ s → (d = 2 ∨ d = 3) →
      ∀ p : Axis → ℝ, (∑ j, p j^2) ≤ 1 → ∀ k ∈ Finset.Ioc l N,
      let F := referenceGradientError Q (2^k) (lineWeights d s v) (bandCorrector d hs hv p k)
      cellSecondMoment P (cellFluctuation F) ≤
        B * meanStepT d s v * ((2:ℝ)^l/2^N) * (2^l/2^k) := by
  obtain ⟨A,hA,h⟩ := exists_cut_gradient_step d
  refine ⟨3240*A^2,by positivity,?_⟩
  intro Q P l N hn hQ s v hs hv hS hd p hp k hk F
  have hl := (Finset.mem_Ioc.mp hk).1
  have hr : 2 ≤ (2:ℝ)^k := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show 1 ≤ k by omega)
  have ht : 0 < meanStepT d s v := by unfold meanStepT; split <;> positivity
  let a := lineWeights d s v
  let f := bandCorrector d hs hv p k
  let g := referenceGradientErrorLp Q (2^k) a f
  let T := A * Real.sqrt (meanStepT d s v) / 2^k
  have hT : 0 ≤ T := by unfold T; positivity
  have hdiff (b : P.Index) (e : Lattice × Axis) (he : e ∈ (P.cell b).edges) :
      (∫ ω, (F ω e.1 e.2 - F ω (P.cell b).corner e.2)^2 ∂environmentLaw d) ≤
        (3*((2^l:ℕ):ℝ)*T)^2 := by
    have hi := norm_sub_corner_le (fun x => g x e.2) (P.cell b) (hQ b)
      ((P.cell b).mem_edges.mp he).1 hT (fun x i => h Q hs hv hS hd p hp k hr x e.2 i)
    refine le_trans (le_of_eq ?_) (pow_le_pow_left₀ (norm_nonneg _) hi 2)
    rw [l2_norm_sq_eq_integral]
    apply integral_congr_ae
    let y := (P.cell b).corner
    filter_upwards [Lp.coeFn_sub (g e.1 e.2) (g y e.2),
      ae_referenceGradientErrorLp Q (2^k) a f e.1 e.2,
      ae_referenceGradientErrorLp Q (2^k) a f y e.2] with ω h₁ h₂ h₃
    rw [h₁,Pi.sub_apply,Real.norm_eq_abs,sq_abs]
    exact congrArg₂ (fun x y : ℝ => (x-y)^2) h₂.symm h₃.symm
  have hr' : (2:ℕ)^l ≤ 2^k := Nat.pow_le_pow_right (by decide) hl.le
  have hb := cellFluctuation_strip_le P hn (by positivity) hQ hr' F
    (memLp_referenceGradientError Q (2^k) a f)
    (referenceGradientError_zero Q (2^k) (by positivity) a f) _ hdiff
  push_cast at hb
  exact hb.trans (cut_band_weight (by linarith) ht.le (by positivity))

end OrientedLines
