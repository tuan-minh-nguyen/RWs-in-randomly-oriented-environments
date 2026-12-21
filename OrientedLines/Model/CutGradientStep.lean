module

public import OrientedLines.Model.CutGradientDifference

/-! # Adjacent parallel edges in the cutoff gradient estimate -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S ν : ℝ}

private theorem bandGradient_norms (d : ℕ) (hs : 0 < S) (hν : 0 < ν) (p : Axis → ℝ)
    (hd : d = 2 ∨ d = 3) (hS : ν ≤ S) (hp : ∑ j, p j^2 ≤ 1) (k : ℕ)
    (hk : 2 ≤ (2:ℝ)^k) :
    let f := bandCorrector d hs hν p k
    let t := meanStepT d S ν
    (∀ j, Real.sqrt S * ‖gradientLp j f‖ ≤ 2*Real.sqrt t) ∧
      Real.sqrt S * ‖f‖ ≤ 3*2^k*Real.sqrt t := by
  intro f t
  have ht : 0 < t := by unfold t meanStepT; split <;> positivity
  constructor
  · intro j
    have ha : ν ≤ lineWeights d S ν j := by unfold lineWeights; split <;> first | assumption | exact le_rfl
    have he := (reference_band_entry_le d hs hν p k hd hS hp hk j).1
    have he' : ‖gradientLp j f‖^2 ≤ 2*t/S := by
      refine he.trans ((div_le_iff₀ (hν.trans_le ha)).mpr ?_)
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2*t/S))
      unfold t
      ring
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt hs.le,Real.sq_sqrt ht.le]
    linarith only [(le_div_iff₀ hs).mp he',ht]
  · have he := (reference_band_variances hs hν hd hS hk p hp).2.1
    rw [← div_eq_mul_inv] at he
    have he' : S * ((2:ℝ)^k)⁻¹^2 * ‖f‖^2 ≤ 8*t := he
    have hr := mul_le_mul_of_nonneg_right he' (by positivity : 0 ≤ ((2:ℝ)^k)^2)
    rw [mul_assoc (_*_) (‖f‖^2),mul_comm (‖f‖^2),← mul_assoc,inv_pow,
      mul_assoc S,inv_mul_cancel₀ (by positivity),mul_one] at hr
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt hs.le,Real.sq_sqrt ht.le,mul_pow]
    linarith only [hr,show 0 ≤ t*((2:ℝ)^k)^2 by positivity]

private theorem bandGradient_second_difference (d : ℕ) (hs : 0 < S) (hν : 0 < ν)
    (p : Axis → ℝ) (k : ℕ) (hk : 2 ≤ (2:ℝ)^k) (j i : Axis) :
    let g := gradientLp j (bandCorrector d hs hν p k)
    ‖gradientLp i g‖ ≤ 2/(2:ℝ)^k * ‖g‖ := by
  have h := bandCorrector_gradient_increment d hs hν p k (by linarith) j (unitVec i) 0
  have he : (∑ j, ((unitVec i) j:ℝ)^2) = 1 := by
    rw [Finset.sum_eq_single i]
    · simp [unitVec]
    · intro j _ hji
      simp [unitVec,Pi.single_eq_of_ne hji]
    · simp
  simp only [sub_zero,transLp_zero,he,Real.sqrt_one,one_mul] at h
  exact h

private theorem combine_step_bounds {r C t s x y z : ℝ} (hr : 0 < r) (hc : 0 ≤ C)
    (hx : s*x ≤ 2*t) (hy : s*y ≤ 2*t) (hz : s*z ≤ 3*r*t) :
    s*((2/r*x + C/r*x) + (C/r*y + C/r^2*z)) ≤ (4+7*C)*t/r := by
  have h₁ := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ 2/r)
  have h₂ := mul_le_mul_of_nonneg_left hx (by positivity : 0 ≤ C/r)
  have h₃ := mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ C/r)
  have h₄ := mul_le_mul_of_nonneg_left hz (by positivity : 0 ≤ C/r^2)
  refine (le_of_eq ?_).trans ((add_le_add (add_le_add h₁ h₂) (add_le_add h₃ h₄)).trans_eq ?_)
  · ring
  · field_simp
    ring

theorem exists_cut_gradient_step (d : ℕ) :
    ∃ A : ℝ, 0 < A ∧ ∀ (U : Box 3) {s v : ℝ} (hs : 0 < s) (hv : 0 < v),
      v ≤ s → (d = 2 ∨ d = 3) → ∀ p : Axis → ℝ, (∑ j, p j^2) ≤ 1 →
      ∀ k : ℕ, 2 ≤ (2:ℝ)^k →
      let f := bandCorrector d hs hv p k
      let g := referenceGradientErrorLp U (2^k) (lineWeights d s v) f
      ∀ (x : Lattice) (j i : Axis),
      ‖g (x+unit i) j - g x j‖ ≤ A * Real.sqrt (meanStepT d s v) / 2^k := by
  obtain ⟨C,hC,h⟩ := Box.exists_cubeCutoff_difference_bounds
  refine ⟨4+7*C,by positivity,?_⟩
  intro U s v hs hv hS hd p hp k hk f g x j i
  have hη := h U ((2:ℝ)^k) (by positivity)
  have ha : lineWeights d s v j ≤ s := by unfold lineWeights; split <;> first | assumption | exact le_rfl
  obtain ⟨h₁,h₂⟩ := bandGradient_norms d hs hv p hd hS hp k hk
  have hh := cutGradientDifference_step U f (fun y => (hη y).2.1) (fun y => (hη y).2.2)
    x j i (bandGradient_second_difference d hs hv p k hk j i)
  simp only [g,referenceGradientErrorLp_eq,← smul_sub,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),Nat.cast_pow,Nat.cast_ofNat]
  refine (mul_le_mul (Real.sqrt_le_sqrt ha) hh (norm_nonneg _) (Real.sqrt_nonneg _)).trans ?_
  exact combine_step_bounds (by positivity) hC (h₁ j) (h₁ i) h₂

end OrientedLines
