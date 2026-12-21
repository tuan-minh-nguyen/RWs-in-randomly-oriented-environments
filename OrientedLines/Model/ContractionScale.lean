module

public import OrientedLines.Model.MatrixMoments

/-! # Choosing the moment order in the short comparison of Proposition 4.2 -/

@[expose] public section
open Filter
namespace OrientedLines
open Analysis

private theorem exists_log_square_le_exp (A : ℝ) :
    ∃ S₀ : ℝ, 1 ≤ S₀ ∧ ∀ S : ℝ, S₀ ≤ S →
      1152 ≤ Real.log S ∧ A*(Real.log S)^2 ≤ Real.exp (Real.log S/32) := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (2:ℝ) (1/32) (by norm_num)
  have hh := (tendsto_const_nhds (x:=A)).mul ht
  rw [mul_zero] at hh
  obtain ⟨x₀,hx₀⟩ := eventually_atTop.1 ((tendsto_order.1 hh).2 1 zero_lt_one)
  refine ⟨Real.exp (max 1152 x₀),Real.one_le_exp (le_trans (by norm_num) (le_max_left _ _)),?_⟩
  intro S hS
  have h := Real.log_le_log (Real.exp_pos _) hS
  rw [Real.log_exp] at h
  have h' := hx₀ _ ((le_max_right _ _).trans h)
  change A*((Real.log S)^(2:ℝ)*Real.exp (-(1/32)*Real.log S)) < 1 at h'
  rw [Real.rpow_two,show -(1/32)*Real.log S = -(Real.log S/32) by ring,
    Real.exp_neg,← mul_assoc,← div_eq_mul_inv,div_lt_one (Real.exp_pos _)] at h'
  exact ⟨(le_max_left _ _).trans h,h'.le⟩

private theorem meanStepT_le_exp {S ν : ℝ} (hν : 3 ≤ ν) (hS : ν ≤ S) (dfix : ℕ) :
    meanStepT dfix S ν ≤ Real.exp (-(Real.log S)/2) := by
  have hs : 1 ≤ S := by linarith
  have hs₀ : 0 < S := by linarith
  have he : Real.exp (-(Real.log S)/2) = (Real.sqrt S)⁻¹ := by
    rw [Real.sqrt_eq_rpow,Real.rpow_def_of_pos hs₀,← Real.exp_neg]
    congr 1
    ring
  rw [he]
  unfold meanStepT
  split
  · apply (inv_le_inv₀ (by positivity) (by positivity)).2
    exact (Real.sqrt_le_sqrt (le_mul_of_one_le_right hs₀.le (by linarith : 1 ≤ ν))).trans
      (le_mul_of_one_le_left (by positivity) (by linarith))
  · apply (inv_le_inv₀ (by positivity) (by positivity)).2
    exact (Real.sqrt_le_iff.mpr ⟨hs₀.le,le_self_pow₀ hs (by decide)⟩).trans
      (le_mul_of_one_le_left hs₀.le (by linarith))

/-- For a logarithmic separation between cutoffs, the union over at most
(2 S⁵)³ cubes preserves exponential decay in the square of log S. -/
theorem exists_short_matrix_tail_scale (C M : ℝ) (hC : 0 < C) (hM : 0 ≤ M) :
    ∃ S₀ : ℝ, 1 ≤ S₀ ∧ ∀ (dfix : ℕ) (S ν h δ : ℝ),
      S₀ ≤ S → 3 ≤ ν → ν ≤ S → 0 ≤ h → h ≤ M*Real.log S + Real.log 2 →
      0 ≤ δ → δ ≤ S^(-(1:ℝ)/8) →
      let t := meanStepT dfix S ν
      let b := 2*h*ν*t/(Real.pi*S)
      let k := Real.log S
      2 ≤ k ∧ δ ≤ 1 ∧ b ≤ 1 ∧
      (2*S^5)^3 * (C*k^2*(δ+Real.sqrt b+Real.sqrt (t+δ/ν^2)))^k ≤
        Real.exp (-(k^2)/64) := by
  obtain ⟨S₀,hS₀,hscale⟩ := exists_log_square_le_exp (4*C+2*(M+1))
  refine ⟨S₀,hS₀,?_⟩
  intro dfix S ν h δ hs hν hS hh hgap hδ hδ' t b k
  obtain ⟨hk,hA⟩ := hscale S hs
  change 1152 ≤ k at hk
  change (4*C+2*(M+1))*k^2 ≤ Real.exp (k/32) at hA
  have hS₀' : 0 < S := zero_lt_one.trans_le (hS₀.trans hs)
  have hν₀ : 0 < ν := by linarith
  have ht : 0 < t := lt_of_lt_of_le (by positivity) (meanStepT_bounds hν hS dfix).1
  have hk₀ : 0 < k := by linarith
  have hC' : 4*C*k^2 ≤ Real.exp (k/32) :=
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (sq_nonneg _)).trans hA
  have hh' : 2*h ≤ Real.exp (k/32) := by
    have hlog : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    change h ≤ M*k + Real.log 2 at hgap
    have h₁ : 2*h ≤ 2*(M+1)*k := by linarith only [hlog,hgap,hk]
    have h₂ : k ≤ k^2 := le_self_pow₀ (by linarith) (by decide)
    exact h₁.trans ((mul_le_mul (le_add_of_nonneg_left (by positivity)) h₂ hk₀.le (by positivity)).trans hA)
  have hδe : δ ≤ Real.exp (-k/8) := by
    rw [Real.rpow_def_of_pos hS₀',show Real.log S * (-(1:ℝ)/8) = -k/8 by unfold k; ring] at hδ'
    exact hδ'
  have hte : t ≤ Real.exp (-k/2) := meanStepT_le_exp hν hS dfix
  have hbe : b ≤ Real.exp (-k/8) := by
    have hr : ν/(Real.pi*S) ≤ 1 := (div_le_one (by positivity)).mpr
      (hS.trans (le_mul_of_one_le_left hS₀'.le (by linarith [Real.pi_gt_three])))
    have he : b = 2*h*t*(ν/(Real.pi*S)) := by unfold b; ring
    rw [he]
    refine (mul_le_of_le_one_right (by positivity) hr).trans ((mul_le_mul hh' hte ht.le
      (Real.exp_pos _).le).trans ?_)
    rw [← Real.exp_add,Real.exp_le_exp]
    linarith only [hk₀]
  have he1 : Real.exp (-k/8) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  refine ⟨by linarith,hδe.trans he1,hbe.trans he1,?_⟩
  have he : (Real.exp (-k/16))^2 = Real.exp (-k/8) := by
    rw [pow_two,← Real.exp_add]
    congr 1
    ring
  have he₂ : Real.exp (-k/8) ≤ Real.exp (-k/16) := Real.exp_le_exp.mpr (by linarith)
  have hb' : Real.sqrt b ≤ Real.exp (-k/16) :=
    Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,he.symm ▸ hbe⟩
  have hα : Real.sqrt (t+δ/ν^2) ≤ 2*Real.exp (-k/16) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,he]
    have h₁ := hte.trans (Real.exp_le_exp.mpr (show -k/2 ≤ -k/8 by linarith))
    have h₂ := (div_le_self hδ (show 1 ≤ ν^2 by nlinarith)).trans hδe
    linarith only [h₁,h₂,Real.exp_pos (-k/8)]
  have hbase : C*k^2*(δ+Real.sqrt b+Real.sqrt (t+δ/ν^2)) ≤ Real.exp (-k/32) := by
    have h1 : δ+Real.sqrt b+Real.sqrt (t+δ/ν^2) ≤ 4*Real.exp (-k/16) := by
      linarith only [hδe,he₂,hb',hα]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ C*k^2)).trans ?_
    rw [show C*k^2*(4*Real.exp (-k/16)) = 4*C*k^2*Real.exp (-k/16) by ring]
    refine (mul_le_mul_of_nonneg_right hC' (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add]
    congr 1
    ring
  have hcount : (2*S^5)^3 ≤ Real.exp (18*k) := by
    have h₂ : 2 ≤ S := by linarith
    refine (pow_le_pow_left₀ (by positivity) (mul_le_mul_of_nonneg_right h₂
      (show 0 ≤ S^5 by positivity)) 3).trans_eq ?_
    rw [show (S*S^5)^3 = S^18 by ring,← Real.rpow_natCast,Real.rpow_def_of_pos hS₀']
    norm_num
    rw [mul_comm]
  refine (mul_le_mul hcount (Real.rpow_le_rpow (by positivity) hbase hk₀.le)
    (by positivity) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_mul,← Real.exp_add,Real.exp_le_exp]
  nlinarith only [hk,hk₀]

end OrientedLines
