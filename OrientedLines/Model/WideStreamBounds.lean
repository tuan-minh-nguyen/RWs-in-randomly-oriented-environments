module

public import OrientedLines.Model.CutOscillation
public import OrientedLines.Model.CutoffMoments

/-! # The cutoff and corner coefficient bounds in (osc.general) -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

variable (d : ℕ) (hs : 0 < S) (hν : 0 < ν) (l n : ℕ)

theorem wide_cutoff_coefficient_le (hd : d = 2 ∨ d = 3) (hv : 3 ≤ ν) (hS : ν ≤ S)
    {c C : ℝ} (hC : 0 < C) (hR : dyadicRange d c C S ν l)
    (x : Lattice) (i j : Axis) :
    let a := lineWeights d S ν
    ‖streamLineCoeffs (dyadicMultipliers d hs hν l) x i j‖^2 / (a i*a j) ≤ 10*Real.pi*C := by
  intro a
  by_cases hij : i = j
  · subst j
    simp [streamLineCoeffs]
    positivity
  have ht : 1 ≤ ν := by linarith
  have hlog := log_cutoff_range ht hS (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n:=l)) hC.le hR.2
  rw [one_div,← inv_pow] at hlog
  have hr : (2:ℝ)⁻¹^l ≤ 1 := pow_le_one₀ (by positivity) (by norm_num)
  have hh : ‖streamLineCoeffs (dyadicMultipliers d hs hν l) x i j‖^2 ≤
      2*Real.pi*(5*C)*S*min (a i) (a j) :=
    norm_sq_cutoff_streamLineCoeffs_anisotropic_le hd ht hS (by positivity) (by positivity) hr
      hlog x i j
  have hm : S * min (a i) (a j) = a i * a j := by
    have h₁ : i.val < d ∨ j.val < d := by
      have hne : i.val ≠ j.val := fun he => hij (Fin.ext he)
      omega
    have ha (k : Axis) : a k ≤ S := by unfold a lineWeights; split <;> first | assumption | exact le_rfl
    rcases h₁ with hi|hj
    · rw [show a i = S from if_pos hi,min_eq_right (ha j)]
    · rw [show a j = S from if_pos hj,min_eq_left (ha i),mul_comm]
  rw [div_le_iff₀ (mul_pos (lineWeights_pos d hs hν i) (lineWeights_pos d hs hν j)),← hm]
  exact hh.trans_eq (by ring)

theorem wide_corner_coefficient_le (hd : d = 2 ∨ d = 3) (Q : Box 3) (hQ : ∀ i, Q.size i = 2^l)
    (z : ↥Q.plaquettes) :
    let a := lineWeights d S ν
    let m := referenceStream d hs hν l n
    let i := z.val.2.1
    let j := z.val.2.2
    ‖streamLineCoeffs m z.val.1 i j - streamLineCoeffs m Q.corner i j‖^2 / (a i*a j) ≤
      12*(2*Real.pi*Real.log 2*ν*meanStepT d S ν/S) := by
  intro a m i j
  have ht : 0 < meanStepT d S ν := by unfold meanStepT; split <;> positivity
  unfold m
  rw [referenceStream_eq_cutoff_sub]
  refine norm_sq_streamLineCoeffs_dyadic_corner_increment_le _ _ l n _ _ _ _ ?_ a
    (lineWeights_pos d hs hν) (by positivity) (fun b _ =>
      normalized_dyadic_band_le_meanStepT hs hν hd (l+b) i j)
  intro k
  have hh := Q.mem_vertices.mp (Q.mem_plaquettes.mp z.property).1 k
  rw [hQ,Nat.cast_pow,Nat.cast_ofNat] at hh
  exact abs_le.mpr (by omega)

theorem unscaled_stream_le (Q : Box 3) (a : Axis → ℝ)
    (ha : ∀ i, 0 < a i) (ha' : ∀ i, a i ≤ S) (G : Box.EdgeField 3) :
    let H := fun x i => (Real.sqrt (a i))⁻¹ * G x i
    Q.edgeInner G G ≤ S * Q.edgeInner H H := by
  intro H
  unfold Box.edgeInner
  rw [← mul_div_assoc,Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun e _ => ?_
  have hh := Q.edgeWeight_pos e.1 e.2
  simp only [H,mul_assoc,← sq,mul_pow,inv_pow,Real.sq_sqrt (ha e.2).le]
  rw [mul_left_comm S]
  apply mul_le_mul_of_nonneg_left _ hh.le
  rw [← mul_assoc,← div_eq_mul_inv]
  exact le_mul_of_one_le_left (sq_nonneg _) ((one_le_div (ha _)).mpr (ha' _))

end OrientedLines
