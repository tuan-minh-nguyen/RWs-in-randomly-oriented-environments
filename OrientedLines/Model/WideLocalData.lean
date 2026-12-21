module

public import OrientedLines.Model.ReferenceLocalData
public import OrientedLines.Model.WideScale
public import OrientedLines.Model.ReferenceEnergyError

/-! # The estimate (wide.local.data) of Lemma 4.6 -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S ν : ℝ}

theorem inv_dyadic_le_meanStepT (d : ℕ) {c C : ℝ} (hc : 0 < c)
    (hv : 3 ≤ ν) (hS : ν ≤ S) (hlarge : (2/c)^2 ≤ S) {l : ℕ}
    (hR : dyadicRange d c C S ν l) : ((2:ℝ)^l)⁻¹ ≤ meanStepT d S ν := by
  have hs : 0 < S := by linarith
  have h : 2 ≤ c * Real.sqrt S := by
    rw [mul_comm,← div_le_iff₀ hc]
    simpa only [Real.sqrt_sq (by positivity : 0 ≤ 2/c)] using Real.sqrt_le_sqrt hlarge
  have he : S^(3/2:ℝ) = S * Real.sqrt S := by
    rw [show (3/2:ℝ) = 1+1/2 by norm_num,Real.rpow_add hs,Real.rpow_one,Real.sqrt_eq_rpow]
  have hr := hR.1
  rw [he,mul_left_comm,Real.log_pow] at hr
  have h₂ : S^2 ≤ (2:ℝ)^l := by
    rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow]
    norm_num
    linarith only [Real.log_le_sub_one_of_pos hs,mul_le_mul_of_nonneg_left h hs.le,hr]
  exact ((inv_le_inv₀ (by positivity) (by positivity)).mpr h₂).trans (meanStepT_bounds hv hS d).1

theorem meanStepB_le_one_of_wide (d : ℕ) (hv : 3 ≤ ν) (hS : ν ≤ S)
    (hlarge : (16:ℝ)^4 ≤ S) {n : ℕ} (hh : (n:ℝ)*Real.log 2 ≤ wideGap d S) :
    meanStepB d S ν n ≤ 1 := by
  have hs : 0 < S := by linarith
  have h : 16 ≤ S^((1:ℝ)/4) := by
    have he : ((16:ℝ)^4)^((1:ℝ)/4) = 16 := by
      rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 16)]
      norm_num
    exact he.symm.le.trans (Real.rpow_le_rpow (by positivity) hlarge (by norm_num))
  have hr := (wideRate_bounds d hv hS).2
  rw [neg_div,Real.rpow_neg hs.le] at hr
  have h₁ := (meanStepB_sq_le_wideRate d hv hS hh).trans
    (mul_le_mul_of_nonneg_left hr (by norm_num))
  have h₂ : 16*(S^((1:ℝ)/4))⁻¹ ≤ 1 := by
    rw [← div_eq_mul_inv,div_le_one (by positivity)]
    exact h
  nlinarith only [h₁,h₂,sq_nonneg (meanStepB d S ν n-1)]

/-- Both inequalities of (wide.local.data) for the admissible trial pair,
on every partition into cubes of the prescribed side. -/
theorem wide_local_data (d : ℕ) (hd : d = 2 ∨ d = 3) (c₀ C₀ : ℝ) (hc : 0 < c₀) :
    ∃ K : ℝ, 0 < K ∧ ∀ (U : Box 3) (P : Partition U) (l n : ℕ),
      (∀ i, U.size i = 2^(l+n)) → (∀ k i, (P.cell k).size i = 2^l) →
      ∀ {S ν : ℝ} (hs : 0 < S) (hν : 0 < ν), 3 ≤ ν → ν ≤ S →
      max ((2/c₀)^2) (16^4) ≤ S → dyadicRange d c₀ C₀ S ν l →
      (n:ℝ)*Real.log 2 ≤ wideGap d S → ∀ p q : Axis → ℝ,
      (∑ j, p j^2) ≤ 1 → (∑ j, q j^2) ≤ 1 →
      let b := meanStepB d S ν n
      let c := Sum.elim p q
      let F := referenceLocalGradient d hs hν l n U p q
      let G := referenceLocalResidual d hs hν l n U p q
      let H := Real.sqrt (cellSecondMoment P F + cellSecondMoment P G)
      Real.sqrt (cellDatumMoment P F G) ≤ H ∧
        H ≤ Real.sqrt (c ⬝ᵥ (referenceMatrix d b *ᵥ c) + 900*(b^2 + ((2:ℝ)^l)⁻¹^2)) +
          K * Real.sqrt (meanStepT d S ν) := by
  obtain ⟨C,hC,h⟩ := reference_partition_error d
  refine ⟨Real.sqrt C,by positivity,?_⟩
  intro U P l n hn hQ s v hs hv hv₃ hS hlarge hR hh p q hp hq b c F G H
  obtain ⟨h₁,h₂⟩ := max_le_iff.mp hlarge
  have hr := inv_dyadic_le_meanStepT d hc hv₃ hS h₁ hR
  have ht : 0 < meanStepT d s v := lt_of_lt_of_le (by positivity) hr
  have hb := meanStepB_le_one_of_wide d hv₃ hS h₂ hh
  have he := h U P l n hn hQ hs hv hv₃ hS hd hb hr p q hp hq
  have hA := (abs_le.mp (reference_energy_error d hd hs hv hv₃ hS l n p q hp hq)).2
  have hU := U.volume_pos_iff.mpr fun i => by rw [hn]; positivity
  rw [← Real.sqrt_mul hC.le]
  exact reference_local_moments hs hv l n p q hd P hU (mul_pos hC ht)
    (sub_le_iff_le_add'.mp hA) he

end OrientedLines
