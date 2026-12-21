module

public import OrientedLines.Model.ContractionMoments

/-! # Auxiliary lengths and the error term in the short comparison -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

private theorem exists_dyadic_ge {x : ℝ} (hx : 1 ≤ x) :
    ∃ j : ℕ, x ≤ (2:ℝ)^j ∧ (2:ℝ)^j < 2*x := by
  obtain ⟨i,hi,hi'⟩ := exists_nat_pow_near hx (by norm_num : (1:ℝ) < 2)
  rcases hi.eq_or_lt with h|h
  · exact ⟨i,h.ge,by linarith⟩
  · exact ⟨i+1,hi'.le,by rw [pow_succ]; linarith⟩

private theorem short_step_length {n : ℕ} {S : ℝ} (hS : 0 < S)
    (h : 198*Real.log S - Real.log 2 ≤ (n:ℝ)*Real.log 2) :
    S^198 ≤ 2*(2:ℝ)^n := by
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow,Real.log_pow]
  norm_num
  linarith

private theorem short_aspect_ratio {n l j k : ℕ} {S : ℝ} (hS : 3 ≤ S)
    (hh : S^198 ≤ 2*(2:ℝ)^n) (hj : (2:ℝ)^j < 2*S^193) (hk : (2:ℝ)^k ≤ 2*Real.sqrt S) :
    let ℓ := (2^j * 2^l * 2^k : ℕ)
    let L := (2^(l+n) : ℕ)
    (ℓ:ℝ)/L ≤ 8/S^4 ∧ 4*ℓ ≤ L := by
  intro ℓ L
  have hS₀ : 0 < S := by linarith
  have hrt : Real.sqrt S ≤ S := Real.sqrt_le_iff.mpr ⟨hS₀.le,by nlinarith⟩
  have h1 : (2:ℝ)^j * 2^k * S^4 ≤ 8*2^n := by
    calc
      _ ≤ 2*S^193 * (2*S) * S^4 := by
        have hk' : (2:ℝ)^k ≤ 2*S := by linarith
        gcongr
      _ = 4*S^198 := by ring
      _ ≤ _ := by linarith only [hh]
  have h2 : (ℓ:ℝ)/L ≤ 8/S^4 := by
    dsimp [ℓ,L]
    push_cast
    rw [pow_add,div_le_div_iff₀ (by positivity) (by positivity)]
    linarith only [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2:ℝ)^l)]
  refine ⟨h2,?_⟩
  have h3 : 8/S^4 ≤ 1/4 := by
    rw [div_le_iff₀ (by positivity)]
    linarith only [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 3) hS 4]
  have h4 := (div_le_iff₀ (by dsimp [L]; positivity : 0 < (L:ℝ))).mp (h2.trans h3)
  exact_mod_cast (show 4*(ℓ:ℝ) ≤ L by linarith)

/-- The aligned subcubes and the comparison rectangle in the short step.
The weaker bound 8/S⁴ for the aspect ratio suffices for the error estimate. -/
theorem exists_short_lengths {dfix : ℕ} (hd : dfix = 2 ∨ dfix = 3)
    {S ν : ℝ} (hν : 3 ≤ ν) (hs : ν ≤ S) (l n : ℕ)
    (hh : 198*Real.log S - Real.log 2 ≤ (n:ℝ)*Real.log 2) :
    ∃ j k N : ℕ, let r := (2^j : ℕ)
                 let β := (2^k : ℕ)
                 let ℓ := r*2^l*β
                 let L := (2^(l+n) : ℕ)
                 2^n = N*r ∧ S^193 ≤ (r:ℝ) ∧ (β:ℝ) ≤ 2*Real.sqrt S ∧
                   ((dfix = 2 ∧ Real.sqrt (S/ν) ≤ (β:ℝ) ∧ (β:ℝ) < 2*Real.sqrt (S/ν)) ∨
                     (dfix = 3 ∧ β = 1)) ∧
                   (ℓ:ℝ)/L ≤ 8/S^4 ∧ 4*ℓ ≤ L := by
  have hS : 3 ≤ S := hν.trans hs
  have hs₀ : 0 < S := by linarith
  have hs₁ : 1 ≤ S := by linarith
  have hν₀ : 0 < ν := by linarith
  obtain ⟨j,hj,hj'⟩ := exists_dyadic_ge (one_le_pow₀ hs₁ (n:=193))
  obtain ⟨k,hk,hβ⟩ : ∃ k : ℕ, (2:ℝ)^k ≤ 2*Real.sqrt S ∧
      ((dfix = 2 ∧ Real.sqrt (S/ν) ≤ (2:ℝ)^k ∧ (2:ℝ)^k < 2*Real.sqrt (S/ν)) ∨
        (dfix = 3 ∧ (2:ℕ)^k = 1)) := by
    rcases hd with h|h
    · obtain ⟨k,hk,hk'⟩ := exists_dyadic_ge
        (Real.one_le_sqrt.mpr ((one_le_div hν₀).mpr hs))
      have hrt := Real.sqrt_le_sqrt (div_le_self hs₀.le (by linarith : 1 ≤ ν))
      exact ⟨k,by linarith,Or.inl ⟨h,hk,hk'⟩⟩
    · exact ⟨0,by rw [pow_zero]; linarith [Real.one_le_sqrt.mpr hs₁],Or.inr ⟨h,rfl⟩⟩
  obtain ⟨hratio,hsize⟩ := short_aspect_ratio (l:=l) hS (short_step_length hs₀ hh) hj' hk
  have hjn : j ≤ n := by
    have ht : (2:ℕ)^j * 2^l ≤ 2^n * 2^l := calc
      _ ≤ 2^j * 2^l * 2^k := Nat.le_mul_of_pos_right _ (by positivity)
      _ ≤ 4*(2^j * 2^l * 2^k) := Nat.le_mul_of_pos_left _ (by norm_num)
      _ ≤ _ := by rwa [mul_comm (2^n),← pow_add 2 l n]
    exact (pow_le_pow_iff_right₀ (by norm_num : 1 < (2:ℕ))).mp
      (Nat.le_of_mul_le_mul_right ht (by positivity))
  refine ⟨j,k,2^(n-j),?_⟩
  dsimp only
  refine ⟨by rw [← pow_add,Nat.sub_add_cancel hjn],by push_cast; exact hj,
    by push_cast; exact hk,?_,hratio,hsize⟩
  push_cast
  exact hβ


theorem short_contraction_error {S ν t z A ρ P : ℝ}
    (hν : 3 ≤ ν) (hs : ν ≤ S) (hk : 128 ≤ Real.log S)
    (ht : (S^2)⁻¹ ≤ t) (hρ : 0 ≤ ρ) (hρ' : ρ ≤ 8/S^4)
    (hz : 0 ≤ z) (hz' : z ≤ A*S^2) (hP : P ≤ Real.exp (-((Real.log S)^2)/64)) :
    ρ^2 * (1+(z/ν)^2) + P ≤ (64*(1+A^2)+1)*t := by
  have hS : 1 ≤ S := by linarith
  have hS₀ : 0 < S := by linarith
  have hν₀ : 0 < ν := by linarith
  have hP' : P ≤ t := by
    apply hP.trans
    apply le_trans _ ht
    rw [← Real.exp_log (by positivity : 0 < (S^2)⁻¹),Real.log_inv,Real.log_pow]
    apply Real.exp_le_exp.mpr
    norm_num
    nlinarith
  have h1 : 1+(z/ν)^2 ≤ (1+A^2)*S^4 := by
    have hz2 := pow_le_pow_left₀ (div_nonneg hz hν₀.le)
      ((div_le_self hz (by linarith : 1 ≤ ν)).trans hz') 2
    linarith only [hz2,one_le_pow₀ hS (n:=4)]
  rw [add_mul,one_mul]
  refine add_le_add ?_ hP'
  calc
    _ ≤ (8/S^4)^2 * ((1+A^2)*S^4) := by gcongr
    _ = 64*(1+A^2)*(S^4)⁻¹ := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (((inv_le_inv₀ (by positivity) (by positivity : 0 < S^2)).2
        (pow_le_pow_right₀ hS (by decide : 2 ≤ 4))).trans ht) (by positivity)

theorem short_cutoff_range {dfix l n : ℕ} {C S ν : ℝ} (hν : 3 ≤ ν) (hs : ν ≤ S)
    (hgap : (n:ℝ)*Real.log 2 ≤ 198*Real.log S + Real.log 2)
    (hr : if dfix = 2 then 1+Real.log ((2:ℝ)^l) ≤ C*Real.sqrt ν*S^(3/2:ℝ)
      else 1+Real.log ((2:ℝ)^l) ≤ C*S^2) :
    if dfix = 2 then 1+Real.log ((2:ℝ)^(l+n)) ≤ (C+200)*Real.sqrt ν*S^(3/2:ℝ)
      else 1+Real.log ((2:ℝ)^(l+n)) ≤ (C+200)*S^2 := by
  have hs₀ : 0 < S := by linarith
  have h1 := log_dyadic_ratio l n
  rw [Real.log_div (by positivity) (by positivity)] at h1
  have h2 : Real.log ((2:ℝ)^(l+n)) ≤ Real.log ((2:ℝ)^l) + 200*S := by
    linarith [Real.log_le_sub_one_of_pos hs₀,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  split at hr <;> rename_i hd
  · rw [if_pos hd]
    have h3 : S ≤ Real.sqrt ν*S^(3/2:ℝ) := calc
      _ = 1*S^(1:ℝ) := by rw [Real.rpow_one,one_mul]
      _ ≤ _ := mul_le_mul (Real.one_le_sqrt.mpr (by linarith))
        (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)) (by positivity) (by positivity)
    linarith only [hr,h2,h3]
  · rw [if_neg hd]
    nlinarith

end OrientedLines
