module

public import OrientedLines.Model.IterationScale

/-! # Uniform bounds for the number and total length of the short steps -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S T ν : ℝ}

/-- Choose the first dyadic multiple at least T^198. -/
theorem exists_iteration_increment (hs : 2 ≤ S) (ht : 1 ≤ T) (h : T ≤ 2*S) :
    ∃ n : ℕ, |(n:ℝ)*Real.log 2-198*Real.log T| ≤ Real.log 2 ∧
      (n:ℝ)*Real.log 2 ≤ 400*Real.log S := by
  have h₂ := Real.log_pos (by norm_num : (1:ℝ) < 2)
  have h₁ := Real.log_nonneg ht
  let n := ⌈198*Real.log T/Real.log 2⌉₊
  have hlo : 198*Real.log T ≤ (n:ℝ)*Real.log 2 := (div_le_iff₀ h₂).mp (Nat.le_ceil _)
  have hhi : (n:ℝ)*Real.log 2 ≤ 198*Real.log T + Real.log 2 := by
    have hh : (n:ℝ) < 198*Real.log T/Real.log 2+1 := Nat.ceil_lt_add_one (by positivity)
    have := (lt_div_iff₀ h₂).mp (sub_lt_iff_lt_add.mpr hh)
    linarith
  exact ⟨n,abs_le.mpr ⟨by linarith,by linarith⟩,
    by linarith [log_le_twice_of_le_twice hs (by linarith) h,Real.log_le_log (by norm_num) hs]⟩

/-- After O(log S) applications the geometric term is at most S⁻². -/
theorem exists_iteration_count {θ : ℝ} (hθ : 0 < θ) (hθ' : θ < 1) :
    ∃ R : ℝ, 0 < R ∧ ∀ S : ℝ, 0 < S → 1 ≤ Real.log S →
      ∃ k : ℕ, (k:ℝ) ≤ R*Real.log S ∧ θ^k ≤ (S^2)⁻¹ := by
  have ht : 0 < -Real.log θ := neg_pos.mpr (Real.log_neg hθ hθ')
  refine ⟨2/(-Real.log θ)+1,by positivity,?_⟩
  intro S hs hl
  have hl' : 0 < Real.log S := by linarith
  let k := ⌈2*Real.log S/(-Real.log θ)⌉₊
  refine ⟨k,?_,?_⟩
  · have h : (k:ℝ) < 2*Real.log S/(-Real.log θ)+1 := Nat.ceil_lt_add_one (by positivity)
    rw [show 2*Real.log S/(-Real.log θ) = 2/(-Real.log θ)*Real.log S by ring] at h
    linarith only [h,hl]
  · have h : 2*Real.log S ≤ (k:ℝ)*(-Real.log θ) := (div_le_iff₀ ht).mp (Nat.le_ceil _)
    apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
    rw [Real.log_pow,Real.log_inv,Real.log_pow]
    push_cast
    linarith

theorem iteration_small_defect (hs : 1 ≤ S) (ht : 0 < T) (h : T ≤ 2*S) :
    S^(-(1:ℝ)/8)/2 ≤ T^(-(1:ℝ)/8) := by
  have hs₀ : 0 < S := by linarith
  have hh : (2:ℝ)⁻¹ ≤ (2:ℝ)^(-(1:ℝ)/8) := by
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
  refine le_trans ?_ (Real.rpow_le_rpow_of_nonpos ht h (by norm_num : -(1:ℝ)/8 ≤ 0))
  rw [Real.mul_rpow (by norm_num) hs₀.le,div_eq_mul_inv,mul_comm]
  exact mul_le_mul_of_nonneg_right hh (by positivity)

private theorem eventually_log_sq_le_rpow {B p : ℝ} (hB : 0 < B) (hp : 0 < p) :
    ∀ᶠ S : ℝ in atTop, B*(Real.log S)^2 ≤ S^p := by
  have h := (isLittleO_log_rpow_rpow_atTop 2 hp).bound (inv_pos.mpr hB)
  filter_upwards [h,eventually_gt_atTop 0] with S hS hs
  simp only [Real.rpow_two,Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (Real.log S)),
    abs_of_pos (Real.rpow_pos_of_pos hs p)] at hS
  exact (le_inv_mul_iff₀ hB).mp hS

/-- The bounds used to close the induction hold simultaneously for every
index i up to R log S. -/
theorem exists_iteration_threshold {H J R : ℝ} (hH : 0 < H) (hJ : 0 < J) (hR : 0 < R) :
    ∃ S₀ : ℝ, 3 ≤ S₀ ∧ ∀ {S ν : ℝ}, S₀ ≤ S → 3 ≤ ν → ν ≤ S →
      1 ≤ Real.log S ∧ ∀ (dfix i : ℕ) (δ : ℝ), (i:ℝ) ≤ R*Real.log S → δ ≤ S^(-(1:ℝ)/6) →
      1+(i:ℝ)*(400*Real.log S) ≤ S ∧
      H*δ+(i:ℝ)*J*meanStepF dfix S ν ≤ S^(-(1:ℝ)/8)/2 := by
  have h1 := eventually_log_sq_le_rpow (by positivity : 0 < 1+400*R) (by norm_num : (0:ℝ) < 1)
  have h2 := eventually_log_sq_le_rpow (by norm_num : (0:ℝ) < 2) (by norm_num : (0:ℝ) < 1/3)
  have h3 := (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/24)).eventually
    (eventually_ge_atTop (2*(H+J*R)))
  obtain ⟨A,hA⟩ := eventually_atTop.1
    ((Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1)).and (h1.and (h2.and h3)))
  refine ⟨max 3 A,le_max_left _ _,?_⟩
  intro S ν hlarge hν hs
  have hs₀ : 0 < S := by linarith
  obtain ⟨hl,ha,hb,hc⟩ := hA S ((le_max_right _ _).trans hlarge)
  change 1 ≤ Real.log S at hl
  change 2*(H+J*R) ≤ S^((1:ℝ)/24) at hc
  have hl₀ : 0 < Real.log S := by linarith
  refine ⟨hl,?_⟩
  intro dfix i δ hi hδ
  constructor
  · rw [Real.rpow_one] at ha
    linarith only [ha,one_le_pow₀ hl (n:=2),mul_le_mul_of_nonneg_right hi hl₀.le]
  · have h4 : meanStepF dfix S ν*Real.log S ≤ S^(-(1:ℝ)/6) := by
      refine (meanStepF_log_le dfix hν hs hl).trans ?_
      rw [div_le_iff₀ (by positivity),Real.sqrt_eq_rpow,← Real.rpow_add hs₀,
        show -(1:ℝ)/6+1/2 = 1/3 by norm_num]
      exact hb
    have hf := (meanStepF_bounds dfix hν hs).1
    calc
      _ ≤ (H+J*R)*S^(-(1:ℝ)/6) := by
        linarith only [mul_le_mul_of_nonneg_left hδ hH.le,
          mul_le_mul_of_nonneg_right hi (mul_pos hJ hf).le,
          mul_le_mul_of_nonneg_left h4 (mul_pos hJ hR).le]
      _ ≤ S^((1:ℝ)/24)*S^(-(1:ℝ)/6)/2 := by
        linarith only [mul_le_mul_of_nonneg_right hc (by positivity : 0 ≤ S^(-(1:ℝ)/6))]
      _ = _ := by rw [← Real.rpow_add hs₀]; norm_num

end OrientedLines
