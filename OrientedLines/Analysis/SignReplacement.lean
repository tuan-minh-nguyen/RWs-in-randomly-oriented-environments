module

public import OrientedLines.Analysis.ReplacementStep
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! # Integration by parts for independent symmetric signs -/

@[expose] public section


namespace OrientedLines
open Set Finset

/-- The replacement estimate for a symmetric variable taking the two values -1 and 1,
in the form of an average over those two values. -/
theorem abs_two_sign_ibp {a a₁ a₂ a₃ : ℝ → ℝ} {M : ℝ}
    (h1 : ∀ s ∈ Set.Icc (-1:ℝ) 1, HasDerivAt a (a₁ s) s)
    (h2 : ∀ s ∈ Set.Icc (-1:ℝ) 1, HasDerivAt a₁ (a₂ s) s)
    (h3 : ∀ s ∈ Set.Icc (-1:ℝ) 1, HasDerivAt a₂ (a₃ s) s)
    (hM : ∀ s ∈ Set.Icc (-1:ℝ) 1, |a₃ s| ≤ M) :
    |(a 1-a (-1))/2 - (a₁ 1+a₁ (-1))/2| ≤ (2/3)*M := by
  have hpos : (1:ℝ) ∈ Set.Icc (-1:ℝ) 1 := by norm_num
  have hneg : (-1:ℝ) ∈ Set.Icc (-1:ℝ) 1 := by norm_num
  have e1 := abs_sub_taylor_le h1 h2 h3 hM 1 hpos
  have e2 := abs_sub_taylor_le h1 h2 h3 hM (-1) hneg
  have e3 := abs_sub_taylor_one_le h2 h3 hM 1 hpos
  have e4 := abs_sub_taylor_one_le h2 h3 hM (-1) hneg
  norm_num at e1 e2 e3 e4
  rw [abs_le] at e1 e2 e3 e4 ⊢
  constructor <;> linarith

variable {B : Type*} [Fintype B] [DecidableEq B]

/-- The uniform average over all arrays of independent symmetric signs. -/
noncomputable def signAverage (f : (B → Bool) → ℝ) : ℝ :=
  (Fintype.card (B → Bool) : ℝ)⁻¹ * ∑ e, f e

/-- The two signs as real numbers. -/
def signValue (b : Bool) : ℝ := if b then 1 else -1

private def flipSign (b : B) : (B → Bool) ≃ (B → Bool) where
  toFun e := Function.update e b (!e b)
  invFun e := Function.update e b (!e b)
  left_inv e := by
    funext k
    by_cases h : k=b
    · subst k; simp
    · simp [Function.update_of_ne h]
  right_inv e := by
    funext k
    by_cases h : k=b
    · subst k; simp
    · simp [Function.update_of_ne h]

theorem signAverage_add (f g : (B → Bool) → ℝ) :
    signAverage (fun e => f e+g e) = signAverage f+signAverage g := by
  simp [signAverage,Finset.sum_add_distrib,mul_add]

theorem signAverage_sub (f g : (B → Bool) → ℝ) :
    signAverage (fun e => f e-g e) = signAverage f-signAverage g := by
  simp [signAverage,Finset.sum_sub_distrib,mul_sub]

theorem signAverage_const_mul (c : ℝ) (f : (B → Bool) → ℝ) :
    signAverage (fun e => c*f e) = c*signAverage f := by
  simp only [signAverage,← Finset.mul_sum]
  ring

theorem signAverage_sum {I : Type*} (S : Finset I) (f : I → (B → Bool) → ℝ) :
    signAverage (fun e => ∑ i ∈ S, f i e) = ∑ i ∈ S, signAverage (f i) := by
  simp only [signAverage,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem signAverage_mono {f g : (B → Bool) → ℝ} (h : ∀ e, f e ≤ g e) :
    signAverage f ≤ signAverage g :=
  mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun e _ => h e) (by positivity)

theorem abs_signAverage_le (f : (B → Bool) → ℝ) :
    |signAverage f| ≤ signAverage (fun e => |f e|) := by
  unfold signAverage
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ (Fintype.card (B → Bool):ℝ)⁻¹)]
  exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)

private theorem signAverage_flip (b : B) (f : (B → Bool) → ℝ) :
    signAverage (fun e => f (flipSign b e)) = signAverage f := by
  unfold signAverage
  rw [Equiv.sum_comp]

/-- Averaging the two replacements of one sign preserves the original joint average. -/
theorem signAverage_replace (b : B) (f : (B → Bool) → ℝ) :
    signAverage (fun e => (f (Function.update e b true)+f (Function.update e b false))/2) =
      signAverage f := by
  have he (e : B → Bool) :
      f (Function.update e b true)+f (Function.update e b false) = f e+f (flipSign b e) := by
    cases h : e b
    · have hh : Function.update e b false = e := h ▸ Function.update_eq_self b e
      simp [flipSign,h,hh,add_comm]
    · have hh : Function.update e b true = e := h ▸ Function.update_eq_self b e
      simp [flipSign,h,hh]
  simp_rw [he,div_eq_mul_inv,mul_comm _ (2:ℝ)⁻¹,signAverage_const_mul,signAverage_add,signAverage_flip]
  ring

/-- Conditional integration by parts in one sign, with the bound allowed to
depend on the remaining signs. -/
theorem abs_signAverage_ibp (b : B) (f f₁ : (B → Bool) → ℝ)
    (a a₁ a₂ a₃ : (B → Bool) → ℝ → ℝ) (M : (B → Bool) → ℝ)
    (hf : ∀ e, a e 1 = f (Function.update e b true) ∧ a e (-1) = f (Function.update e b false))
    (hf₁ : ∀ e, a₁ e 1 = f₁ (Function.update e b true) ∧ a₁ e (-1) = f₁ (Function.update e b false))
    (h1 : ∀ e s, s ∈ Set.Icc (-1:ℝ) 1 → HasDerivAt (a e) (a₁ e s) s)
    (h2 : ∀ e s, s ∈ Set.Icc (-1:ℝ) 1 → HasDerivAt (a₁ e) (a₂ e s) s)
    (h3 : ∀ e s, s ∈ Set.Icc (-1:ℝ) 1 → HasDerivAt (a₂ e) (a₃ e s) s)
    (hM : ∀ e s, s ∈ Set.Icc (-1:ℝ) 1 → |a₃ e s| ≤ M e) :
    |signAverage (fun e => signValue (e b)*f e)-signAverage f₁| ≤ (2/3)*signAverage M := by
  have hA := signAverage_replace b (fun e => signValue (e b)*f e)
  have hA' (e : B → Bool) :
      (signValue ((Function.update e b true) b)*f (Function.update e b true) +
        signValue ((Function.update e b false) b)*f (Function.update e b false))/2 =
      (a e 1-a e (-1))/2 := by
    simp [signValue,(hf e).1,(hf e).2,sub_eq_add_neg]
  simp_rw [hA'] at hA
  have hB := signAverage_replace b f₁
  simp_rw [← (hf₁ _).1,← (hf₁ _).2] at hB
  rw [← hA,← hB,← signAverage_sub]
  calc
    _ ≤ signAverage (fun e => |(a e 1-a e (-1))/2-(a₁ e 1+a₁ e (-1))/2|) := abs_signAverage_le _
    _ ≤ signAverage (fun e => (2/3)*M e) := signAverage_mono fun e =>
      abs_two_sign_ibp (h1 e) (h2 e) (h3 e) (hM e)
    _ = _ := signAverage_const_mul _ _

end OrientedLines
