module

public import OrientedLines.Model.LocalOddPart

/-! # Pointwise second moments of the cutoff gradient -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S ν : ℝ}

namespace LocalQuadratic

local notation "μ" => environmentLaw dfix

private theorem norm_cut (U : Box 3) (ρ : ℕ) (f : EnvL2 dfix) (x : Lattice) (j : Axis)
    {C : ℝ} (hd : |U.cubeCutoff ρ (x+unit j) - U.cubeCutoff ρ x| ≤ C/(ρ:ℝ))
    (hm : MemLp (fun ω => referenceCutGradient U ρ f ω x j) 2 μ) :
    lpNorm (fun ω => referenceCutGradient U ρ f ω x j) 2 μ ≤
      ‖gradientLp j f‖ + C/(ρ:ℝ)*‖f‖ := by
  let a := U.cubeCutoff ρ (x+unit j)
  let b := U.cubeCutoff ρ x
  let g := a • transLp (x+unit j) f - b • transLp x f
  have he : (∫ ω, (referenceCutGradient U ρ f ω x j)^2 ∂μ) = ‖g‖^2 := by
    rw [l2_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_sub (a • transLp (x+unit j) f) (b • transLp x f),
      Lp.coeFn_smul a (transLp (x+unit j) f), Lp.coeFn_smul b (transLp x f),
      coeFn_transLp (x+unit j) f, coeFn_transLp x f] with ω h₁ h₂ h₃ h₄ h₅
    rw [Real.norm_eq_abs,sq_abs,show g ω = _ from h₁,Pi.sub_apply,h₂,h₃,Pi.smul_apply,
      Pi.smul_apply,h₄,h₅]
    rfl
  rw [norm_two hm,he,Real.sqrt_sq (norm_nonneg _)]
  rw [show g = a • (transLp (x+unit j) f - transLp x f) + (a-b) • transLp x f by
    unfold g; rw [smul_sub,sub_smul]; abel]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,norm_transLp_forward_sub,
    (transLp x).norm_map,abs_of_nonneg (U.cubeCutoff_nonneg _ _)]
  exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) (U.cubeCutoff_le_one _ _))
    (mul_le_mul_of_nonneg_right hd (norm_nonneg _))

theorem centered_gradient_norm (d : ℕ) (hd : d = 2 ∨ d = 3) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (U : Box 3) (l n : ℕ) {S ν : ℝ} (hs : 0 < S) (hν : 0 < ν),
      3 ≤ ν → ν ≤ S → ∀ p q : Axis → ℝ, (∑ j, q j^2) ≤ 1 → ∀ x j,
        lpNorm (fun ω => (referenceTrialPair d U l (l+n) hs hν p q ω).1 x j -
          referenceGradientData d S ν p j) 2 (environmentLaw d) ≤ C * n := by
  obtain ⟨C,hC,hη⟩ := Box.exists_cubeCutoff_difference_bounds
  refine ⟨2+3*C,by positivity,?_⟩
  intro U l n s v hs hv h₃ hS p q hq x j
  let f := bandCorrector d hs hv q
  let G := fun k ω => referenceCutGradient U (2^k) (f k) ω x j
  have hG (k) : IsLineForm (G k) := isLineForm_referenceCutGradient d hs hv q U k x j
  have h₁ : 1 ≤ Real.sqrt s := Real.one_le_sqrt.mpr (by linarith)
  have h₂ : Real.sqrt (meanStepT d s v) ≤ 1 :=
    Real.sqrt_le_one.mpr (meanStepT_bounds h₃ hS d).2.2
  have h (k : ℕ) (hk : k ∈ Finset.Ioc l (l+n)) :
      lpNorm (G k) 2 (environmentLaw d) ≤ 2+3*C := by
    have hk₁ : 1 ≤ k := by have := (Finset.mem_Ioc.mp hk).1; omega
    have hk₂ : 2 ≤ (2:ℝ)^k := by
      simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hk₁
    have hη' := (hη U (↑(2^k : ℕ) : ℝ) (by positivity) x).2.1 j
    have hh := norm_cut (C:=C) U (2^k) (f k) x j hη' (hG k).memLp_two
    rw [Nat.cast_pow,Nat.cast_ofNat] at hh
    obtain ⟨hg,hf⟩ := bandGradient_norms d hs hv q hd hS hq k hk₂
    have hgrad : ‖gradientLp j (f k)‖ ≤ 2 :=
      (le_mul_of_one_le_left (norm_nonneg _) h₁).trans ((hg j).trans
        (mul_le_of_le_one_right (by norm_num) h₂))
    have hpot : ‖f k‖ ≤ 3*2^k :=
      (le_mul_of_one_le_left (norm_nonneg _) h₁).trans (hf.trans
        (mul_le_of_le_one_right (by positivity) h₂))
    exact hh.trans (add_le_add hgrad ((mul_le_mul_of_nonneg_left hpot
      (by positivity : 0 ≤ C/2^k)).trans_eq (by field_simp)))
  simp only [referenceTrialPair,referenceBoundaryPair,Pi.add_apply,constField,Finset.sum_apply,
    add_sub_cancel_left]
  refine (norm_sum (Finset.Ioc l (l+n)) G (fun k _ => hG k)).trans ((Finset.sum_le_sum h).trans_eq ?_)
  simp [Nat.card_Ioc,mul_comm,mul_add]

end LocalQuadratic
end OrientedLines
