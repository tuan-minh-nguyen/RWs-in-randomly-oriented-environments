module

public import OrientedLines.Model.WideCellPolynomial

/-! # The odd part of the reference cell datum -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ}

namespace LocalQuadratic

local notation "μ" => environmentLaw dfix

theorem norm_two {F : Environment dfix → ℝ} (h : MemLp F 2 μ) :
    lpNorm F 2 μ = Real.sqrt (∫ ω, F ω^2 ∂μ) := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by norm_num) (by simp) h.1]
  norm_num [Real.sqrt_eq_rpow,Real.norm_eq_abs,sq_abs]

theorem norm_mul (a : ℝ) (f : Environment dfix → ℝ) :
    lpNorm (fun ω => a*f ω) 2 μ = |a| * lpNorm f 2 μ := by
  simpa only [Pi.smul_def,smul_eq_mul,coe_nnnorm,Real.norm_eq_abs] using
    lpNorm_const_smul (p:=2) a f μ

theorem norm_sum {J : Type} (s : Finset J) (f : J → Environment dfix → ℝ)
    (hf : ∀ j ∈ s, IsLineForm (f j)) :
    lpNorm (fun ω => ∑ j ∈ s, f j ω) 2 μ ≤ ∑ j ∈ s, lpNorm (f j) 2 μ := by
  simpa only [← Finset.sum_apply] using lpNorm_sum_le (s:=s) (f:=f)
    (fun j hj => (hf j hj).memLp_two) (by norm_num : (1:ℝ≥0∞) ≤ 2)

private theorem odd_norm_le {X Y : Environment dfix → ℝ} (hX : MemLp X 2 μ)
    (hY : IsLineForm Y) (he : ∀ᵐ ω ∂μ, X (reverse ω) - Y (reverse ω) = X ω - Y ω) :
    lpNorm Y 2 μ ≤ lpNorm X 2 μ := by
  have hm := hY.memLp_two
  have hzero := hY.integral_mul_even (g:=fun ω => X ω - Y ω) he
  rw [norm_two hm,norm_two hX]
  apply Real.sqrt_le_sqrt
  have hi := hm.integrable_mul (hX.sub hm)
  have hh : Integrable (fun ω => Y ω * (X ω - Y ω)) μ := hi
  have hb := integral_mono hm.integrable_sq
    (hX.integrable_sq.sub (hh.const_mul 2))
    (show (fun ω => Y ω^2) ≤ fun ω => X ω^2 - 2 * (Y ω * (X ω - Y ω)) from
      fun ω => by dsimp; nlinarith only [sq_nonneg (X ω - Y ω)])
  simp only [Pi.sub_apply] at hb
  rwa [integral_sub hX.integrable_sq (hh.const_mul 2),integral_const_mul,hzero,mul_zero,sub_zero] at hb

variable {J : Type} [Fintype J]

/-- The contribution of the linear terms can be estimated from the full datum
by reversing all the signs. No independence between the factors is needed. -/
theorem linear_part_le (b : ℝ) (w a : J → ℝ)
    (u : Environment dfix → ℝ) (v z : J → Environment dfix → ℝ)
    (hu : IsLineForm u) (hv : ∀ f, IsLineForm (v f)) (hz : ∀ f, IsLineForm (z f))
    (X : Environment dfix → ℝ)
    (he : ∀ ω, X ω = b + u ω + ∑ f, w f * v f ω * (a f + z f ω)) :
    MemLp X 2 μ ∧ lpNorm u 2 μ ≤ lpNorm X 2 μ +
      ∑ f, |w f| * lpNorm (v f) 2 μ * |a f| := by
  let A := fun f ω => w f * a f * v f ω
  let D := fun ω => ∑ f, A f ω
  let Y := fun ω => u ω + D ω
  have hA (f) : IsLineForm (A f) := (hv f).const_mul _
  have hD : IsLineForm D := IsLineForm.finset_sum _ _ (fun f _ => hA f)
  have hY : IsLineForm Y := hu.add hD
  have he' (ω) : X ω - Y ω = b + ∑ f, w f * (v f ω * z f ω) := by
    rw [he]
    unfold Y D A
    simp_rw [mul_add,Finset.sum_add_distrib]
    rw [show (∑ f, w f * v f ω * a f) = ∑ f, w f * a f * v f ω from
      Finset.sum_congr rfl fun f _ => by ring]
    simp_rw [mul_assoc (w _) (v _ ω)]
    ring
  have hm : MemLp X 2 μ := by
    have h := (memLp_const b).add (memLp_finsetSum univ
      (fun f _ => ((hv f).product (hz f)).1.const_mul (w f)))
    exact (h.add hY.memLp_two).ae_eq (ae_of_all _ fun ω => (sub_eq_iff_eq_add.mp (he' ω)).symm)
  have ho : lpNorm Y 2 μ ≤ lpNorm X 2 μ := by
    apply odd_norm_le hm hY
    filter_upwards [ae_all_iff.mpr fun f => (hv f).ae_reverse,
      ae_all_iff.mpr fun f => (hz f).ae_reverse] with ω h₁ h₂
    simp only [he',h₁,h₂,neg_mul_neg]
  refine ⟨hm,?_⟩
  rw [show u = Y - D by funext ω; simp [Y]]
  refine (lpNorm_sub_le hY.memLp_two (by norm_num)).trans (add_le_add ho ?_)
  refine (norm_sum univ A (fun f _ => hA f)).trans_eq (Finset.sum_congr rfl fun f _ => ?_)
  unfold A
  rw [norm_mul,abs_mul]
  ring

end LocalQuadratic
end OrientedLines
