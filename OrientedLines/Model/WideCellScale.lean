module

public import OrientedLines.Model.WideCoefficientBound
public import OrientedLines.Model.WideLocalSquare

/-! # Normalization of the polynomials in the mean reference estimate -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S ν : ℝ}

namespace LocalQuadratic
open MvPolynomial

local notation "μ" => environmentLaw dfix
local notation "I" => Axis ⊕ Axis

/-- A deterministic multiplier for one cell, measured in terms of the second
moment already estimated in (wide.local.data). -/
noncomputable def cellScale (A : ℝ) (X : Environment dfix → I → ℝ) : ℝ :=
  A + Real.sqrt (∫ ω, ∑ i, X ω i ^ 2 ∂μ)

theorem cellScale_sq_le (A : ℝ) (X : Environment dfix → I → ℝ) :
    cellScale A X ^ 2 ≤ 2*A^2 + 2*(∫ ω, ∑ i, X ω i ^ 2 ∂μ) := by
  let t := ∫ ω, ∑ i, X ω i ^ 2 ∂μ
  have ht : 0 ≤ t := integral_nonneg fun ω => Finset.sum_nonneg fun _ _ => sq_nonneg _
  change (A + Real.sqrt t)^2 ≤ 2*A^2 + 2*t
  nlinarith only [sq_nonneg (A-Real.sqrt t),Real.sq_sqrt ht]

theorem partition_scale_sq_le {U : Box 3} (P : Partition U) (hU : 0 < U.volume) (A : ℝ)
    (F G : Box 3 → Environment dfix → Box.EdgeField 3) :
    (∑ k : P.Index, ((P.cell k).volume:ℝ)/U.volume * cellScale A (cellDatum F G (P.cell k))^2) ≤
      2*A^2 + 2*cellDatumMoment P F G := by
  let w := fun k : P.Index => ((P.cell k).volume:ℝ)/U.volume
  let E := fun k => ∫ ω, ∑ i, cellDatum F G (P.cell k) ω i ^ 2 ∂μ
  calc
    _ ≤ ∑ k, (w k * (2*A^2) + 2*(w k * E k)) := by
      apply Finset.sum_le_sum
      intro k _
      refine (mul_le_mul_of_nonneg_left (cellScale_sq_le A (cellDatum F G (P.cell k)))
        (show 0 ≤ w k by unfold w; positivity)).trans_eq ?_
      unfold E
      ring
    _ = _ := by
      rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,show ∑ k, w k = 1 from
        partition_volume_ratios P hU,one_mul]
      rfl

theorem normalize_polynomial {K : Type} [DecidableEq K] {A D : ℝ} (hA : 0 < A) (hD : 1 ≤ D)
    (X : Environment dfix → I → ℝ) (P : I → MvPolynomial K ℝ)
    (hP : ∀ i, (P i).totalDegree ≤ 2)
    (h : ∀ i, MemLp (fun ω => X ω i) 2 μ ∧
      coeffAbsSum (P i) ≤ lpNorm (fun ω => X ω i) 2 μ + A*D) :
    let r := cellScale A X
    let Q := fun i => C r⁻¹ * P i
    0 < r ∧ (∀ i, (Q i).totalDegree ≤ 2) ∧ (∀ i, coeffAbsSum (Q i) ≤ D) ∧
      ∀ (y : K → ℝ) i, eval y (P i) = r * eval y (Q i) := by
  intro r Q
  have hr : 0 < r := add_pos_of_pos_of_nonneg hA (Real.sqrt_nonneg _)
  refine ⟨hr,?_,?_,?_⟩
  · intro i
    unfold Q
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C,zero_add]
    exact hP i
  · intro i
    have hI := integrable_finsetSum (Finset.univ : Finset (Axis ⊕ Axis))
      (fun j _ => (h j).1.integrable_sq)
    have hm := integral_mono (h i).1.integrable_sq hI
      (fun ω => Finset.single_le_sum (f:=fun j => X ω j^2) (fun _ _ => sq_nonneg _) (mem_univ i))
    unfold Q
    rw [coeffAbsSum_C_mul,abs_of_pos (inv_pos.mpr hr),inv_mul_le_iff₀ hr]
    apply (h i).2.trans
    rw [norm_two (h i).1]
    unfold r cellScale
    rw [add_mul,add_comm (_*D)]
    exact add_le_add_left ((Real.sqrt_le_sqrt hm).trans
      (le_mul_of_one_le_right (Real.sqrt_nonneg _) hD)) _
  · intro y i
    simp only [Q,map_mul,eval_C,mul_inv_cancel_left₀ hr.ne']

theorem exists_scale_constant (d : ℕ) {C : ℝ} (hC : 0 ≤ C) :
    ∃ A : ℝ, 0 < A ∧ ∀ {s : ℝ}, 1 ≤ s → ∀ n : ℕ, (n:ℝ)*Real.log 2 ≤ wideGap d s →
      1+72*(Real.pi*s)*(4+2*(C*n)) ≤ A*s^3 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let K := (1+Real.log 2) / Real.log 2
  have hk : 0 < K := by unfold K; positivity
  refine ⟨1+72*Real.pi*(4+2*C*K),by positivity,?_⟩
  intro s hs n hn
  have hs₂ := one_le_pow₀ hs (n:=2)
  have hn' : (n:ℝ) ≤ K*s^2 := by
    unfold K
    rw [div_mul_eq_mul_div,le_div_iff₀ hl]
    refine hn.trans ?_
    have hh : (if d = 2 then s^(11/8:ℝ) else s^(7/4:ℝ)) ≤ s^2 := by
      rw [← Real.rpow_natCast s 2]
      split <;> apply Real.rpow_le_rpow_of_exponent_le hs <;> norm_num
    unfold wideGap
    linarith only [hh,le_mul_of_one_le_right hl.le hs₂]
  have h₁ : 4+2*(C*n) ≤ (4+2*C*K)*s^2 := by
    linarith only [mul_le_mul_of_nonneg_left hn' hC,hs₂]
  linarith only [one_le_pow₀ hs (n:=3),mul_le_mul_of_nonneg_left h₁
    (by have : 0 < s := zero_lt_one.trans_le hs; positivity : 0 ≤ 72*(Real.pi*s))]

end LocalQuadratic
end OrientedLines
