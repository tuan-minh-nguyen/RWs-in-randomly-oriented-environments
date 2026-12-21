module
public import OrientedLines.Model.MixedTimeScales

/-! # Power decay of the defect at the physical cutoff -/
@[expose] public section
open Filter
open scoped Topology
namespace OrientedLines

theorem exists_dyadic_defect_power_decay {dfix : ℕ} (hd : dfix=2∨dfix=3) :
    ∃ β C : ℝ,0<β ∧ β<1/4 ∧ 0<C ∧
      ∀ᶠ l : ℕ in atTop,dyadicDefect (show 0<dfix by omega) zero_lt_one l≤
        C*(dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l)^(-β) := by
  obtain ⟨a,C,ha,hC,h⟩ := proposition_4_7 hd
  let β := min (a/2) (1/8:ℝ)
  have hβ : 0<β := lt_min (by positivity) (by norm_num)
  have hβa : β≤a := (min_le_left _ _).trans (by linarith)
  let B := 1+12288*Real.pi
  have hB : 0<B := by dsimp [B];positivity
  refine ⟨β,C*B^β,hβ,(min_le_right _ _).trans_lt (by norm_num),by positivity,?_⟩
  have hL := Real.tendsto_log_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2))
  filter_upwards [h.1,hL.eventually_ge_atTop 1] with l hl hLl
  let L := Real.log ((2:ℝ)^l)
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  change 1≤L at hLl
  have hL₀ : 0<L := by linarith
  have hs : 0<s := dyadicDiffusivity_pos _ _ _
  have hsB : s≤B*L := by
    have hh := dyadicDiffusivity_initial_bound (show 0<dfix by omega) zero_lt_one l
    change s≤1+6144*Real.pi*(1+L)/1 at hh
    dsimp [B]
    nlinarith only [hh,hLl,mul_le_mul_of_nonneg_left hLl (show 0≤6144*Real.pi by positivity)]
  have hp : s^β≤B^β*L^a := by
    calc
      _ ≤ (B*L)^β := Real.rpow_le_rpow hs.le hsB hβ.le
      _ = B^β*L^β := Real.mul_rpow hB.le hL₀.le
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hLl hβa) (by positivity)
  refine hl.trans ?_
  change C*L^(-a)≤C*B^β*s^(-β)
  rw [Real.rpow_neg hL₀.le,Real.rpow_neg hs.le,←div_eq_mul_inv,←div_eq_mul_inv]
  rw [div_le_div_iff₀ (Real.rpow_pos_of_pos hL₀ _) (Real.rpow_pos_of_pos hs _)]
  nlinarith only [mul_le_mul_of_nonneg_left hp hC.le]

theorem exists_mixed_defect_power_decay {dfix : ℕ} (hd : dfix=2∨dfix=3) (A : ℕ) :
    ∃ β C : ℝ,0<β ∧ β<1/4 ∧ 0<C ∧
      ∀ᶠ T : ℝ in atTop,dyadicDefect (show 0<dfix by omega) zero_lt_one (mixedCutoffIndex A T)≤
        C*(dyadicDiffusivity (show 0<dfix by omega) zero_lt_one (mixedCutoffIndex A T))^(-β) := by
  obtain ⟨β,C,hβ,hβ',hC,h⟩ := exists_dyadic_defect_power_decay hd
  exact ⟨β,C,hβ,hβ',hC,(tendsto_mixedCutoffIndex A).eventually h⟩

end OrientedLines
