module
public import OrientedLines.Model.MixedLogScale
public import OrientedLines.Model.ShiftedLowFrequencyTail

/-! # The normalized low-frequency drift at physical time -/
@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
namespace OrientedLines
open Analysis
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem exists_mixed_lowFrequency_tail {dfix : ℕ} (hd : dfix=2∨dfix=3)
    (A : ℕ) (m : ℝ≥0) (hm : 1≤m) {ε : ℝ} (he : 0<ε) :
    ∃ C>0, ∀ᶠ T : ℝ in atTop,
      let l := mixedCutoffIndex A T
      let R := 2^l
      let : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let σ := lineStreamDiagonal dfix s 1
      let K := fun i : OrientedAxis dfix=>ballComplCutoff (T:=2*Real.pi)
        (lineStreamDiagonal_pos (dfix:=dfix) (dyadicDiffusivity_pos (show 0<dfix by omega) zero_lt_one l) zero_lt_one i)
        (inv_pos.mpr (show 0<(2:ℝ)^l by positivity))
      let v := cutoffLowDrift σ K
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      ∀ i : Axis,i.val<dfix →
        shiftedAnnealedLaw dfix R {q : ShiftedWalkSpace dfix R | ∃ t≤T.toNNReal*m,
          ε*a< |walkOccupation (fun z=>v (shiftedTranslate z (q.1.1,q.2)).1 i) t q.1.2|}≤
          ENNReal.ofReal (C*(1+Real.log s)^4/s^4) := by
  obtain ⟨D,hD,hlog⟩ := exists_mixed_logRatio_bound hd A (m:ℝ) (by exact_mod_cast hm)
  obtain ⟨F,hF,hnorm⟩ := exists_mixed_normalization_bounds hd A
  -- The constant of the eighth-moment estimate is independent of the cell size.
  obtain ⟨B,hB,hv8⟩ := exists_lowFrequency_drift_v8 (dfix:=dfix)
  have hm₀ : 0<(m:ℝ) := by exact_mod_cast (zero_lt_one.trans_le hm)
  refine ⟨B*(m:ℝ)^4*D^4*F^4/ε^8,by positivity,?_⟩
  filter_upwards [hlog,hnorm,eventually_gt_atTop (1:ℝ)] with T hlog hnorm hT
  dsimp only at hlog hnorm ⊢
  let l := mixedCutoffIndex A T
  let R := 2^l
  let : NeZero R := ⟨by dsimp [R];positivity⟩
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  let σ := lineStreamDiagonal dfix s 1
  let K := fun i : OrientedAxis dfix=>ballComplCutoff (T:=2*Real.pi)
        (lineStreamDiagonal_pos (dfix:=dfix) (dyadicDiffusivity_pos (show 0<dfix by omega) zero_lt_one l) zero_lt_one i)
        (inv_pos.mpr (show 0<(2:ℝ)^l by positivity))
  let v := cutoffLowDrift σ K
  let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
  let S := T.toNNReal*m
  have hT₀ : 0<T := by linarith
  have hs : 1≤s := dyadicDiffusivity_ge _ _ _
  have hs₀ : 0<s := by linarith
  have ha : 0<a := Real.sqrt_pos.2 (mul_pos hT₀ (Real.rpow_pos_of_pos (Real.log_pos hT) _))
  have hS : (S:ℝ)=T*(m:ℝ) := by rw [show S=T.toNNReal*m by rfl,NNReal.coe_mul,Real.coe_toNNReal T hT₀.le]
  have hS₁ : 1≤(S:ℝ) := by
    rw [hS]
    exact one_le_mul_of_one_le_of_one_le hT.le (by exact_mod_cast hm)
  intro i hi
  -- Reuse the shift-independent constant B directly.
  have ht := shifted_lowFrequency_drift_tail_of_v8 (R:=R) hB hv8 ⟨i,hi⟩
    (show 0<(2:ℝ)^l by positivity) σ
    (fun j k=>lineStreamDiagonal_pos (dfix:=dfix) (dyadicDiffusivity_pos (show 0<dfix by omega) zero_lt_one l) zero_lt_one j k)
    S hS₁ (show 0<ε*a by positivity)
  refine ht.trans ?_
  rw [←ENNReal.ofReal_div_of_pos (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [hS]
  have hl₀ : 0≤1+Real.log (1+T*(m:ℝ)/((2:ℝ)^l)^2) := by
    have hh : 0≤T*(m:ℝ)/((2:ℝ)^l)^2 := by positivity
    linarith only [Real.log_nonneg (by linarith : 1≤1+T*(m:ℝ)/((2:ℝ)^l)^2)]
  have hl : (1+Real.log (1+T*(m:ℝ)/((2:ℝ)^l)^2))^4≤(D*(1+Real.log s))^4 :=
    pow_le_pow_left₀ hl₀ hlog _
  have hns : (T*s)^4≤(F*a^2)^4 := pow_le_pow_left₀ (by positivity) hnorm.1 _
  have hp : T^4*s^4≤F^4*a^8 := by nlinarith only [hns]
  have hprod := mul_le_mul_of_nonneg_left hl (show 0≤B*(T*(m:ℝ))^4*s^4 by positivity)
  have hp' := mul_le_mul_of_nonneg_left hp (show 0≤B*(m:ℝ)^4*D^4*(1+Real.log s)^4 by positivity)
  change B*(T*(m:ℝ))^4*(1+Real.log (1+T*(m:ℝ)/((2:ℝ)^l)^2))^4/(ε*a)^8≤
    (B*(m:ℝ)^4*D^4*F^4/ε^8)*(1+Real.log s)^4/s^4
  have hP : B*(T*(m:ℝ))^4*(1+Real.log (1+T*(m:ℝ)/((2:ℝ)^l)^2))^4*s^4≤
      B*(m:ℝ)^4*D^4*F^4*(1+Real.log s)^4*a^8 := by nlinarith only [hprod,hp']
  calc
    _ = (B*(T*(m:ℝ))^4*(1+Real.log (1+T*(m:ℝ)/((2:ℝ)^l)^2))^4*s^4)/(ε^8*a^8*s^4) := by
      rw [mul_pow]; field_simp
    _ ≤ _ := div_le_div_of_nonneg_right hP (by positivity)
    _ = _ := by field_simp
end OrientedLines
