module
public import OrientedLines.Model.MixedDriftTail
public import OrientedLines.Model.MixedSummability

/-! # Summability of the drift probabilities along the prescribed times -/
@[expose] public section
open MeasureTheory Filter Set
open scoped ENNReal NNReal
namespace OrientedLines
open Discrete Analysis
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

/-- The drift part of (errsum), for each oriented direction and every compact horizon. -/
theorem tsum_mixed_corrected_drift_tail_lt_top {dfix : ℕ} (hd : dfix=2∨dfix=3)
    (A : ℕ) (hA : 107≤A) (m : ℝ≥0) (hm : 1≤m) {ε : ℝ} (he : 0<ε)
    (i : Axis) (hi : i.val<dfix) :
    (∑' n : ℕ,
      let T := (2:ℝ)^n
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      let P : Datum 3 := (Pi.single i 1,s • Pi.single i 1)
      let u := shiftedCorrector (R:=R) κ P
      shiftedAnnealedLaw dfix R {q : ShiftedWalkSpace dfix R | ∃ t≤T.toNNReal*m,
        ε*a< |walkOccupation (fun z=>drift (shiftedTranslate z (q.1.1,q.2)).1 0 i+
          shiftedGenerator u (shiftedTranslate z (q.1.1,q.2))) t q.1.2|})<∞ := by
  obtain ⟨β,C,D,k,hβ,hβ',hC,hD,hk,h⟩ := exists_mixed_corrected_drift_tail hd A hA m hm he
  let p := fun n : ℕ=>
      let T := (2:ℝ)^n
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      let P : Datum 3 := (Pi.single i 1,s • Pi.single i 1)
      let u := shiftedCorrector (R:=R) κ P
      shiftedAnnealedLaw dfix R {q : ShiftedWalkSpace dfix R | ∃ t≤T.toNNReal*m,
        ε*a< |walkOccupation (fun z=>drift (shiftedTranslate z (q.1.1,q.2)).1 0 i+
          shiftedGenerator u (shiftedTranslate z (q.1.1,q.2))) t q.1.2|}
  let s (n : ℕ) := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one
    (mixedCutoffIndex A ((2:ℝ)^n))
  have hsum : Summable (fun n : ℕ=>C*(s n^12)⁻¹+4*Real.exp (-(k*s n^β))+D*((1+Real.log (s n))^4/(s n)^4)) :=
    (((summable_mixed_dyadic_inv_pow_twelve hd A).mul_left C).add
      ((summable_mixed_dyadic_exponential hd A hβ hk).mul_left 4)).add
      ((summable_mixed_dyadic_lowFrequency hd A).mul_left D)
  have hp (n : ℕ) : p n≠∞ := measure_ne_top _ _
  have hdy := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  have hreal : Summable (fun n=>(p n).toReal) := by
    apply hsum.of_norm_bounded_eventually_nat
    filter_upwards [hdy.eventually h] with n hn
    have hh := hn i hi
    change p n≤ENNReal.ofReal (C*(s n^12)⁻¹)+4*ENNReal.ofReal (Real.exp (-(k*s n^β)))+
      ENNReal.ofReal (D*(1+Real.log (s n))^4/(s n)^4) at hh
    rw [←ENNReal.ofReal_ofNat 4,←ENNReal.ofReal_mul (by norm_num : (0:ℝ)≤4),
      ←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)] at hh
    rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hh).trans_eq (by rw [ENNReal.toReal_ofReal (by positivity),mul_div_assoc])
  have hh := hreal.tsum_ofReal_lt_top
  simp_rw [ENNReal.ofReal_toReal (hp _)] at hh
  exact hh
end OrientedLines
