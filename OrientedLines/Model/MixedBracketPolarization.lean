module
public import OrientedLines.Model.MixedBracketTail
public import OrientedLines.Model.MixedFreeBracket

/-! # Polarization of the actual finite-cell martingale bracket -/
@[expose] public section
open MeasureTheory Finset Filter Set
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete
variable {dfix R : ℕ} [NeZero R]

theorem shiftedCorrector_add (κ : Environment dfix→Site 3→Axis→Axis→ℝ)
    (P Q : Datum 3) (w : ShiftedEnvironment dfix R) :
    shiftedCorrector κ (P+Q) w=shiftedCorrector κ P w+shiftedCorrector κ Q w := by
  unfold shiftedCorrector shiftedVertexField
  simp only [map_add,Submodule.coe_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]

theorem shiftedBracketDensity_polarization (κ : Environment dfix→Site 3→Axis→Axis→ℝ)
    (P Q : Datum 3) (w : ShiftedEnvironment dfix R) :
    shiftedBracketDensity κ (P+Q) w=
      shiftedBracketDensity κ P w+shiftedBracketDensity κ Q w+
        2*shiftedRewardRate (fun w c=>shiftedProjectedCorrectedReward P.1 (shiftedCorrector κ P) w c*
          shiftedProjectedCorrectedReward Q.1 (shiftedCorrector κ Q) w c) w := by
  rw [←shiftedRewardRate_corrector_bracket,←shiftedRewardRate_corrector_bracket,←shiftedRewardRate_corrector_bracket]
  unfold shiftedRewardRate
  rw [Finset.mul_sum,←Finset.sum_add_distrib,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro c _
  simp only [shiftedProjectedCorrectedReward,projectedDisplacement_jump,Prod.fst_add,Pi.add_apply,shiftedCorrector_add]
  ring

omit [NeZero R] in
theorem exists_mixed_oriented_cross_tail (hd : dfix=2∨dfix=3)
    (A : ℕ) (hA : 107≤A) (m : ℝ≥0) (hm : 1≤m) {ε : ℝ} (he : 0<ε) :
    ∃ C>0, ∀ᶠ T : ℝ in atTop,
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      let b := if dfix=2 then (3/(2*Real.pi))^(2/3:ℝ) else Real.sqrt (2/Real.pi)
      ∀ p q : Axis→ℝ,(∑ j,p j^2)≤1 → (∑ j,q j^2)≤1 →
        (∀ j : Axis,dfix ≤ j.val→p j=0) → (∀ j : Axis,dfix ≤ j.val→q j=0) →
        let P : Datum 3 := (p,s • p)
        let Q : Datum 3 := (q,s • q)
        let f := shiftedRewardRate (fun (w : ShiftedEnvironment dfix R) c=>shiftedProjectedCorrectedReward p (shiftedCorrector κ P) w c*
          shiftedProjectedCorrectedReward q (shiftedCorrector κ Q) w c)
        shiftedAnnealedLaw dfix R {z : ShiftedWalkSpace dfix R | ∃ t≤T.toNNReal*m,
          ε< |walkOccupation (fun x=>f (shiftedTranslate x (z.1.1,z.2))) t z.1.2/a^2-
            (t:ℝ)/T*b*(∑ j,p j*q j)|}≤ENNReal.ofReal (C*(s^12)⁻¹) := by
  obtain ⟨C,hC,h⟩ := exists_mixed_projected_bracket_tail hd A hA m hm (show 0<ε/2 by positivity)
  refine ⟨3*C,by positivity,?_⟩
  filter_upwards [h,eventually_gt_atTop (1:ℝ)] with T h hT
  dsimp only at h ⊢
  let l := mixedCutoffIndex A T
  let R := 2^l
  let : NeZero R := ⟨by dsimp [R];positivity⟩
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  let κ := multiplierPlaquette (dyadicMultipliers dfix
    (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
  let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
  let b := if dfix=2 then (3/(2*Real.pi))^(2/3:ℝ) else Real.sqrt (2/Real.pi)
  let S := T.toNNReal*m
  have ha : 0<a := Real.sqrt_pos.2 (mul_pos (by linarith) (Real.rpow_pos_of_pos (Real.log_pos hT) _))
  intro p q hp hq hp₀ hq₀
  let P : Datum 3 := (p,s • p)
  let Q : Datum 3 := (q,s • q)
  let f := shiftedRewardRate (fun (w : ShiftedEnvironment dfix R) c=>shiftedProjectedCorrectedReward p (shiftedCorrector κ P) w c*
    shiftedProjectedCorrectedReward q (shiftedCorrector κ Q) w c)
  let bad := fun r : Axis→ℝ=>{z : ShiftedWalkSpace dfix R | ∃ t≤S,
    ε/2< |walkOccupation (fun x=>shiftedBracketDensity κ (r,s • r) (shiftedTranslate x (z.1.1,z.2))) t z.1.2/a^2-
      (t:ℝ)/T*b*(∑ j,r j^2)|}
  have hpq : (∑ j,(p+q) j^2)≤4 := by
    calc
      _ ≤ ∑ j : Axis,2*(p j^2+q j^2) := sum_le_sum fun j _=>by simp only [Pi.add_apply];nlinarith only [sq_nonneg (p j-q j)]
      _ = 2*((∑ j,p j^2)+(∑ j,q j^2)) := by rw [←mul_sum,sum_add_distrib]
      _ ≤ _ := by linarith
  have hpq₀ (j : Axis) (hj : dfix ≤ j.val) : (p+q) j=0 := by simp [hp₀ j hj,hq₀ j hj]
  have hpB : shiftedAnnealedLaw dfix R (bad p)≤ENNReal.ofReal (C*(s^12)⁻¹) := h p (hp.trans (by norm_num)) hp₀
  have hqB : shiftedAnnealedLaw dfix R (bad q)≤ENNReal.ofReal (C*(s^12)⁻¹) := h q (hq.trans (by norm_num)) hq₀
  have hpqB : shiftedAnnealedLaw dfix R (bad (p+q))≤ENNReal.ofReal (C*(s^12)⁻¹) := h (p+q) hpq hpq₀
  refine (measure_mono (t:=bad p∪bad q∪bad (p+q)) ?_).trans ?_
  · intro z hz
    by_contra hn
    obtain ⟨⟨hpn,hqn⟩,hpqn⟩ : (z∉bad p ∧ z∉bad q) ∧ z∉bad (p+q) := by simpa only [Set.mem_union,not_or] using hn
    obtain ⟨t,ht,htail⟩ := hz
    let w : ShiftedEnvironment dfix R := (z.1.1,z.2)
    let L := fun r : Axis→ℝ=>walkOccupation (fun x=>shiftedBracketDensity κ (r,s • r) (shiftedTranslate x w)) t z.1.2/a^2-
      (t:ℝ)/T*b*(∑ j,r j^2)
    have hp' : |L p|≤ε/2 := le_of_not_gt (fun hh=>hpn ⟨t,ht,hh⟩)
    have hq' : |L q|≤ε/2 := le_of_not_gt (fun hh=>hqn ⟨t,ht,hh⟩)
    have hpq' : |L (p+q)|≤ε/2 := le_of_not_gt (fun hh=>hpqn ⟨t,ht,hh⟩)
    have heq : L (p+q)-L p-L q=2*(walkOccupation (fun x=>f (shiftedTranslate x w)) t z.1.2/a^2-
        (t:ℝ)/T*b*(∑ j,p j*q j)) := by
      have hPQ : ((p+q,s • (p+q)):Datum 3)=P+Q := by simp [P,Q,smul_add]
      have hpol (x : Lattice) := shiftedBracketDensity_polarization κ P Q (shiftedTranslate x w)
      have hpol' : (fun x=>shiftedBracketDensity κ (p+q,s • (p+q)) (shiftedTranslate x w))=
          fun x=>shiftedBracketDensity κ P (shiftedTranslate x w)+shiftedBracketDensity κ Q (shiftedTranslate x w)+2*f (shiftedTranslate x w) := by
        funext x; rw [hPQ]; exact hpol x
      have hsum : (∑ j,(p+q) j^2)=(∑ j,p j^2)+(∑ j,q j^2)+2*(∑ j,p j*q j) := by
        rw [mul_sum,←sum_add_distrib,←sum_add_distrib]
        apply sum_congr rfl
        intro j _
        simp only [Pi.add_apply];ring
      dsimp only [L]
      rw [hpol',walkOccupation_add_fun,walkOccupation_add_fun,walkOccupation_const_mul_fun,hsum]
      change _=_
      ring
    have hh₁ : |L (p+q)-L p|≤|L (p+q)|+|L p| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (L (p+q)) (-L p)
    have hh₂ : |L (p+q)-L p-L q|≤|L (p+q)-L p|+|L q| := by
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (L (p+q)-L p) (-L q)
    have hh := hh₂.trans (add_le_add hh₁ (le_refl |L q|))
    rw [heq,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at hh
    change ε< |walkOccupation (fun x=>f (shiftedTranslate x w)) t z.1.2/a^2-(t:ℝ)/T*b*(∑ j,p j*q j)| at htail
    linarith only [hh,hp',hq',hpq',htail,he]
  · refine (measure_union_le _ _).trans (add_le_add ((measure_union_le _ _).trans (add_le_add hpB hqB)) hpqB) |>.trans ?_
    rw [←ENNReal.ofReal_add (by positivity) (by positivity),←ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change _≤3*C*(s^12)⁻¹
    apply le_of_eq
    ring
end OrientedLines
