module
public import OrientedLines.Model.ShiftFamily

/-! # Quenched convergence of the corrected brackets on compact intervals -/
@[expose] public section
open MeasureTheory Filter Set Finset
open scoped ENNReal NNReal Topology
namespace OrientedLines
open Discrete Analysis ProbabilityTheory
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

variable {dfix R : ℕ} [NeZero R]

theorem measurableSet_shifted_normalizedOccupation_tail
    (f : ShiftedEnvironment dfix R→ℝ) (hf : Measurable f)
    (S : ℝ≥0) (a b : ℝ) {ε : ℝ} (he : 0≤ε) :
    MeasurableSet {q : ShiftedWalkSpace dfix R | ∃ t≤S,
      ε< |walkOccupation (fun x=>f (shiftedTranslate x (q.1.1,q.2))) t q.1.2/a-(t:ℝ)*b|} := by
  have h := measurableSet_shifted_occupation_tail (fun w=>a⁻¹*f w+(-b))
    ((measurable_const.mul hf).add measurable_const) S he
  convert h using 1
  ext q
  simp only [Set.mem_setOf_eq]
  have heq (t : ℝ≥0) :
      walkOccupation (fun x=>f (shiftedTranslate x (q.1.1,q.2))) t q.1.2/a-(t:ℝ)*b =
      walkOccupation (fun z=>a⁻¹*f (shiftedTranslate z (q.1.1,q.2))+(-b)) t q.1.2 := by
    rw [walkOccupation_add_fun,walkOccupation_const_mul_fun]
    have hc : walkOccupation (fun _=> -b) t q.1.2= -(t:ℝ)*b := by
      simp [walkOccupation,intervalIntegral.integral_const]
      <;> ring
    rw [hc]
    ring
  simp_rw [heq]

omit [NeZero R] in
theorem ae_shiftFamily_mixed_projected_bracket_tail_zero  (hd : dfix=2∨dfix=3)
    (A : ℕ) (hA : 107≤A) (m : ℝ≥0) (hm : 1≤m) {ε : ℝ} (he : 0<ε)
    (p : Axis→ℝ) (hp : (∑ j,p j^2)≤4) (hp₀ : ∀ j : Axis,dfix≤j.val→p j=0) :
    ∀ᵐ ω ∂environmentLaw dfix,∀ᵐ θ ∂dyadicShiftLaw,Tendsto (fun n : ℕ=>
      let T := (2:ℝ)^n
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      let b := if dfix=2 then (3/(2*Real.pi))^(2/3:ℝ) else Real.sqrt (2/Real.pi)
      let P : Datum 3 := (p,s • p)
      (quenchedLaw ω 0) {q : WalkSpace | ∃ t≤T.toNNReal*m,
        ε< |walkOccupation (fun z=>shiftedBracketDensity κ P (shiftedTranslate z (ω,θ l))) t q/a^2-
          (t:ℝ)/T*b*(∑ j,p j^2)|}) atTop (𝓝 0) := by
  let l (n : ℕ) := mixedCutoffIndex A ((2:ℝ)^n)
  let E (n : ℕ) : Set (ShiftedWalkSpace dfix (2^l n)) :=
      let T := (2:ℝ)^n
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      let b := if dfix=2 then (3/(2*Real.pi))^(2/3:ℝ) else Real.sqrt (2/Real.pi)
      let P : Datum 3 := (p,s • p)
      {q : ShiftedWalkSpace dfix R | ∃ t≤T.toNNReal*m,
        ε< |walkOccupation (fun z=>shiftedBracketDensity κ P (shiftedTranslate z (q.1.1,q.2))) t q.1.2/a^2-
          (t:ℝ)/T*b*(∑ j,p j^2)|}
  have hE (n : ℕ) : MeasurableSet (E n) := by
    let T := (2:ℝ)^n
    let l := mixedCutoffIndex A T
    let R := 2^l
    letI : NeZero R := ⟨by dsimp [R];positivity⟩
    let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
    let κ := multiplierPlaquette (dyadicMultipliers dfix
      (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
    let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
    let b := if dfix=2 then (3/(2*Real.pi))^(2/3:ℝ) else Real.sqrt (2/Real.pi)
    let P : Datum 3 := (p,s • p)

    have hf : Measurable (shiftedBracketDensity (R:=R) κ P) := by
      have heq : shiftedBracketDensity (R:=R) κ P = shiftedRewardRate (fun η c => (shiftedProjectedCorrectedReward P.1 (shiftedCorrector κ P) η c)^2) :=
        funext fun w=>(shiftedRewardRate_corrector_bracket κ P w).symm
      rw [heq]
      exact measurable_shiftedRewardRate _ (fun c=>(measurable_shiftedProjectedCorrectedReward _ _
        (measurable_shiftedCorrector (R:=R) κ (measurable_multiplierPlaquette _) _) c).pow_const 2)
    change MeasurableSet {z : ShiftedWalkSpace dfix R | ∃ t≤T.toNNReal*m, ε< |walkOccupation (fun x=>shiftedBracketDensity κ P (shiftedTranslate x (z.1.1,z.2))) t z.1.2/a^2-(t:ℝ)/T*b*(∑ j,p j^2)|}
    convert measurableSet_shifted_normalizedOccupation_tail _ hf (T.toNNReal*m) (a^2) (b*(∑ j,p j^2)/T) he.le using 1
    ext z; simp only [Set.mem_setOf_eq];
    have heq (t : ℝ≥0) : (t:ℝ)/T*b*(∑ j,p j^2) = (t:ℝ)*(b*(∑ j,p j^2)/T) := by ring
    simp_rw [heq]
  exact ae_shiftFamily_quenchedEvent_zero l E hE (tsum_mixed_projected_bracket_tail_lt_top hd A hA m hm he p hp hp₀)

omit [NeZero R] in
theorem ae_shiftFamily_mixed_oriented_cross_tail_zero  (hd : dfix=2∨dfix=3)
    (A : ℕ) (hA : 107≤A) (m : ℝ≥0) (hm : 1≤m) {ε : ℝ} (he : 0<ε)
    (p q : Axis→ℝ) (hp : (∑ j,p j^2)≤1) (hq : (∑ j,q j^2)≤1)
    (hp₀ : ∀ j : Axis,dfix ≤ j.val→p j=0) (hq₀ : ∀ j : Axis,dfix ≤ j.val→q j=0) :
    ∀ᵐ ω ∂environmentLaw dfix,∀ᵐ θ ∂dyadicShiftLaw,Tendsto (fun n : ℕ=>
      let T := (2:ℝ)^n
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      let b := if dfix=2 then (3/(2*Real.pi))^(2/3:ℝ) else Real.sqrt (2/Real.pi)
      let P : Datum 3 := (p,s • p)
      let Q : Datum 3 := (q,s • q)
      let f : ShiftedEnvironment dfix R→ℝ := shiftedRewardRate (fun w c=>shiftedProjectedCorrectedReward p (shiftedCorrector κ P) w c*
        shiftedProjectedCorrectedReward q (shiftedCorrector κ Q) w c)
      (quenchedLaw ω 0) {z : WalkSpace | ∃ t≤T.toNNReal*m,
        ε< |walkOccupation (fun x=>f (shiftedTranslate x (ω,θ l))) t z/a^2-
          (t:ℝ)/T*b*(∑ j,p j*q j)|}) atTop (𝓝 0) := by
  let l (n : ℕ) := mixedCutoffIndex A ((2:ℝ)^n)
  let E (n : ℕ) : Set (ShiftedWalkSpace dfix (2^l n)) :=
      let T := (2:ℝ)^n
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      let b := if dfix=2 then (3/(2*Real.pi))^(2/3:ℝ) else Real.sqrt (2/Real.pi)
      let P : Datum 3 := (p,s • p)
      let Q : Datum 3 := (q,s • q)
      let f : ShiftedEnvironment dfix R→ℝ := shiftedRewardRate (fun w c=>shiftedProjectedCorrectedReward p (shiftedCorrector κ P) w c*
        shiftedProjectedCorrectedReward q (shiftedCorrector κ Q) w c)
      {z : ShiftedWalkSpace dfix R | ∃ t≤T.toNNReal*m,
        ε< |walkOccupation (fun x=>f (shiftedTranslate x (z.1.1,z.2))) t z.1.2/a^2-
          (t:ℝ)/T*b*(∑ j,p j*q j)|}
  have hE (n : ℕ) : MeasurableSet (E n) := by
    let T := (2:ℝ)^n
    let l := mixedCutoffIndex A T
    let R := 2^l
    letI : NeZero R := ⟨by dsimp [R];positivity⟩
    let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
    let κ := multiplierPlaquette (dyadicMultipliers dfix
      (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
    let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
    let b := if dfix=2 then (3/(2*Real.pi))^(2/3:ℝ) else Real.sqrt (2/Real.pi)
    let P : Datum 3 := (p,s • p)
    let Q : Datum 3 := (q,s • q)
    let f : ShiftedEnvironment dfix R→ℝ := shiftedRewardRate (fun w c=>shiftedProjectedCorrectedReward p (shiftedCorrector κ P) w c*
      shiftedProjectedCorrectedReward q (shiftedCorrector κ Q) w c)

    have hf : Measurable f := measurable_shiftedRewardRate _ fun c=>
      (measurable_shiftedProjectedCorrectedReward _ _ (measurable_shiftedCorrector (R:=R) κ (measurable_multiplierPlaquette _) _) c).mul
        (measurable_shiftedProjectedCorrectedReward _ _ (measurable_shiftedCorrector (R:=R) κ (measurable_multiplierPlaquette _) _) c)
    change MeasurableSet {z : ShiftedWalkSpace dfix R | ∃ t≤T.toNNReal*m, ε< |walkOccupation (fun x=>f (shiftedTranslate x (z.1.1,z.2))) t z.1.2/a^2-(t:ℝ)/T*b*(∑ j,p j*q j)|}
    convert measurableSet_shifted_normalizedOccupation_tail _ hf (T.toNNReal*m) (a^2) (b*(∑ j,p j*q j)/T) he.le using 1
    ext z; simp only [Set.mem_setOf_eq];
    have heq (t : ℝ≥0) : (t:ℝ)/T*b*(∑ j,p j*q j) = (t:ℝ)*(b*(∑ j,p j*q j)/T) := by ring
    simp_rw [heq]
  exact ae_shiftFamily_quenchedEvent_zero l E hE (tsum_mixed_oriented_cross_tail_lt_top hd A hA m hm he p q hp hq hp₀ hq₀)

omit [NeZero R] in
theorem ae_shiftFamily_mixed_free_bracket_tail_zero  (hd : dfix=2∨dfix=3)
    (A : ℕ) (hA : 107≤A) (m : ℝ≥0) (hm : 1≤m) {ε : ℝ} (he : 0<ε)
    (i j : Axis) (hi : i.val<dfix) (hj : dfix ≤ j.val) :
    ∀ᵐ ω ∂environmentLaw dfix,∀ᵐ θ ∂dyadicShiftLaw,Tendsto (fun n : ℕ=>
      let T := (2:ℝ)^n
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      let p : Axis→ℝ := Pi.single i 1
      let u := shiftedCorrector (R:=R) κ (p,s • p)
      let f : ShiftedEnvironment dfix R→ℝ := shiftedRewardRate (fun w c=>shiftedProjectedCorrectedReward p u w c*
        shiftedProjectedCorrectedReward (Pi.single j 1) (fun _=>0) w c)
      (quenchedLaw ω 0) {q : WalkSpace | ∃ t≤T.toNNReal*m,
        ε*a*Real.sqrt T< |walkOccupation (fun z=>f (shiftedTranslate z (ω,θ l))) t q|}) atTop (𝓝 0) := by
  let l (n : ℕ) := mixedCutoffIndex A ((2:ℝ)^n)
  let E (n : ℕ) : Set (ShiftedWalkSpace dfix (2^l n)) :=
      let T := (2:ℝ)^n
      let l := mixedCutoffIndex A T
      let R := 2^l
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      let p : Axis→ℝ := Pi.single i 1
      let u := shiftedCorrector (R:=R) κ (p,s • p)
      let f : ShiftedEnvironment dfix R→ℝ := shiftedRewardRate (fun w c=>shiftedProjectedCorrectedReward p u w c*
        shiftedProjectedCorrectedReward (Pi.single j 1) (fun _=>0) w c)
      {q : ShiftedWalkSpace dfix R | ∃ t≤T.toNNReal*m,
        ε*a*Real.sqrt T< |walkOccupation (fun z=>f (shiftedTranslate z (q.1.1,q.2))) t q.1.2|}
  have hE (n : ℕ) : MeasurableSet (E n) := by
    let T := (2:ℝ)^n
    let l := mixedCutoffIndex A T
    let R := 2^l
    letI : NeZero R := ⟨by dsimp [R];positivity⟩
    let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
    let κ := multiplierPlaquette (dyadicMultipliers dfix
      (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
    let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
    let p : Axis→ℝ := Pi.single i 1
    let u := shiftedCorrector (R:=R) κ (p,s • p)
    let f : ShiftedEnvironment dfix R→ℝ := shiftedRewardRate (fun w c=>shiftedProjectedCorrectedReward p u w c*
      shiftedProjectedCorrectedReward (Pi.single j 1) (fun _=>0) w c)

    exact measurableSet_shifted_occupation_tail f (measurable_shiftedRewardRate _ fun c=>
      (measurable_shiftedProjectedCorrectedReward _ _ (measurable_shiftedCorrector (R:=R) κ (measurable_multiplierPlaquette _) _) c).mul
        (measurable_shiftedProjectedCorrectedReward _ _ measurable_const c)) _ (by positivity)
  exact ae_shiftFamily_quenchedEvent_zero l E hE (tsum_mixed_free_bracket_tail_lt_top hd A hA m hm he i j hi hj)

end OrientedLines
