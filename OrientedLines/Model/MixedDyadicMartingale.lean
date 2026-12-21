module
public import OrientedLines.Model.MixedMartingale

/-! # Martingale arrays at the dyadic physical times -/
@[expose] public section
open MeasureTheory Filter Set Finset ProbabilityTheory
open scoped ENNReal NNReal Topology
namespace OrientedLines
open Discrete Analysis
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}

noncomputable def mixedLimitCovariance (dfix : ℕ) (i j : Axis) : ℝ :=
  if i=j then if i.val<dfix then
    (if dfix=2 then (3/(2*Real.pi))^(2/3:ℝ) else Real.sqrt (2/Real.pi)) else 1 else 0

noncomputable def dyadicMixedMartingale (hd : dfix=2∨dfix=3) (A n : ℕ)
    (ω : Environment dfix) (θ : DyadicShiftFamily) (i : Axis) (t : ℝ≥0) (z : WalkSpace) : ℝ :=
  let T := (2:ℝ)^n
  let l := mixedCutoffIndex A T
  let R := 2^l
  letI : NeZero R := ⟨by dsimp [R];positivity⟩
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  let κ := multiplierPlaquette (dyadicMultipliers dfix
    (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
  let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
  mixedMartingale κ s a T (ω,θ l) i t z

noncomputable def dyadicMixedCovariation (hd : dfix=2∨dfix=3) (A n : ℕ)
    (ω : Environment dfix) (θ : DyadicShiftFamily) (i j : Axis) (t : ℝ≥0) (z : WalkSpace) : ℝ :=
  let T := (2:ℝ)^n
  let l := mixedCutoffIndex A T
  let R := 2^l
  letI : NeZero R := ⟨by dsimp [R];positivity⟩
  let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  let κ := multiplierPlaquette (dyadicMultipliers dfix
    (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one l)
  let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
  mixedCovariation κ s a T (ω,θ l) i j t z

theorem sum_single_axis_sq (i : Axis) : ∑ j : Axis, (Pi.single i 1 : Axis→ℝ) j^2=1 := by
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj; simp [Pi.single_eq_of_ne hj]
  · simp

theorem sum_single_axis_mul (i j : Axis) :
    ∑ k : Axis,(Pi.single i 1 : Axis→ℝ) k*(Pi.single j 1 : Axis→ℝ) k = if i=j then 1 else 0 := by
  rw [Finset.sum_eq_single i]
  · by_cases hij : i=j
    · subst j; simp
    · simp [hij,Pi.single_eq_of_ne hij]
  · intro k _ hk; simp [Pi.single_eq_of_ne hk]
  · simp

theorem ae_dyadicMixedMartingale_covariations (hd : dfix=2∨dfix=3) (A : ℕ) :
    ∃ N : ℕ,∀ᵐ ω ∂environmentLaw dfix,∀ θ : DyadicShiftFamily,∀ n≥N,
      (∀ i,Martingale (dyadicMixedMartingale hd A n ω θ i) walkHistoryFiltration (quenchedLaw ω 0) ∧
        (∀ t,MemLp (dyadicMixedMartingale hd A n ω θ i t) 2 (quenchedLaw ω 0)) ∧
        (∀ z,dyadicMixedMartingale hd A n ω θ i 0 z=0)) ∧
      (∀ i j,IsStronglyPredictable walkHistoryFiltration (dyadicMixedCovariation hd A n ω θ i j) ∧
        (∀ z,Continuous (fun t=>dyadicMixedCovariation hd A n ω θ i j t z)) ∧
        Martingale (fun t z=>dyadicMixedMartingale hd A n ω θ i t z*dyadicMixedMartingale hd A n ω θ j t z-
          dyadicMixedCovariation hd A n ω θ i j t z) walkHistoryFiltration (quenchedLaw ω 0)) := by
  have hdy := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)
  obtain ⟨N,hN⟩ := eventually_atTop.1 ((tendsto_mixedCutoffIndex A).comp hdy |>.eventually
    (eventually_mixedCoordinatePotential_memLp hd))
  refine ⟨N,?_⟩
  let l (n : ℕ) := mixedCutoffIndex A ((2:ℝ)^n)
  have h (n : ℕ) (hn : N≤n) :
      let T := (2:ℝ)^n
      let R := 2^l n
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one (l n)
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one (l n))
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      ∀ᵐ ω ∂environmentLaw dfix,∀ θ : CellShift R,
      (∀ i,Martingale (mixedMartingale κ s a T (ω,θ) i) walkHistoryFiltration (quenchedLaw ω 0) ∧
        (∀ t,MemLp (mixedMartingale κ s a T (ω,θ) i t) 2 (quenchedLaw ω 0)) ∧
        (∀ z,mixedMartingale κ s a T (ω,θ) i 0 z=0)) ∧
      (∀ i j,IsStronglyPredictable walkHistoryFiltration (mixedCovariation κ s a T (ω,θ) i j) ∧
        (∀ z,Continuous (fun t=>mixedCovariation κ s a T (ω,θ) i j t z)) ∧
        Martingale (fun t z=>mixedMartingale κ s a T (ω,θ) i t z*mixedMartingale κ s a T (ω,θ) j t z-
          mixedCovariation κ s a T (ω,θ) i j t z) walkHistoryFiltration (quenchedLaw ω 0)) := by
    dsimp only
    exact ae_mixedMartingale_covariations _ (measurable_multiplierPlaquette _) _ _ _ (hN n hn)
  have h' : ∀ᵐ ω ∂environmentLaw dfix,∀ n : {n : ℕ // N≤n},
      let T := (2:ℝ)^n.val
      let R := 2^l n.val
      letI : NeZero R := ⟨by dsimp [R];positivity⟩
      let s := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one (l n.val)
      let κ := multiplierPlaquette (dyadicMultipliers dfix
        (dyadicDiffusivity_pos _ _ _ : 0<s) zero_lt_one (l n.val))
      let a := Real.sqrt (T*(Real.log T)^(1/iterationPower dfix))
      ∀ θ : CellShift R,
      (∀ i,Martingale (mixedMartingale κ s a T (ω,θ) i) walkHistoryFiltration (quenchedLaw ω 0) ∧
        (∀ t,MemLp (mixedMartingale κ s a T (ω,θ) i t) 2 (quenchedLaw ω 0)) ∧
        (∀ z,mixedMartingale κ s a T (ω,θ) i 0 z=0)) ∧
      (∀ i j,IsStronglyPredictable walkHistoryFiltration (mixedCovariation κ s a T (ω,θ) i j) ∧
        (∀ z,Continuous (fun t=>mixedCovariation κ s a T (ω,θ) i j t z)) ∧
        Martingale (fun t z=>mixedMartingale κ s a T (ω,θ) i t z*mixedMartingale κ s a T (ω,θ) j t z-
          mixedCovariation κ s a T (ω,θ) i j t z) walkHistoryFiltration (quenchedLaw ω 0)) :=
    ae_all_iff.2 fun n=>h n.val n.property
  filter_upwards [h'] with ω hω
  intro θ n hn
  exact hω ⟨n,hn⟩ (θ (l n))

theorem ae_dyadicMixedCovariation_tail_zero (hd : dfix=2∨dfix=3) (A : ℕ) (hA : 107≤A)
    (m : ℝ≥0) (hm : 1≤m) {ε : ℝ} (he : 0<ε) (i j : Axis) :
    ∀ᵐ ω ∂environmentLaw dfix,∀ᵐ θ ∂dyadicShiftLaw,Tendsto (fun n : ℕ=>
      (quenchedLaw ω 0) {z | ∃ t≤((2:ℝ)^n).toNNReal*m,
       ε< |dyadicMixedCovariation hd A n ω θ i j t z-(t:ℝ)/(2:ℝ)^n*mixedLimitCovariance dfix i j|})
        atTop (𝓝 0) := by
  by_cases hi : i.val<dfix
  · by_cases hj : j.val<dfix
    · let p : Axis→ℝ := Pi.single i 1
      let q : Axis→ℝ := Pi.single j 1
      have hp : (∑ k,p k^2)≤1 := (sum_single_axis_sq i).le
      have hq : (∑ k,q k^2)≤1 := (sum_single_axis_sq j).le
      have hp₀ : ∀ k : Axis,dfix ≤ k.val→p k=0 := fun k hk=>Pi.single_eq_of_ne (by intro h;subst k;omega) _
      have hq₀ : ∀ k : Axis,dfix ≤ k.val→q k=0 := fun k hk=>Pi.single_eq_of_ne (by intro h;subst k;omega) _
      filter_upwards [ae_shiftFamily_mixed_oriented_cross_tail_zero hd A hA m hm he p q hp hq hp₀ hq₀] with ω hω
      filter_upwards [hω] with θ hθ
      refine hθ.congr fun n=>?_
      apply congrArg (quenchedLaw ω 0)
      ext z
      simp only [Set.mem_setOf_eq,dyadicMixedCovariation,mixedCovariation_eq,mixedCoordinatePotential,if_pos hi,if_pos hj,
        pow_two,mixedLimitCovariance,p,q,sum_single_axis_mul]
      by_cases hij : i=j <;> simp [hij]
    · filter_upwards [ae_shiftFamily_mixed_free_bracket_tail_zero hd A hA m hm he i j hi (not_lt.mp hj)] with ω hω
      filter_upwards [hω] with θ hθ
      refine hθ.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with n hn
      apply congrArg (quenchedLaw ω 0)
      ext z
      have hij : i≠j := by intro h; subst j; exact hj hi
      have hT : 1<(2:ℝ)^n := one_lt_pow₀ (by norm_num) (by omega)
      have ha : 0<Real.sqrt ((2:ℝ)^n*(Real.log ((2:ℝ)^n))^(1/iterationPower dfix)) :=
        Real.sqrt_pos.2 (mul_pos (by positivity) (Real.rpow_pos_of_pos (Real.log_pos hT) _))
      simp only [Set.mem_setOf_eq,dyadicMixedCovariation,mixedCovariation_eq,mixedCoordinatePotential,
        if_pos hi,if_neg hj,mixedLimitCovariance,if_neg hij,mul_zero,sub_zero]
      have hb : 0<Real.sqrt ((2:ℝ)^n*(Real.log ((2:ℝ)^n))^(1/iterationPower dfix))*Real.sqrt ((2:ℝ)^n) := mul_pos ha (by positivity)
      simp only [abs_div,abs_of_pos hb,lt_div_iff₀ hb,mul_assoc]
  · by_cases hj : j.val<dfix
    · have h := ae_dyadicMixedCovariation_tail_zero hd A hA m hm he j i
      filter_upwards [h] with ω hω
      filter_upwards [hω] with θ hθ
      refine hθ.congr fun n=>?_
      apply congrArg (quenchedLaw ω 0)
      ext z
      simp only [Set.mem_setOf_eq,dyadicMixedCovariation,mixedCovariation_comm _ _ _ _ _ j i,
        mixedLimitCovariance,show j≠i from by intro h;subst j;exact hi hj,show i≠j from by intro h;subst j;exact hi hj,if_false]
    · filter_upwards with ω
      filter_upwards with θ
      apply tendsto_const_nhds.congr
      intro n
      have hf (t : ℝ≥0) (z : WalkSpace) : dyadicMixedCovariation hd A n ω θ i j t z=if i=j then (t:ℝ)/(2:ℝ)^n else 0 := by
        unfold dyadicMixedCovariation
        exact mixedCovariation_free _ _ _ _ _ i j (not_lt.mp hi) (not_lt.mp hj) (by positivity) t z
      simp only [hf,mixedLimitCovariance,if_neg hi]
      have hz : {z : WalkSpace | ∃ t≤((2:ℝ)^n).toNNReal*m,
        ε< |(if i=j then (t:ℝ)/(2:ℝ)^n else 0)-(t:ℝ)/(2:ℝ)^n*(if i=j then 1 else 0)|}=∅ := by
        ext z; by_cases hij : i=j <;> simp [hij,he.not_gt]
      rw [hz,measure_empty]
termination_by if i.val<dfix then 0 else 1
decreasing_by simp [hi,hj]

end OrientedLines
