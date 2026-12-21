module
public import OrientedLines.Model.OccupationTail
public import OrientedLines.Model.ShiftedRewardL2

/-! # Truncation of the stationary current -/
@[expose] public section
open MeasureTheory Filter Set Finset
open scoped ENNReal NNReal
namespace OrientedLines
variable {dfix R : ℕ} [NeZero R]

/-- The current restricted to edges where its absolute value is at most b. -/
noncomputable def truncateShiftedCurrent (V : Axis→ShiftedEnvironment dfix R→ℝ) (b : ℝ) :
    Axis→ShiftedEnvironment dfix R→ℝ := fun i w=>if |V i w|≤b then V i w else 0

theorem measurable_truncateShiftedCurrent (V : Axis→ShiftedEnvironment dfix R→ℝ)
    (hV : ∀ i,Measurable (V i)) (b : ℝ) (i : Axis) :
    Measurable (truncateShiftedCurrent V b i) :=
  Measurable.ite (measurableSet_le (hV i).abs measurable_const) (hV i) measurable_const

theorem abs_truncateShiftedCurrent_le (V : Axis→ShiftedEnvironment dfix R→ℝ)
    {b : ℝ} (hb : 0≤b) (i : Axis) (w : ShiftedEnvironment dfix R) :
    |truncateShiftedCurrent V b i w|≤b := by
  unfold truncateShiftedCurrent
  split <;> simp_all

theorem shiftedCurrentDensity_truncate_le (V : Axis→ShiftedEnvironment dfix R→ℝ)
    (b : ℝ) (w : ShiftedEnvironment dfix R) :
    shiftedCurrentDensity (truncateShiftedCurrent V b) w≤shiftedCurrentDensity V w := by
  have h (i : Axis) (v : ShiftedEnvironment dfix R) :
      (truncateShiftedCurrent V b i v)^2≤(V i v)^2 := by
    unfold truncateShiftedCurrent
    split <;> simp [sq_nonneg]
  exact Finset.sum_le_sum fun i _=>add_le_add (h i w) (h i _)

theorem shiftedCurrent_truncation_error_sq_le (V : Axis→ShiftedEnvironment dfix R→ℝ)
    {b : ℝ} (hb : 0<b) (i : Axis) (w : ShiftedEnvironment dfix R) :
    (V i w-truncateShiftedCurrent V b i w)^2≤(V i w)^4/b^2 := by
  unfold truncateShiftedCurrent
  split
  · simp; positivity
  · rename_i h
    simp only [sub_zero]
    rw [le_div_iff₀ (sq_pos_of_pos hb)]
    have h' : b^2≤(V i w)^2 := by
      rw [←sq_abs (V i w)]
      exact pow_le_pow_left₀ hb.le (le_of_not_ge h) 2
    nlinarith only [mul_le_mul_of_nonneg_right h' (sq_nonneg (V i w))]

/-- A current truncation error with integrable fourth powers has the
squared occupation maximum bound required in the drift estimate. -/
theorem lintegral_shifted_truncation_errorRunningSquare_le
    (V : Axis→ShiftedEnvironment dfix R→ℝ) (hV : ∀ i,Measurable (V i))
    (hI : ∀ i,MemLp (V i) 2 (shiftedEnvironmentLaw R dfix))
    {b : ℝ} (hb : 0<b) (S : ℝ≥0) :
    (∫⁻ q : ShiftedWalkSpace dfix R,occupationRunningSquare
      (fun z=>shiftedCurrentDivergence (fun i w=>V i w-truncateShiftedCurrent V b i w)
        (shiftedTranslate z (q.1.1,q.2))) S q.1.2 ∂shiftedAnnealedLaw dfix R)≤
      72*(S:ℝ≥0∞)*ENNReal.ofReal ((b^2)⁻¹)*
        (∑ i : Axis,∫⁻ w,ENNReal.ofReal ((V i w)^4) ∂shiftedEnvironmentLaw R dfix) := by
  let W := fun i w=>V i w-truncateShiftedCurrent V b i w
  have hW i : Measurable (W i) := (hV i).sub (measurable_truncateShiftedCurrent V hV b i)
  have hWI i : MemLp (W i) 2 (shiftedEnvironmentLaw R dfix) := by
    have ht : truncateShiftedCurrent V b i={w | |V i w|≤b}.indicator (V i) := by
      funext w
      simp [truncateShiftedCurrent,Set.indicator]
    change MemLp (fun w=>V i w-truncateShiftedCurrent V b i w) 2 _
    exact (hI i).sub (by
      rw [ht]
      exact (hI i).indicator (measurableSet_le (hV i).abs measurable_const))
  have hsum : (∑ i : Axis,∫⁻ w,ENNReal.ofReal ((W i w)^2) ∂shiftedEnvironmentLaw R dfix)≤
      ENNReal.ofReal ((b^2)⁻¹)*(∑ i : Axis,∫⁻ w,ENNReal.ofReal ((V i w)^4) ∂shiftedEnvironmentLaw R dfix) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [←lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    apply lintegral_mono
    intro w
    change ENNReal.ofReal (W i w^2)≤ENNReal.ofReal ((b^2)⁻¹)*ENNReal.ofReal (V i w^4)
    rw [←ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (by
      change (V i w-truncateShiftedCurrent V b i w)^2≤(b^2)⁻¹*(V i w)^4
      rw [mul_comm,←div_eq_mul_inv]
      exact shiftedCurrent_truncation_error_sq_le V hb i w)
  refine (lintegral_shifted_currentDivergenceRunningSquare_le W hW hWI S).trans ?_
  rw [mul_assoc (72*(S:ℝ≥0∞))]
  exact mul_le_mul_right hsum _

/-- The drift-current maximum on the event controlling its squared
density. The bounded current contributes the exponential term and the
remainder contributes its fourth-moment bound. -/
theorem measure_shiftedCurrentDivergence_tail_truncated
    (V : Axis→ShiftedEnvironment dfix R→ℝ) (hV : ∀ i,Measurable (V i))
    (hI : ∀ i,MemLp (V i) 2 (shiftedEnvironmentLaw R dfix))
    {b x v : ℝ} (hb : 0<b) (hx : 0<x) (hv : 0<v) (S : ℝ≥0) :
    shiftedAnnealedLaw dfix R {q : ShiftedWalkSpace dfix R |
      (∃ t≤S,2*x< |walkOccupation
        (fun z=>shiftedCurrentDivergence V (shiftedTranslate z (q.1.1,q.2))) t q.1.2|) ∧
      walkOccupation (fun z=>shiftedCurrentDensity V (shiftedTranslate z (q.1.1,q.2))) S q.1.2≤v}≤
      4*ENNReal.ofReal (Real.exp (-(x^2/(32*(v+b*x)))))+
        (72*(S:ℝ≥0∞)*ENNReal.ofReal ((b^2)⁻¹)*
          (∑ i : Axis,∫⁻ w,ENNReal.ofReal ((V i w)^4) ∂shiftedEnvironmentLaw R dfix))/ENNReal.ofReal (x^2) := by
  let U := truncateShiftedCurrent V b
  let W := fun i w=>V i w-U i w
  have hU i := measurable_truncateShiftedCurrent V hV b i
  have hW i : Measurable (W i) := (hV i).sub (hU i)
  let A := {q : ShiftedWalkSpace dfix R |
    ENNReal.ofReal (x^2)<occupationRunningSquare
      (fun z=>shiftedCurrentDivergence U (shiftedTranslate z (q.1.1,q.2))) S q.1.2 ∧
      walkOccupation (fun z=>shiftedCurrentDensity U (shiftedTranslate z (q.1.1,q.2))) S q.1.2≤v}
  let B := {q : ShiftedWalkSpace dfix R | ∃ t≤S,x< |walkOccupation
      (fun z=>shiftedCurrentDivergence W (shiftedTranslate z (q.1.1,q.2))) t q.1.2|}
  have hA := measure_shiftedCurrentDivergenceRunningTail_le U hU b x v hb.le hx hv
    (abs_truncateShiftedCurrent_le V hb.le) S
  have hWm : Measurable (shiftedCurrentDivergence W) := Finset.measurable_sum _ fun i _=>
    ((hW i).comp (measurePreserving_shiftedTranslate _).measurable).sub (hW i)
  have hB := (measure_shifted_occupation_tail_le _ hWm S hx).trans
    (ENNReal.div_le_div_right (lintegral_shifted_truncation_errorRunningSquare_le V hV hI hb S) _)
  have hsplit (w : ShiftedEnvironment dfix R) :
      shiftedCurrentDivergence V w=shiftedCurrentDivergence U w+shiftedCurrentDivergence W w := by
    unfold shiftedCurrentDivergence
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    dsimp [W]
    ring
  refine (measure_mono (t:=A∪B) ?_).trans ((measure_union_le A B).trans (add_le_add hA hB))
  intro q hq
  obtain ⟨⟨t,ht,htail⟩,hden⟩ := hq
  by_cases hbig : x< |walkOccupation
    (fun z=>shiftedCurrentDivergence U (shiftedTranslate z (q.1.1,q.2))) t q.1.2|
  · apply Or.inl
    refine ⟨?_,(walkOccupation_mono_fun _ _ (fun z=>shiftedCurrentDensity_truncate_le V b _) S q.1.2).trans hden⟩
    refine lt_of_lt_of_le ?_ (le_iSup (fun u : Iic S=>ENNReal.ofReal
      ((walkOccupation (fun z=>shiftedCurrentDivergence U (shiftedTranslate z (q.1.1,q.2))) u.1 q.1.2)^2)) ⟨t,ht⟩)
    apply (ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sq_nonneg x)).2
    rw [←sq_abs (walkOccupation _ t _)]
    exact pow_lt_pow_left₀ hbig hx.le (by decide)
  · apply Or.inr
    refine ⟨t,ht,?_⟩
    simp_rw [hsplit,walkOccupation_add_fun] at htail
    have hh := abs_add_le
      (walkOccupation (fun z=>shiftedCurrentDivergence U (shiftedTranslate z (q.1.1,q.2))) t q.1.2)
      (walkOccupation (fun z=>shiftedCurrentDivergence W (shiftedTranslate z (q.1.1,q.2))) t q.1.2)
    linarith only [htail,hh,le_of_not_gt hbig]

end OrientedLines
