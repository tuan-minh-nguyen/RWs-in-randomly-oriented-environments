module
public import OrientedLines.Model.FiniteLineConditioning
public import OrientedLines.Model.ShiftedLaplacianL2
public import Mathlib.MeasureTheory.Function.FactorsThrough
public import Mathlib.Probability.Independence.Integration

/-! # Covariance of finite-line observables with the independent shift -/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Discrete
variable {dfix R : ℕ}

theorem mem_nearbyLines_iff (D : ℝ) (b : LineIndex dfix) :
    b ∈ nearbyLines dfix D ↔ ∀ j : Axis, j ≠ b.1.1 → |(b.2.val j : ℝ)| ≤ 2*D := by
  constructor
  · rintro ⟨y,hy,h⟩
    have hy0 : y=0 := by
      funext j
      have hj := (Box.originCube 0).mem_vertices.mp hy j
      simp [Box.originCube] at hj
      change y j=0
      omega
    subst y
    simpa using h
  · intro h
    exact ⟨0,(Box.originCube 0).mem_vertices.mpr (by intro j; simp [Box.originCube]),by simpa using h⟩

/-- The two sets of line orientations are disjoint when the translations
separate them in at least one transverse direction for each oriented axis. -/
theorem finiteLine_disjoint (D : ℝ) (x : Site 3)
    (hx : ∀ i : OrientedAxis dfix, ∃ j : Axis, j≠i.1 ∧ 4*D < |(x j:ℝ)|) :
    Disjoint (nearbyLines dfix D)
      ((fun b : LineIndex dfix => (⟨b.1,planeShift b.1.1 x b.2⟩ : LineIndex dfix)) ''
        nearbyLines dfix D) := by
  rw [Set.disjoint_left]
  intro b hb hc
  obtain ⟨a,ha,rfl⟩ := hc
  obtain ⟨j,hj,hxj⟩ := hx a.1
  have h1 := (mem_nearbyLines_iff D a).mp ha j hj
  have h2 := (mem_nearbyLines_iff D _).mp hb j hj
  change |((planeShift a.1.1 x a.2).val j:ℝ)|≤2*D at h2
  simp only [planeShift,Equiv.coe_fn_mk,transverse,Function.update_of_ne hj,Pi.add_apply,Int.cast_add] at h2
  have he := abs_sub_le ((x j:ℝ)+(a.2.val j:ℝ)) 0 (a.2.val j:ℝ)
  simp only [sub_zero,add_sub_cancel_right,zero_sub,abs_neg] at he
  linarith

theorem indepFun_finiteLine_translate (D : ℝ) (x : Site 3)
    (hx : ∀ i : OrientedAxis dfix, ∃ j : Axis, j≠i.1 ∧ 4*D < |(x j:ℝ)|)
    (f : ShiftedEnvironment dfix R→ℝ)
    (hf : Measurable[finiteLineSigma dfix R D] f) (θ θ' : CellShift R) :
    IndepFun (fun ω => f (ω,θ)) (fun ω=>f (translate x ω,θ')) (environmentLaw dfix) := by
  classical
  obtain ⟨g,hg,hfg⟩ := hf.exists_eq_measurable_comp
  let A := (finite_nearbyLines dfix D).toFinset
  let σ : LineIndex dfix → LineIndex dfix := fun b => ⟨b.1,planeShift b.1.1 x b.2⟩
  let B := A.image σ
  have hAB : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro b hb hc
    exact Set.disjoint_left.mp (finiteLine_disjoint (dfix:=dfix) D x hx)
      ((finite_nearbyLines dfix D).mem_toFinset.mp hb)
      (by obtain ⟨a,ha,he⟩ := Finset.mem_image.mp hc
          exact ⟨a,(finite_nearbyLines dfix D).mem_toFinset.mp ha,he⟩)
  let gA : (A→ℝ)→ℝ := fun v=>g (θ,fun b=>v ⟨b.val,(finite_nearbyLines dfix D).mem_toFinset.mpr b.property⟩)
  let gB : (B→ℝ)→ℝ := fun v=>g (θ',fun b=>v ⟨σ b.val,Finset.mem_image_of_mem σ
    ((finite_nearbyLines dfix D).mem_toFinset.mpr b.property)⟩)
  have hA : Measurable gA := hg.comp (measurable_const.prodMk
    (measurable_pi_lambda _ fun b=>measurable_pi_apply _))
  have hB : Measurable gB := hg.comp (measurable_const.prodMk
    (measurable_pi_lambda _ fun b=>measurable_pi_apply _))
  have h := ((iIndepFun_lineVar dfix).indepFun_finset A B hAB measurable_lineVar).comp hA hB
  convert h using 1
  · funext ω
    rw [hfg]
    rfl
  · funext ω
    rw [hfg]
    rfl

/-- A finite-line observable with zero mean at each fixed shift has zero
translation covariance outside the union of the transverse strips. -/
theorem integral_mul_translate_finiteLine_eq_zero [NeZero R] (D : ℝ) (x : Site 3)
    (hx : ∀ i : OrientedAxis dfix, ∃ j : Axis, j≠i.1 ∧ 4*D < |(x j:ℝ)|)
    (f : ShiftedEnvironment dfix R→ℝ)
    (hf : Measurable[finiteLineSigma dfix R D] f)
    (h₂ : MemLp f 2 (shiftedEnvironmentLaw R dfix))
    (hc : ∀ θ, ∫ ω, f (ω,θ) ∂environmentLaw dfix=0) :
    ∫ w, f w*f (shiftedTranslate x w) ∂shiftedEnvironmentLaw R dfix=0 := by
  have hm : Measurable f := hf.mono (finiteLineSigma_le R D) le_rfl
  have hI : Integrable (fun w=>f w*f (shiftedTranslate x w)) (shiftedEnvironmentLaw R dfix) :=
    h₂.integrable_mul (h₂.comp_measurePreserving (measurePreserving_shiftedTranslate x))
  rw [shiftedEnvironmentLaw,integral_prod_symm _ hI]
  have hθ (θ : CellShift R) : (∫ ω, f (ω,θ)*f (translate x ω,θ+cellResidue R x) ∂environmentLaw dfix)=0 := by
    have hA : Measurable (fun ω : Environment dfix=>f (ω,θ)) := hm.comp (measurable_id.prodMk measurable_const)
    have hB : Measurable (fun ω : Environment dfix=>f (translate x ω,θ+cellResidue R x)) :=
      hm.comp ((measurePreserving_translate x).measurable.prodMk measurable_const)
    rw [(indepFun_finiteLine_translate D x hx f hf θ (θ+cellResidue R x)).integral_fun_mul_eq_mul_integral
      hA.aestronglyMeasurable hB.aestronglyMeasurable,hc θ,zero_mul]
  simp only [shiftedTranslate,hθ,integral_zero]

/-- The pointwise covariance bound used for the centered finite-line term
in the proof of (finav). -/
theorem abs_inner_finiteLine_translate_le [NeZero R] (D : ℝ) (x : Site 3)
    (f : ShiftedEnvironment dfix R→ℝ)
    (hf : Measurable[finiteLineSigma dfix R D] f)
    (h₂ : MemLp f 2 (shiftedEnvironmentLaw R dfix))
    (hc : ∀ θ, ∫ ω, f (ω,θ) ∂environmentLaw dfix=0) :
    |⟪h₂.toLp f,shiftedTransLp x (h₂.toLp f)⟫| ≤
      ‖h₂.toLp f‖^2 * ∑ i : OrientedAxis dfix,
        (if ∀ j : Axis, j≠i.1 → |(x j:ℝ)|≤4*D then 1 else 0) := by
  classical
  by_cases h : ∀ i : OrientedAxis dfix, ∃ j : Axis, j≠i.1 ∧ 4*D < |(x j:ℝ)|
  · have he : ⟪h₂.toLp f,shiftedTransLp x (h₂.toLp f)⟫=0 := by
      rw [L2.inner_def,← integral_mul_translate_finiteLine_eq_zero D x h f hf h₂ hc]
      apply integral_congr_ae
      filter_upwards [h₂.coeFn_toLp,coeFn_shiftedTransLp x (h₂.toLp f),
        (measurePreserving_shiftedTranslate (R:=R) (dfix:=dfix) x).quasiMeasurePreserving.ae h₂.coeFn_toLp]
        with w h1 h2 h3
      change (shiftedTransLp x (h₂.toLp f)) w*(h₂.toLp f) w=f w*f (shiftedTranslate x w)
      rw [h1,h2,h3,mul_comm]
    rw [he,abs_zero]
    exact mul_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _=>by split <;> norm_num)
  · push Not at h
    obtain ⟨i,hi⟩ := h
    have hsum : (1:ℝ) ≤ ∑ i : OrientedAxis dfix,
        (if ∀ j : Axis, j≠i.1 → |(x j:ℝ)|≤4*D then 1 else 0) := by
      calc
        (1:ℝ) = (if ∀ j : Axis, j≠i.1 → |(x j:ℝ)|≤4*D then 1 else 0) := by rw [if_pos hi]
        _ ≤ _ := Finset.single_le_sum (f := fun a : OrientedAxis dfix => if ∀ j : Axis, j≠a.1 → |(x j:ℝ)|≤4*D then (1:ℝ) else 0) (fun _ _=>by split <;> norm_num) (Finset.mem_univ i)
    calc
      _ ≤ ‖h₂.toLp f‖*‖shiftedTransLp x (h₂.toLp f)‖ := abs_real_inner_le_norm _ _
      _ = ‖h₂.toLp f‖^2 := by rw [(shiftedTransLp x).norm_map,pow_two]
      _ ≤ _ := le_mul_of_one_le_right (sq_nonneg _) hsum

end OrientedLines
