module
public import OrientedLines.Model.ShiftedAdditiveMaximal

/-! # Resolvent estimate for functions of the uniform shift -/
@[expose] public section
open MeasureTheory Finset
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Discrete
variable {dfix R : ℕ} [NeZero R]

theorem norm_shiftedTransLp_add_sub_le (x y : Lattice) (h : ShiftedEnvL2 dfix R) :
    ‖shiftedTransLp (x+y) h-h‖≤‖shiftedTransLp x h-h‖+‖shiftedTransLp y h-h‖ := by
  rw [← shiftedTransLp_comp]
  calc
    _ = ‖shiftedTransLp y (shiftedTransLp x h-h)+(shiftedTransLp y h-h)‖ := by
      rw [map_sub]; congr 1; abel
    _ ≤ _ := (norm_add_le _ _).trans_eq (by rw [(shiftedTransLp y).norm_map])

theorem norm_shiftedTransLp_nsmul_sub_le (n : ℕ) (x : Lattice) (h : ShiftedEnvL2 dfix R) :
    ‖shiftedTransLp (n • x) h-h‖≤(n:ℝ)*‖shiftedTransLp x h-h‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul,Nat.cast_succ,add_mul,one_mul]
    exact (norm_shiftedTransLp_add_sub_le _ _ h).trans (add_le_add ih le_rfl)

theorem norm_shiftedTransLp_sum_sub_le {ι : Type*} (s : Finset ι) (x : ι→Lattice)
    (h : ShiftedEnvL2 dfix R) :
    ‖shiftedTransLp (∑ i∈s,x i) h-h‖≤∑ i∈s,‖shiftedTransLp (x i) h-h‖ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi,Finset.sum_insert hi]
    exact (norm_shiftedTransLp_add_sub_le _ _ h).trans (add_le_add le_rfl ih)

/-- Representatives of each shift with each component less than R. -/
def shiftRepresentative (θ : CellShift R) : Lattice := fun i=>(θ i).val

theorem cellResidue_shiftRepresentative (θ : CellShift R) :
    cellResidue R (shiftRepresentative θ)=θ := by
  funext i
  change (((θ i).val:ℤ):ZMod R)=θ i
  rw [Int.cast_natCast,ZMod.natCast_zmod_val]

theorem shiftRepresentative_eq_sum (θ : CellShift R) :
    shiftRepresentative θ=∑ i : Axis,(θ i).val • unitVec i := by
  funext j
  simp only [shiftRepresentative,Finset.sum_apply,Pi.smul_apply,unitVec,Pi.single_apply]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i hi hij
    rw [if_neg (Ne.symm hij)]
    simp
  · simp

theorem norm_shiftedTransLp_shiftRepresentative_sub_le (θ : CellShift R)
    (h : ShiftedEnvL2 dfix R) :
    ‖shiftedTransLp (shiftRepresentative θ) h-h‖≤(3:ℝ)*R*Real.sqrt (2*⟪h,shiftedEnvH h⟫) := by
  have hE : 0≤2*⟪h,shiftedEnvH h⟫ := by positivity [inner_shiftedEnvH_nonneg h]
  have hi (i : Axis) : ‖shiftedTransLp (unitVec i) h-h‖≤Real.sqrt (2*⟪h,shiftedEnvH h⟫) := by
    apply (Real.le_sqrt (norm_nonneg _) hE).mpr
    rw [inner_shiftedEnvH_self,show (2:ℝ)*((∑ i : Axis,‖shiftedTransLp (unitVec i) h-h‖^2)/2)=
      ∑ i : Axis,‖shiftedTransLp (unitVec i) h-h‖^2 by ring]
    exact Finset.single_le_sum (f:=fun j : Axis=>‖shiftedTransLp (unitVec j) h-h‖^2) (fun _ _=>sq_nonneg _) (Finset.mem_univ i)
  rw [shiftRepresentative_eq_sum]
  calc
    _ ≤ ∑ i : Axis,‖shiftedTransLp ((θ i).val • unitVec i) h-h‖ :=
      norm_shiftedTransLp_sum_sub_le _ _ _
    _ ≤ ∑ _i : Axis,(R:ℝ)*Real.sqrt (2*⟪h,shiftedEnvH h⟫) := by
      apply Finset.sum_le_sum
      intro i _
      refine (norm_shiftedTransLp_nsmul_sub_le (θ i).val (unitVec i) h).trans ?_
      gcongr
      · exact_mod_cast (θ i).val_lt.le
      · exact hi i
    _ = _ := by simp [Axis,nsmul_eq_mul,mul_assoc]

theorem norm_shiftedTransLp_neg_sub_le (x : Lattice) (h : ShiftedEnvL2 dfix R) :
    ‖shiftedTransLp (-x) h-h‖=‖shiftedTransLp x h-h‖ := by
  rw [← (shiftedTransLp x).norm_map (shiftedTransLp (-x) h-h),map_sub,shiftedTransLp_comp,
    neg_add_cancel,shiftedTransLp_zero,norm_sub_rev]

/-- A shift-only observable of zero mean is orthogonal to the average of all
translations through the shift period. -/
theorem sum_shiftedTransLp_shiftOnly_eq_zero (a : CellShift R→ℝ)
    (ha : ∑ θ,a θ=0)
    (hI : MemLp (fun w : ShiftedEnvironment dfix R=>a w.2) 2 (shiftedEnvironmentLaw R dfix)) :
    ∑ θ : CellShift R,shiftedTransLp (shiftRepresentative θ) (hI.toLp (fun w : ShiftedEnvironment dfix R=>a w.2))=0 := by
  classical
  let f := hI.toLp (fun w : ShiftedEnvironment dfix R=>a w.2)
  apply Lp.ext_iff.2
  filter_upwards [Lp.coeFn_finsetSum Finset.univ (fun θ : CellShift R=>shiftedTransLp (shiftRepresentative θ) f),
    ae_all_iff.2 (fun θ : CellShift R=>coeFn_shiftedTransLp (shiftRepresentative θ) f),
    ae_all_iff.2 (fun θ : CellShift R=>(measurePreserving_shiftedTranslate (dfix:=dfix) (R:=R)
      (shiftRepresentative θ)).quasiMeasurePreserving.ae hI.coeFn_toLp),
    Lp.coeFn_zero ℝ 2 (shiftedEnvironmentLaw R dfix)] with w h1 h2 h3 h4
  rw [h1,h4]
  simp only [Pi.zero_apply]
  calc
    _ = ∑ θ : CellShift R,a (w.2+θ) := by
      rw [Finset.sum_apply]
      apply Finset.sum_congr rfl
      intro θ hθ
      rw [h2 θ]
      change hI.toLp (fun w : ShiftedEnvironment dfix R=>a w.2) (shiftedTranslate (shiftRepresentative θ) w)=_
      rw [h3 θ]
      simp [shiftedTranslate,cellResidue_shiftRepresentative]
    _ = ∑ θ : CellShift R,a θ := Fintype.sum_equiv (Equiv.addLeft w.2) _ _ (fun _=>rfl)
    _ = 0 := ha

theorem inner_shiftOnly_le (a : CellShift R→ℝ) (ha : ∑ θ,a θ=0)
    (hI : MemLp (fun w : ShiftedEnvironment dfix R=>a w.2) 2 (shiftedEnvironmentLaw R dfix))
    (h : ShiftedEnvL2 dfix R) :
    ⟪hI.toLp (fun w : ShiftedEnvironment dfix R=>a w.2),h⟫ ≤ 3*(R:ℝ)*‖hI.toLp (fun w : ShiftedEnvironment dfix R=>a w.2)‖*Real.sqrt (2*⟪h,shiftedEnvH h⟫) := by
  classical
  let f := hI.toLp (fun w : ShiftedEnvironment dfix R=>a w.2)
  have hz := sum_shiftedTransLp_shiftOnly_eq_zero a ha hI
  have hcard : 0<(Fintype.card (CellShift R):ℝ) := by rw [card_cellShift]; exact_mod_cast pow_pos (NeZero.pos R) 3
  apply le_of_mul_le_mul_left _ hcard
  calc
    _ = ∑ θ : CellShift R,⟪f,h-shiftedTransLp (-shiftRepresentative θ) h⟫ := by
      simp only [inner_sub_right,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul,
        ← inner_shiftedTransLp,← sum_inner,show ∑ θ : CellShift R,shiftedTransLp (shiftRepresentative θ) f=0 from hz,
        inner_zero_left,sub_zero,Finset.card_univ]
      rfl
    _ ≤ ∑ θ : CellShift R,‖f‖*‖h-shiftedTransLp (-shiftRepresentative θ) h‖ :=
      Finset.sum_le_sum fun _ _=>real_inner_le_norm _ _
    _ ≤ ∑ _θ : CellShift R,‖f‖*(3*(R:ℝ)*Real.sqrt (2*⟪h,shiftedEnvH h⟫)) := by
      apply Finset.sum_le_sum
      intro θ _
      rw [norm_sub_rev,norm_shiftedTransLp_neg_sub_le]
      exact mul_le_mul_of_nonneg_left (norm_shiftedTransLp_shiftRepresentative_sub_le θ h) (norm_nonneg _)
    _ = _ := by rw [Finset.sum_const,nsmul_eq_mul,Finset.card_univ]; ring

theorem inner_shiftedEnvResolvent_shiftOnly_le (a : CellShift R→ℝ) (ha : ∑ θ,a θ=0)
    (hI : MemLp (fun w : ShiftedEnvironment dfix R=>a w.2) 2 (shiftedEnvironmentLaw R dfix))
    {lam : ℝ} (hlam : 0<lam) :
    ⟪hI.toLp (fun w : ShiftedEnvironment dfix R=>a w.2),shiftedEnvResolvent hlam (hI.toLp (fun w : ShiftedEnvironment dfix R=>a w.2))⟫≤
      18*(R:ℝ)^2*‖hI.toLp (fun w : ShiftedEnvironment dfix R=>a w.2)‖^2 := by
  let f := hI.toLp (fun w : ShiftedEnvironment dfix R=>a w.2)
  let h := shiftedEnvResolvent hlam f
  have hE := inner_shiftedEnvResolvent hlam f
  have hpos : 0≤⟪f,h⟫ := by rw [hE]; positivity [inner_shiftedEnvH_nonneg h]
  have hE' : ⟪h,shiftedEnvH h⟫≤⟪f,h⟫ := by rw [hE]; linarith [mul_nonneg hlam.le (sq_nonneg ‖h‖)]
  have hs := inner_shiftOnly_le a ha hI h
  change ⟪f,h⟫≤_
  by_cases hz : ⟪f,h⟫=0
  · rw [hz]; positivity
  have hx : 0<⟪f,h⟫ := lt_of_le_of_ne hpos (Ne.symm hz)
  have hb : ⟪f,h⟫≤3*(R:ℝ)*‖f‖*Real.sqrt (2*⟪f,h⟫) :=
    hs.trans (by gcongr)
  have hsq := (sq_le_sq₀ hpos (by positivity)).mpr hb
  rw [mul_pow,Real.sq_sqrt (by positivity)] at hsq
  apply le_of_mul_le_mul_right _ hx
  nlinarith

end OrientedLines
