module

public import Mathlib.Data.List.OfFn
public import OrientedLines.Model.JumpChainStep
public import OrientedLines.Model.ExponentialClock
public import OrientedLines.Model.Reversal
public import OrientedLines.Model.ShiftedEnvironment

/-! # Reversal of finite paths of the walk -/

@[expose] public section

open MeasureTheory ProbabilityTheory Preorder Finset
open scoped ENNReal

namespace OrientedLines

variable {dfix : ℕ}

/-- The reversed rates are the rates in the environment with every orientation reversed. -/
theorem jumpRate_reverse_step (ω : Environment dfix) (x : Lattice) (c : Choice) :
    jumpRate (reverse ω) (x + spatialJump c) (flipChoice c) = jumpRate ω x c := by
  have h : drift ω (x + spatialJump c) c.1 = drift ω x c.1 :=
    drift_add_zsmul_unitVec ω x c.1 (sgn c.2)
  rcases c with ⟨i,b⟩
  cases b <;> simp [jumpRate, flipChoice, drift_reverse, h, sgn]

/-- Endpoint of a finite sequence of jumps. -/
def pathEnd (x : Lattice) : List Choice → Lattice
  | [] => x
  | c :: cs => pathEnd (x + spatialJump c) cs

/-- Product of the jump rates along a finite path. -/
noncomputable def pathRate (ω : Environment dfix) (x : Lattice) : List Choice → ℝ
  | [] => 1
  | c :: cs => jumpRate ω x c * pathRate ω (x + spatialJump c) cs

theorem pathEnd_append (x : Lattice) (cs ds : List Choice) :
    pathEnd x (cs ++ ds) = pathEnd (pathEnd x cs) ds := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih => exact ih (x + spatialJump c)

theorem pathEnd_add (x y : Lattice) (cs : List Choice) :
    pathEnd (x+y) cs = x + pathEnd y cs := by
  induction cs generalizing y with
  | nil => rfl
  | cons c cs ih =>
    simp only [pathEnd]
    rw [add_assoc, ih]

theorem pathRate_append (ω : Environment dfix) (x : Lattice) (cs ds : List Choice) :
    pathRate ω x (cs ++ ds) = pathRate ω x cs * pathRate ω (pathEnd x cs) ds := by
  induction cs generalizing x with
  | nil => simp [pathRate, pathEnd]
  | cons c cs ih => simp [pathRate, pathEnd, ih, mul_assoc]

theorem pathRate_translate (ω : Environment dfix) (x y : Lattice) (cs : List Choice) :
    pathRate (translate x ω) y cs = pathRate ω (x+y) cs := by
  induction cs generalizing y with
  | nil => rfl
  | cons c cs ih =>
    simp only [pathRate, jumpRate_translate, ih, add_assoc]

theorem pathEnd_reversed (x : Lattice) (cs : List Choice) :
    pathEnd (pathEnd x cs) (cs.reverse.map flipChoice) = x := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
    rw [List.reverse_cons, List.map_append, pathEnd_append]
    simp only [pathEnd, ih, List.map_cons, List.map_nil, spatialJump_flipChoice, add_neg_cancel_right]

/-- The product of the rates read backwards equals the original product. -/
theorem pathRate_reversed (ω : Environment dfix) (x : Lattice) (cs : List Choice) :
    pathRate (reverse ω) (pathEnd x cs) (cs.reverse.map flipChoice) = pathRate ω x cs := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
    rw [List.reverse_cons, List.map_append, pathRate_append]
    simp only [pathEnd, ih, pathEnd_reversed, List.map_cons, List.map_nil, pathRate,
      jumpRate_reverse_step, mul_one]
    ring

theorem pathRate_measurable (x : Lattice) (cs : List Choice) :
    Measurable (fun ω : Environment dfix => pathRate ω x cs) := by
  induction cs generalizing x with
  | nil => exact measurable_const
  | cons c cs ih => exact (measurable_jumpRate x c).mul (ih _)

theorem pathRate_nonneg (ω : Environment dfix) (x : Lattice) (cs : List Choice) :
    0 ≤ pathRate ω x cs := by
  induction cs generalizing x with
  | nil => simp [pathRate]
  | cons c cs ih => exact mul_nonneg (jumpRate_nonneg _ _ _) (ih _)

/-- Annealed reversal for a fixed sequence of jumps and a test function of the environment
at the final vertex. The same exponential factor applies for the forward and reversed path
because their total rates are both three. -/
theorem integral_pathRate_reversed (cs : List Choice) (F : Environment dfix → ℝ) (S : ℝ) :
    (∫ ω, F (translate (pathEnd 0 cs) ω) * (Real.exp (-3*S) * pathRate ω 0 cs)
      ∂environmentLaw dfix) =
    ∫ ω, F ω * (Real.exp (-3*S) * pathRate (reverse ω) 0 (cs.reverse.map flipChoice))
      ∂environmentLaw dfix := by
  have h := (measurePreserving_translate (dfix:=dfix) (pathEnd 0 cs)).integral_comp
    (translateMeasurableEquiv (pathEnd 0 cs)).measurableEmbedding
    (fun ω => F ω * (Real.exp (-3*S) * pathRate (reverse ω) 0 (cs.reverse.map flipChoice)))
  rw [← h]
  congr 1
  ext ω
  have hrev : reverse (translate (pathEnd 0 cs) ω) = translate (pathEnd 0 cs) (reverse ω) := rfl
  rw [hrev, pathRate_translate, add_zero, pathRate_reversed]


/-- The list of the first n moves of a trajectory. -/
def pathPrefix (C : ℕ → Choice) (n : ℕ) : List Choice := List.ofFn (fun i : Fin n => C i)

theorem pathPrefix_succ (C : ℕ → Choice) (n : ℕ) :
    pathPrefix C (n+1) = pathPrefix C n ++ [C n] := by
  unfold pathPrefix
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

theorem pathEnd_prefix (x : Lattice) (C : ℕ → Choice) (n : ℕ) :
    pathEnd x (pathPrefix C n) = walkState x C n := by
  induction n with
  | zero => simp [pathPrefix, pathEnd]
  | succ n ih => rw [pathPrefix_succ, pathEnd_append, ih, walkState_succ]; rfl

/-- The probability of an arbitrary finite prescribed sequence of jumps under the
actual quenched jump-chain law. -/
theorem skeletonLaw_prefix_eq_pathRate (ω : Environment dfix) (x : Lattice)
    (C : ℕ → Choice) (n : ℕ) :
    skeletonLaw ω x {D | ∀ j < n, D j = C j} =
      ENNReal.ofReal (pathRate ω x (pathPrefix C n) / 3^n) := by
  induction n with
  | zero => simp [pathPrefix, pathRate]
  | succ n ih =>
    cases n with
    | zero =>
      have he : {D : ℕ → Choice | ∀ j < 1, D j = C j} = {D | D 0 = C 0} := by
        ext D
        simp only [Set.mem_ofPred_eq]
        exact ⟨fun h => h 0 (by omega), fun h j hj => by simpa [show j=0 by omega] using h⟩
      rw [he, skeletonLaw_first_move]
      simp [pathPrefix, pathRate]
    | succ k =>
      let P : Set ((i : Finset.Iic k) → Choice) := {frestrictLe k C}
      let A : Set Choice := {C (k+1)}
      have hP : MeasurableSet P := measurableSet_singleton _
      have hA : MeasurableSet A := measurableSet_singleton _
      have hpre : (frestrictLe k : (ℕ → Choice) → _) ⁻¹' P =
          {D | ∀ j < k+1, D j = C j} := by
        ext D
        change frestrictLe k D = frestrictLe k C ↔ _
        simp only [funext_iff, frestrictLe, Set.mem_ofPred_eq]
        exact ⟨fun h j hj => h ⟨j, Finset.mem_Iic.mpr (by omega)⟩,
          fun h j => h j (by have := Finset.mem_Iic.mp j.2; omega)⟩
      have hsucc : {D : ℕ → Choice | ∀ j < k+1+1, D j = C j} =
          (fun D => (frestrictLe k D, D (k+1))) ⁻¹' (P ×ˢ A) := by
        ext D
        change (∀ j < k+1+1, D j = C j) ↔
          D ∈ (frestrictLe k : (ℕ → Choice) → _) ⁻¹' P ∧ D (k+1)=C (k+1)
        rw [hpre]
        constructor
        · intro h
          exact ⟨fun j hj => h j (by omega), h _ (by omega)⟩
        · rintro ⟨hlo,hlast⟩ j hj
          rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | hj'
          · exact hlo j hj'
          · simpa only [hj'] using hlast
      rw [hsucc, ← Measure.map_apply
        ((measurable_frestrictLe k).prodMk (measurable_pi_apply (k+1))) (hP.prod hA),
        skeleton_step, Measure.compProd_apply_prod hP hA]
      dsimp only [P]
      rw [Measure.restrict_singleton, lintegral_smul_measure, lintegral_dirac,
        Measure.map_apply (measurable_frestrictLe k) hP]
      change (skeletonLaw ω x ((frestrictLe k : (ℕ → Choice) → _) ⁻¹' P)) *
        nextChoiceKernel ω x k (frestrictLe k C) A = _
      rw [hpre, ih, nextChoice_along, pathPrefix_succ C (k+1), pathRate_append, pathEnd_prefix]
      simp only [pathRate, mul_one, pow_succ]
      rw [← ENNReal.ofReal_mul (div_nonneg (pathRate_nonneg ω x (pathPrefix C (k+1))) (by positivity))]
      congr 1
      ring


theorem pathPrefix_eq_iff (C D : ℕ → Choice) (n : ℕ) :
    pathPrefix D n = pathPrefix C n ↔ ∀ j < n, D j = C j := by
  constructor
  · intro h j hj
    have hh := congrArg (fun l : List Choice => l[j]?) h
    simpa [pathPrefix, hj] using hh
  · intro h
    unfold pathPrefix
    exact congrArg List.ofFn (funext fun i => h i i.isLt)

theorem pathPrefix_surj (cs : List Choice) : ∃ C : ℕ → Choice, pathPrefix C cs.length = cs := by
  let C : ℕ → Choice := fun i => cs[i]?.getD default
  refine ⟨C,?_⟩
  calc
    pathPrefix C cs.length = List.ofFn cs.get := by
      unfold pathPrefix
      exact congrArg List.ofFn (funext fun i => by simp [C, i.isLt])
    _ = cs := List.ofFn_get cs

/-- The exact probability of each list of moves under the quenched law. -/
theorem skeletonLaw_pathPrefix (ω : Environment dfix) (x : Lattice) (cs : List Choice) :
    skeletonLaw ω x {D | pathPrefix D cs.length = cs} =
      ENNReal.ofReal (pathRate ω x cs / 3^cs.length) := by
  obtain ⟨C,hC⟩ := pathPrefix_surj cs
  have he : {D | pathPrefix D cs.length = cs} =
      {D | ∀ j < cs.length, D j = C j} := by
    ext D
    change pathPrefix D cs.length = cs ↔ ∀ j < cs.length, D j = C j
    calc
      _ ↔ pathPrefix D cs.length = pathPrefix C cs.length := by rw [hC]
      _ ↔ _ := pathPrefix_eq_iff C D cs.length
  rw [he, skeletonLaw_prefix_eq_pathRate, hC]

/-- Reversal with a test set in the independent, uniformly shifted environment. -/
theorem lintegral_shifted_pathRate_reversed {R : ℕ} [NeZero R] (cs : List Choice)
    (F : ShiftedEnvironment dfix R → ℝ≥0∞) (hF : Measurable F) (a : ℝ≥0∞) :
    (∫⁻ w, F (shiftedTranslate (pathEnd 0 cs) w) *
      (a * ENNReal.ofReal (pathRate w.1 0 cs / 3^cs.length)) ∂shiftedEnvironmentLaw R dfix) =
    ∫⁻ w, F w * (a * ENNReal.ofReal
      (pathRate (reverse w.1) 0 (cs.reverse.map flipChoice) / 3^cs.length))
      ∂shiftedEnvironmentLaw R dfix := by
  let G : ShiftedEnvironment dfix R → ℝ≥0∞ := fun w =>
    F w * (a * ENNReal.ofReal
      (pathRate (reverse w.1) 0 (cs.reverse.map flipChoice) / 3^cs.length))
  have hG : Measurable G :=
    hF.mul (measurable_const.mul (ENNReal.measurable_ofReal.comp
      (((pathRate_measurable 0 _).comp (measurable_reverse.comp measurable_fst)).div_const _)))
  rw [← (measurePreserving_shiftedTranslate (R:=R) (dfix:=dfix) (pathEnd 0 cs)).lintegral_comp hG]
  apply lintegral_congr
  intro w
  dsimp only [G, shiftedTranslate]
  have hrev : reverse (translate (pathEnd 0 cs) w.1) =
      translate (pathEnd 0 cs) (reverse w.1) := rfl
  rw [hrev, pathRate_translate, add_zero, pathRate_reversed]


theorem measurableSet_pathPrefix_eq (cs : List Choice) :
    MeasurableSet {D : ℕ → Choice | pathPrefix D cs.length = cs} := by
  obtain ⟨C,hC⟩ := pathPrefix_surj cs
  have he : {D : ℕ → Choice | pathPrefix D cs.length = cs} =
      ⋂ j : Fin cs.length, {D : ℕ → Choice | D j = C j} := by
    ext D
    rw [Set.mem_iInter]
    change pathPrefix D cs.length = cs ↔ ∀ j : Fin cs.length, D j = C j
    have hh : pathPrefix D cs.length = cs ↔ ∀ j < cs.length, D j = C j := by
      simpa only [hC] using pathPrefix_eq_iff C D cs.length
    rw [hh]
    exact ⟨fun h j => h j j.isLt, fun h j hj => h ⟨j,hj⟩⟩
  rw [he]
  refine MeasurableSet.iInter fun j => ?_
  change MeasurableSet ((fun D : ℕ → Choice => D j) ⁻¹' {C j})
  exact measurable_pi_apply (j : ℕ) (measurableSet_singleton (C j))

/-- Probability of a prescribed ordered list of moves and a measurable clock event
with exactly that many jumps, jointly with the final environment. -/
theorem annealedLaw_finitePath (cs : List Choice) (S : ℝ)
    (A : Set (Environment dfix)) (hA : MeasurableSet A)
    (B : Set ClockSpace) (hB : MeasurableSet B)
    (hcount : ∀ g ∈ B, (realizedJumpClock g).count S = cs.length) :
    annealedLaw dfix 0 {q | q.2.1 ∈ B ∧ pathPrefix q.2.2 cs.length = cs ∧
      translate (continuousPath 0 q.2 S) q.1 ∈ A} =
    ∫⁻ ω in translate (pathEnd 0 cs) ⁻¹' A,
      gapLaw B * ENNReal.ofReal (pathRate ω 0 cs / 3^cs.length) ∂environmentLaw dfix := by
  let E := translate (pathEnd 0 cs) ⁻¹' A
  let L := {D : ℕ → Choice | pathPrefix D cs.length = cs}
  have hE : MeasurableSet E := measurable_translate _ hA
  have hL : MeasurableSet L := measurableSet_pathPrefix_eq cs
  have he : {q : Environment dfix × WalkSpace | q.2.1 ∈ B ∧
      pathPrefix q.2.2 cs.length = cs ∧
      translate (continuousPath 0 q.2 S) q.1 ∈ A} = E ×ˢ (B ×ˢ L) := by
    ext q
    change (_ ∧ _ ∧ _) ↔ q.1 ∈ E ∧ q.2.1 ∈ B ∧ q.2.2 ∈ L
    constructor
    · rintro ⟨hb,hl,ha⟩
      have hx : continuousPath 0 q.2 S = pathEnd 0 cs := by
        rw [continuousPath, hcount _ hb, ← pathEnd_prefix, hl]
      exact ⟨by simpa only [E,Set.mem_preimage,← hx] using ha,hb,hl⟩
    · rintro ⟨ha,hb,hl⟩
      have hx : continuousPath 0 q.2 S = pathEnd 0 cs := by
        rw [continuousPath,hcount _ hb,← pathEnd_prefix]
        exact congrArg (pathEnd 0) hl
      exact ⟨hb,hl,by simpa only [hx,E,Set.mem_preimage] using ha⟩
  rw [he, annealedLaw, Measure.compProd_apply_prod hE (hB.prod hL)]
  apply lintegral_congr
  intro ω
  rw [quenchedKernel_apply, quenchedLaw, Measure.prod_prod, skeletonLaw_pathPrefix]

/-- The actual annealed reversed list law at time S on every clock event with fixed
jump count. The clock event is retained here, rather than reversed. -/
theorem annealedLaw_finitePath_reversed (cs : List Choice) (S : ℝ)
    (A : Set (Environment dfix)) (hA : MeasurableSet A)
    (B : Set ClockSpace) (hB : MeasurableSet B)
    (hcount : ∀ g ∈ B, (realizedJumpClock g).count S = cs.length) :
    annealedLaw dfix 0 {q | q.2.1 ∈ B ∧ pathPrefix q.2.2 cs.length = cs ∧
      translate (continuousPath 0 q.2 S) q.1 ∈ A} =
    ∫⁻ ω in A, gapLaw B * ENNReal.ofReal
      (pathRate (reverse ω) 0 (cs.reverse.map flipChoice) / 3^cs.length)
      ∂environmentLaw dfix := by
  rw [annealedLaw_finitePath cs S A hA B hB hcount,
    ← lintegral_indicator (measurable_translate _ hA), ← lintegral_indicator hA]
  let G : Environment dfix → ℝ≥0∞ := A.indicator fun ω => gapLaw B *
    ENNReal.ofReal (pathRate (reverse ω) 0 (cs.reverse.map flipChoice) / 3^cs.length)
  have hG : Measurable G := (measurable_const.mul (ENNReal.measurable_ofReal.comp
    (((pathRate_measurable 0 _).comp measurable_reverse).div_const _))).indicator hA
  change _ = ∫⁻ ω,G ω ∂environmentLaw dfix
  rw [← (measurePreserving_translate (dfix:=dfix) (pathEnd 0 cs)).lintegral_comp hG]
  apply lintegral_congr
  intro ω
  by_cases h : translate (pathEnd 0 cs) ω ∈ A
  · have hrev : reverse (translate (pathEnd 0 cs) ω) =
        translate (pathEnd 0 cs) (reverse ω) := rfl
    simp only [G, Set.indicator_of_mem h, Set.indicator_of_mem (show ω ∈
      translate (pathEnd 0 cs) ⁻¹' A from h), hrev, pathRate_translate,add_zero,pathRate_reversed]
  · simp only [G, Set.indicator_of_notMem h, Set.indicator_of_notMem (show ω ∉
      translate (pathEnd 0 cs) ⁻¹' A from h)]

end OrientedLines
