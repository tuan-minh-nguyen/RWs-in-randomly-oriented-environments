module
public import OrientedLines.Model.PathReversal
public import OrientedLines.Model.Reflection
public import OrientedLines.Model.PathMean

/-! # Reflection of the annealed walk and exact vanishing of mixed moments -/
@[expose] public section
open MeasureTheory ProbabilityTheory Finset Set Preorder
open scoped ENNReal NNReal
namespace OrientedLines
variable {dfix : ℕ}

def reflectChoice (i : Axis) (c : Choice) : Choice :=
  (c.1,xor (decide (c.1=i)) c.2)

@[simp] theorem reflectChoice_reflectChoice (i : Axis) (c : Choice) :
    reflectChoice i (reflectChoice i c)=c := by
  rcases c with ⟨j,b⟩
  by_cases h : j=i <;> cases b <;> simp [reflectChoice,h]

theorem reflectLattice_add (i : Axis) (x y : Lattice) :
    reflectLattice i (x+y)=reflectLattice i x+reflectLattice i y := by
  funext j
  by_cases h : j=i
  · subst j; simp [add_comm]
  · simp [reflectLattice_of_ne h]

@[simp] theorem reflectLattice_zero (i : Axis) : reflectLattice i 0=0 := by
  funext j; by_cases h : j=i
  · subst j; simp
  · simp [reflectLattice_of_ne h]

theorem spatialJump_reflectChoice (i : Axis) (c : Choice) :
    spatialJump (reflectChoice i c)=reflectLattice i (spatialJump c) := by
  rcases c with ⟨j,b⟩
  funext k
  by_cases h : j=i
  · subst j
    by_cases hk : k=i
    · subst k; cases b <;> simp [reflectChoice,spatialJump,sgn,unitVec]
    · cases b <;> simp [reflectChoice,spatialJump,sgn,unitVec,reflectLattice_of_ne hk, hk]
  · by_cases hk : k=i
    · subst k; cases b <;> simp [reflectChoice,spatialJump,sgn,unitVec,h, Ne.symm h]
    · simp [reflectChoice,h,reflectLattice_of_ne hk]

theorem jumpRate_reflectChoice (i : Axis) (ω : Environment dfix) (x : Lattice) (c : Choice) :
    jumpRate (reflectEnv i ω) (reflectLattice i x) (reflectChoice i c)=jumpRate ω x c := by
  rcases c with ⟨j,b⟩
  change (1+(sgn (xor (decide (j=i)) b):ℝ)*(drift (reflectEnv i ω) (reflectLattice i x) j:ℝ))/2=_
  rw [drift_reflectEnv,reflectLattice_reflectLattice]
  by_cases h : j=i <;> cases b <;> simp [h,jumpRate,sgn]

theorem pathRate_reflectChoice (i : Axis) (ω : Environment dfix) (x : Lattice) (cs : List Choice) :
    pathRate (reflectEnv i ω) (reflectLattice i x) (cs.map (reflectChoice i))=pathRate ω x cs := by
  induction cs generalizing x with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.map_cons,pathRate,jumpRate_reflectChoice,spatialJump_reflectChoice,←reflectLattice_add,ih]

theorem walkState_reflectChoice (i : Axis) (x : Lattice) (C : ℕ→Choice) (n : ℕ) :
    walkState (reflectLattice i x) (fun k=>reflectChoice i (C k)) n=reflectLattice i (walkState x C n) := by
  induction n with
  | zero => simp
  | succ n ih => rw [walkState_succ,walkState_succ,ih,spatialJump_reflectChoice,reflectLattice_add]

theorem measurable_reflectChoices (i : Axis) :
    Measurable (fun (C : ℕ→Choice) k=>reflectChoice i (C k)) :=
  measurable_pi_lambda _ fun k=>(measurable_of_countable (reflectChoice i)).comp (measurable_pi_apply k)

theorem pathPrefix_reflectChoice (i : Axis) (C : ℕ→Choice) (n : ℕ) :
    pathPrefix (fun k=>reflectChoice i (C k)) n=(pathPrefix C n).map (reflectChoice i) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pathPrefix_succ,pathPrefix_succ,List.map_append,ih];rfl

theorem skeletonLaw_map_reflectChoice (i : Axis) (ω : Environment dfix) :
    (skeletonLaw ω 0).map (fun (C : ℕ→Choice) k=>reflectChoice i (C k))=skeletonLaw (reflectEnv i ω) 0 := by
  let μ := (skeletonLaw ω 0).map (fun (C : ℕ→Choice) k=>reflectChoice i (C k))
  let ν := skeletonLaw (reflectEnv i ω) 0
  let P (I : Finset ℕ) := ν.map (I.restrict : (ℕ→Choice)→_)
  have hP (I : Finset ℕ) : IsFiniteMeasure (P I) := by dsimp [P];infer_instance
  let := hP
  have hν : IsProjectiveLimit ν P := fun I=>rfl
  have hProj : IsProjectiveMeasureFamily (α:=fun _ : ℕ=>Choice) P := by
    intro I J hJI
    dsimp [P]
    rw [Measure.map_map (Finset.measurable_restrict₂ hJI) (Finset.measurable_restrict I),Finset.restrict₂_comp_restrict]
  have hμ : IsProjectiveLimit μ P := by
    apply (isProjectiveLimit_nat_iff hProj μ).2
    intro n
    change μ.map (frestrictLe n)=ν.map (frestrictLe n)
    apply Measure.ext_of_singleton
    intro C
    let D : ℕ→Choice := fun k=>if h:k≤n then C ⟨k,mem_Iic.2 h⟩ else default
    have hC (E : ℕ→Choice) : frestrictLe n E=C ↔ ∀ j<n+1,E j=D j := by
      constructor
      · intro h j hj
        have hj' : j≤n := by omega
        simpa [D,frestrictLe,hj'] using congrFun h ⟨j,mem_Iic.2 hj'⟩
      · intro h
        funext j
        have hj := mem_Iic.1 j.2
        simpa [D,frestrictLe,hj] using h j (by omega)
    rw [Measure.map_apply (measurable_frestrictLe n) (measurableSet_singleton _),
      Measure.map_apply (measurable_frestrictLe n) (measurableSet_singleton _)]
    dsimp only [μ,ν]
    rw [Measure.map_apply (measurable_reflectChoices i) ((measurable_frestrictLe n) (measurableSet_singleton _))]
    have he : (fun (C : ℕ→Choice) k=>reflectChoice i (C k)) ⁻¹' (frestrictLe n ⁻¹' {C}) =
        {E | ∀ j<n+1,E j=reflectChoice i (D j)} := by
      ext E
      change frestrictLe n (fun k=>reflectChoice i (E k))=C ↔ _
      rw [hC]
      constructor
      · intro h j hj; have hh := congrArg (reflectChoice i) (h j hj);simpa using hh
      · intro h j hj; simp [h j hj]
    rw [he,show (frestrictLe n : (ℕ→Choice)→_) ⁻¹' {C} = {E | ∀ j<n+1,E j=D j} by ext E; exact hC E,
      skeletonLaw_prefix_eq_pathRate,skeletonLaw_prefix_eq_pathRate,pathPrefix_reflectChoice]
    rw [←pathRate_reflectChoice i ω 0 ((pathPrefix D (n+1)).map (reflectChoice i))]
    simp [List.map_map,Function.comp_def]
  exact hμ.unique hν

def reflectWalk (i : Axis) (z : WalkSpace) : WalkSpace :=
  (z.1,fun k=>reflectChoice i (z.2 k))

theorem measurable_reflectWalk (i : Axis) : Measurable (reflectWalk i) :=
  measurable_fst.prodMk ((measurable_reflectChoices i).comp measurable_snd)

theorem quenchedLaw_map_reflectWalk (i : Axis) (ω : Environment dfix) :
    (quenchedLaw ω 0).map (reflectWalk i)=quenchedLaw (reflectEnv i ω) 0 := by
  unfold quenchedLaw
  rw [show reflectWalk i=Prod.map id (fun (C : ℕ→Choice) k=>reflectChoice i (C k)) from rfl,
    ←Measure.map_prod_map _ _ measurable_id (measurable_reflectChoices i),Measure.map_id,
    skeletonLaw_map_reflectChoice]

theorem continuousPath_reflectWalk (i : Axis) (z : WalkSpace) (t : ℝ) :
    continuousPath 0 (reflectWalk i z) t=reflectLattice i (continuousPath 0 z t) := by
  unfold continuousPath reflectWalk
  rw [←reflectLattice_zero i,walkState_reflectChoice,reflectLattice_zero]

theorem integral_walk_cross_eq_zero (i j : Axis) (hij : i≠j) {t : ℝ} (ht : 0≤t) :
    (∫ q : Environment dfix×WalkSpace,(continuousPath 0 q.2 t i:ℝ)*
      (continuousPath 0 q.2 t j:ℝ) ∂annealedLaw dfix 0)=0 := by
  let F (q : WalkSpace) := (continuousPath 0 q t i:ℝ)*(continuousPath 0 q t j:ℝ)
  have hFm : Measurable F :=
    ((measurable_of_countable (fun x : Lattice=>(x i:ℝ))).comp (measurable_continuousPath 0 t)).mul
      ((measurable_of_countable (fun x : Lattice=>(x j:ℝ))).comp (measurable_continuousPath 0 t))
  have hFneg (q : WalkSpace) : F (reflectWalk i q)= -F q := by
    simp only [F,continuousPath_reflectWalk,reflectLattice_self,reflectLattice_of_ne (Ne.symm hij),Int.cast_neg,neg_mul]
  have hI : Integrable (fun q : Environment dfix×WalkSpace=>F q.2) (annealedLaw dfix 0) :=
    (memLp_two_continuousPath (dfix:=dfix) 0 ht i).integrable_mul (memLp_two_continuousPath 0 ht j)
  let G (ω : Environment dfix) := ∫ q,F q ∂quenchedLaw ω 0
  have hG (ω : Environment dfix) : G (reflectEnv i ω) = -G ω := by
    dsimp [G]
    rw [←quenchedLaw_map_reflectWalk,integral_map (measurable_reflectWalk i).aemeasurable hFm.aestronglyMeasurable]
    simp_rw [hFneg,integral_neg]
  have hGm : StronglyMeasurable G := by
    simpa only [G,quenchedKernel_apply] using hFm.stronglyMeasurable.integral_kernel (κ:=quenchedKernel dfix 0)
  have hEq : (∫ ω,G (reflectEnv i ω) ∂environmentLaw dfix) = ∫ ω,G ω ∂environmentLaw dfix := by
    rw [←integral_map ((measurePreserving_reflectEnv i (dfix:=dfix)).measurable).aemeasurable]
    · rw [(measurePreserving_reflectEnv i (dfix:=dfix)).map_eq]
    · rw [(measurePreserving_reflectEnv i (dfix:=dfix)).map_eq]
      exact hGm.aestronglyMeasurable
  simp_rw [hG,integral_neg] at hEq
  change (∫ q : Environment dfix×WalkSpace,F q.2 ∂annealedLaw dfix 0)=0
  rw [annealedLaw,Measure.integral_compProd hI]
  simp only [quenchedKernel_apply]
  change (∫ ω,G ω ∂environmentLaw dfix)=0
  linarith

end OrientedLines
