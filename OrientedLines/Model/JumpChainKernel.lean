module

public import OrientedLines.Model.JumpChain

/-!
# Measurable dependence of the jump chain on the environment

The quenched law of the sequence of moves is a Markov kernel from the environment. Its
composition with the law of the environment is the annealed law of the environment and the
sequence of moves.
-/

@[expose] public section

open Finset MeasurableEquiv MeasureTheory Preorder ProbabilityTheory
open scoped ENNReal NNReal

namespace OrientedLines

noncomputable section

variable {dfix : ℕ}

lemma measurable_drift (x : Lattice) (i : Axis) :
    Measurable (fun ω : Environment dfix => drift ω x i) := by
  by_cases h : (i : ℕ) < dfix
  · simp only [drift, h, dite_true]
    exact (measurable_of_countable sgn).comp
      ((measurable_pi_apply (transverse i x)).comp
        (measurable_pi_apply (⟨i, h⟩ : OrientedAxis dfix)))
  · simp only [drift, h, dite_false]
    exact measurable_const

lemma measurable_jumpRate (x : Lattice) (c : Choice) :
    Measurable (fun ω : Environment dfix => jumpRate ω x c) := by
  unfold jumpRate
  exact ((measurable_const.mul
    (Int.cast_continuous.measurable.comp (measurable_drift x c.1))).const_add 1).div_const 2

lemma measurable_choiceWeight (x : Lattice) (c : Choice) :
    Measurable (fun ω : Environment dfix => choiceWeight ω x c) :=
  ENNReal.measurable_ofReal.comp ((measurable_jumpRate x c).div_const 3)

lemma measurable_choiceWeight_prod (c : Choice) :
    Measurable (fun q : Environment dfix × Lattice => choiceWeight q.1 q.2 c) :=
  measurable_from_prod_countable_left (fun x => measurable_choiceWeight x c)

/-- The law of the next move is measurable in the environment for each fixed vertex. -/
def choiceMeasureKernel (dfix : ℕ) : Kernel (Environment dfix × Lattice) Choice where
  toFun q := (choicePMF q.1 q.2).toMeasure
  measurable' := by
    apply Measure.measurable_of_measurable_coe
    intro s hs
    simp_rw [PMF.toMeasure_apply_fintype]
    apply Finset.measurable_sum
    intro c _hc
    by_cases hc : c ∈ s
    · simp only [hc, Set.indicator_of_mem, choicePMF_apply]
      change Measurable (fun q : Environment dfix × Lattice => choiceWeight q.1 q.2 c)
      exact measurable_choiceWeight_prod c
    · simp [hc]

instance : IsMarkovKernel (choiceMeasureKernel dfix) where
  isProbabilityMeasure q := by
    change IsProbabilityMeasure (choicePMF q.1 q.2).toMeasure
    infer_instance

lemma measurable_prefixState (start : Lattice) (k : ℕ) :
    Measurable (fun h : (i : Iic k) → Choice => prefixState start h) :=
  measurable_of_countable _

/-- The transition to the next move, with the environment retained as a measurable
parameter. -/
def nextChoiceJointKernel (dfix : ℕ) (start : Lattice) (k : ℕ) :
    Kernel (Environment dfix × ((i : Iic k) → Choice)) Choice :=
  (choiceMeasureKernel dfix).comap (fun q => (q.1, prefixState start q.2))
    (measurable_fst.prodMk ((measurable_prefixState start k).comp measurable_snd))

instance (start : Lattice) (k : ℕ) : IsMarkovKernel (nextChoiceJointKernel dfix start k) := by
  unfold nextChoiceJointKernel
  infer_instance

@[simp] lemma nextChoiceJointKernel_apply (ω : Environment dfix) (start : Lattice) (k : ℕ)
    (h : (i : Iic k) → Choice) (A : Set Choice) :
    nextChoiceJointKernel dfix start k (ω, h) A = nextChoiceKernel ω start k h A := rfl

/-- The first move, as a measurable kernel on prefixes of length one. -/
def initialChoiceKernel (dfix : ℕ) (start : Lattice) :
    Kernel (Environment dfix) ((i : Iic 0) → Choice) :=
  ((choiceMeasureKernel dfix).comap (fun ω => (ω, start))
    (measurable_id.prodMk measurable_const)).map
      (MeasurableEquiv.piUnique (fun _ : Iic (0 : ℕ) => Choice)).symm

instance (start : Lattice) : IsMarkovKernel (initialChoiceKernel dfix start) := by
  unfold initialChoiceKernel
  exact Kernel.IsMarkovKernel.map _ (by fun_prop)

@[simp] lemma initialChoiceKernel_apply (ω : Environment dfix) (start : Lattice) :
    initialChoiceKernel dfix start ω =
      (choicePMF ω start).toMeasure.map
        (MeasurableEquiv.piUnique (fun _ : Iic (0 : ℕ) => Choice)).symm := by
  rw [initialChoiceKernel, Kernel.map_apply _ (by fun_prop), Kernel.comap_apply]
  rfl

/-- The finite-horizon kernels of the sequence of moves, built by the recursion of
`Kernel.partialTraj` with the environment carried through every step. -/
def finiteSkeletonKernel (dfix : ℕ) (start : Lattice) :
    (k : ℕ) → Kernel (Environment dfix) ((i : Iic k) → Choice)
  | 0 => initialChoiceKernel dfix start
  | k + 1 =>
      (finiteSkeletonKernel dfix start k ⊗ₖ
        (nextChoiceJointKernel dfix start k).map
          (piSingleton (X := fun _ : ℕ => Choice) k)).map
            (IicProdIoc (X := fun _ : ℕ => Choice) k (k + 1))

instance finiteSkeletonKernel_isMarkov (start : Lattice) (k : ℕ) :
    IsMarkovKernel (finiteSkeletonKernel dfix start k) := by
  induction k with
  | zero =>
      rw [finiteSkeletonKernel]
      infer_instance
  | succ k ih =>
      rw [finiteSkeletonKernel]
      let _ := ih
      let _ := Kernel.IsMarkovKernel.map (nextChoiceJointKernel dfix start k)
        (piSingleton (X := fun _ : ℕ => Choice) k).measurable
      exact Kernel.IsMarkovKernel.map _ measurable_IicProdIoc

lemma compProd_nextChoiceJointKernel_apply (start : Lattice) (k : ℕ)
    (K : Kernel (Environment dfix) ((i : Iic k) → Choice)) [IsSFiniteKernel K]
    (ω : Environment dfix) :
    (K ⊗ₖ (nextChoiceJointKernel dfix start k).map
        (piSingleton (X := fun _ : ℕ => Choice) k)) ω =
      K ω ⊗ₘ (nextChoiceKernel ω start k).map (piSingleton (X := fun _ : ℕ => Choice) k) := by
  ext s hs
  rw [Kernel.compProd_apply hs, Measure.compProd_apply hs]
  congr with h
  rw [Kernel.map_apply' (f := (piSingleton (X := fun _ : ℕ => Choice) k))
    (nextChoiceJointKernel dfix start k) (by fun_prop) (ω, h) (hs.preimage (by fun_prop)),
    Kernel.map_apply' (f := (piSingleton (X := fun _ : ℕ => Choice) k))
    (nextChoiceKernel ω start k) (by fun_prop) h (hs.preimage (by fun_prop))]
  rfl

/-- For every fixed environment, the finite kernel is the corresponding marginal of the
quenched law of the sequence of moves. -/
theorem finiteSkeletonKernel_apply (ω : Environment dfix) (start : Lattice) (k : ℕ) :
    finiteSkeletonKernel dfix start k ω = (skeletonLaw ω start).map (frestrictLe k) := by
  induction k with
  | zero =>
      rw [finiteSkeletonKernel, initialChoiceKernel_apply,
        skeletonLaw_map_frestrictLe_zero]
  | succ k ih =>
      rw [finiteSkeletonKernel, Kernel.map_apply _ (by fun_prop),
        compProd_nextChoiceJointKernel_apply, ih, skeletonLaw_map_frestrictLe,
        Measure.compProd_eq_comp_prod]
      rw [Measure.map_comp _ _ (f := IicProdIoc (X := fun _ : ℕ => Choice) k (k + 1))
        measurable_IicProdIoc,
        Measure.comp_assoc]
      conv_rhs => rw [skeletonLaw_map_frestrictLe]
      rw [← Kernel.map_comp, Kernel.partialTraj_succ_of_le
        (X := fun _ : ℕ => Choice) (κ := nextChoiceKernel ω start) (Nat.zero_le k)]

/-- The quenched law of the sequence of moves depends measurably on the environment. -/
lemma measurable_skeletonLaw (start : Lattice) :
    Measurable (fun ω : Environment dfix => skeletonLaw ω start) := by
  apply Measure.measurable_of_measurable_coe
  refine MeasurableSpace.induction_on_inter
    (C := fun t ht => Measurable (fun ω : Environment dfix => skeletonLaw ω start t))
    (s := measurableCylinders (fun _ : ℕ => Choice))
    generateFrom_measurableCylinders.symm
    isPiSystem_measurableCylinders (by simp) (fun t ht => ?cylinder)
    (fun t mt ht => ?compl) (fun f disf mf hf => ?union)
  · obtain ⟨N, S, mS, t_eq⟩ : ∃ N S, MeasurableSet S ∧ t = cylinder (Iic N) S := by
      simpa [measurableCylinders_nat] using ht
    subst t
    have heq (ω : Environment dfix) :
        skeletonLaw ω start (cylinder (Iic N) S) = finiteSkeletonKernel dfix start N ω S := by
      rw [finiteSkeletonKernel_apply, Measure.map_apply (measurable_frestrictLe N) mS]
      rfl
    simp_rw [heq]
    exact Measure.measurable_measure.1 (finiteSkeletonKernel dfix start N).measurable S mS
  · have hprob (ω : Environment dfix) := skeletonLaw_isProbability ω start
    simpa [measure_compl mt (measure_ne_top _ _)] using Measurable.const_sub ht _
  · simpa [measure_iUnion disf mf] using Measurable.tsum hf

/-- The quenched law of the sequence of moves, as a Markov kernel from the environment. -/
def skeletonKernel (dfix : ℕ) (start : Lattice) : Kernel (Environment dfix) (ℕ → Choice) where
  toFun ω := skeletonLaw ω start
  measurable' := measurable_skeletonLaw start

instance (start : Lattice) : IsMarkovKernel (skeletonKernel dfix start) where
  isProbabilityMeasure ω := skeletonLaw_isProbability ω start

@[simp] lemma skeletonKernel_apply (ω : Environment dfix) (start : Lattice) :
    skeletonKernel dfix start ω = skeletonLaw ω start := rfl

/-- The annealed law of the environment and the sequence of moves:
`ℙ(dω) P_ω(dC)`. -/
def annealedSkeletonLaw (dfix : ℕ) (start : Lattice) :
    Measure (Environment dfix × (ℕ → Choice)) :=
  environmentLaw dfix ⊗ₘ skeletonKernel dfix start

instance (start : Lattice) : IsProbabilityMeasure (annealedSkeletonLaw dfix start) := by
  unfold annealedSkeletonLaw
  infer_instance

@[simp] lemma fst_annealedSkeletonLaw (start : Lattice) :
    (annealedSkeletonLaw dfix start).fst = environmentLaw dfix :=
  Measure.fst_compProd (environmentLaw dfix) (skeletonKernel dfix start)

end

end OrientedLines
