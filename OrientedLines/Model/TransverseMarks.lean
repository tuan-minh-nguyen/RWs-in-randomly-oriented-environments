module

public import OrientedLines.Model.JumpChainStep
public import OrientedLines.Model.PathMeasurability
public import Mathlib.Probability.ProductMeasure
import Mathlib.Probability.Kernel.Composition.MeasureCompProd

/-!
# Independent transverse marks in the one-direction model

An axial jump is recorded without its sign. A transverse jump retains its signed
direction. The resulting discrete marks have a law independent of the environment
and the current position.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Set Preorder
open scoped ENNReal

namespace OrientedLines

/-- A transverse mark is a signed free-axis jump, or an axial jump with its sign forgotten. -/
abbrev TransverseMark := Option ({i : Axis // i ≠ 0} × Bool)

instance : MeasurableSpace TransverseMark := ⊤

instance : MeasurableSingletonClass TransverseMark := ⟨fun _ => trivial⟩

/-- Forget the sign of the axial jump, but not which steps are axial. -/
def transverseMark (c : Choice) : TransverseMark :=
  if h : c.1 = 0 then none else some (⟨c.1, h⟩, c.2)

@[simp] theorem transverseMark_none_iff (c : Choice) :
    transverseMark c = none ↔ c.1 = 0 := by
  unfold transverseMark
  split <;> simp_all

private theorem transverseMark_preimage_some (c : {i : Axis // i ≠ 0} × Bool) :
    transverseMark ⁻¹' {some c} = {(c.1.1, c.2)} := by
  ext b
  rcases b with ⟨j, s⟩
  simp only [Set.mem_preimage, mem_singleton_iff, transverseMark]
  split
  · rename_i h
    simp only [reduceCtorEq, Prod.mk.injEq, false_iff]
    exact fun hn => c.1.2 (hn.1.symm.trans h)
  · rcases c with ⟨⟨j', hj'⟩, s'⟩
    simp only [Option.some.injEq, Prod.mk.injEq, Subtype.mk.injEq]

/-- The axial mark has probability `1/3`; each of the four transverse marks has probability
`1/6`. -/
noncomputable def transverseMarkPMF : PMF TransverseMark := by
  classical
  refine PMF.ofFintype (fun m => m.elim (1 / 3) fun _ => 1 / 6) ?_
  rw [Fintype.sum_option]
  have hj : Fintype.card {j : Axis // j ≠ 0} = 2 := by
    change Fintype.card {j : Axis // ¬ j = 0} = 2
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
    decide
  simp only [Option.elim, Finset.sum_const, Finset.card_univ, Fintype.card_prod, hj,
    Fintype.card_bool]
  norm_num [nsmul_eq_mul]
  have h3 : ENNReal.ofReal ((3 : ℝ)⁻¹) = (3 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  have h6 : ENNReal.ofReal ((6 : ℝ)⁻¹) = (6 : ℝ≥0∞)⁻¹ := by
    rw [ENNReal.ofReal_inv_of_pos (by norm_num)]
    norm_num
  rw [← h3, ← h6, ← show ENNReal.ofReal 4 = (4 : ℝ≥0∞) by norm_num,
    ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num


/-- Pushing the one-step transition through the mark map removes its dependence
on the position and the environment. -/
theorem map_choicePMF_transverseMark (ω : Environment 1) (z : Lattice) :
    Measure.map transverseMark (choicePMF ω z).toMeasure = transverseMarkPMF.toMeasure := by
  classical
  apply Measure.ext_of_singleton
  intro m
  rw [Measure.map_apply (measurable_of_countable transverseMark) (measurableSet_singleton m),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton m)]
  cases m with
  | none =>
      have hpre : transverseMark ⁻¹' {none} =
          ({((0 : Axis), false)} : Set Choice) ∪ {((0 : Axis), true)} := by
        ext c
        rcases c with ⟨j, s⟩
        cases s <;> simp [transverseMark_none_iff]
      rw [hpre, measure_union (by simp) (measurableSet_singleton _)]
      simp only [PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        choicePMF_apply, transverseMarkPMF, PMF.ofFintype_apply, Option.elim]
      rw [← ENNReal.ofReal_add (div_nonneg (jumpRate_nonneg ω z _) (by norm_num))
        (div_nonneg (jumpRate_nonneg ω z _) (by norm_num))]
      rw [show (jumpRate ω z (0, false) / 3 + jumpRate ω z (0, true) / 3) = 1 / 3 by
        simp [jumpRate, sgn]
        ring]
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num
  | some c =>
      rw [transverseMark_preimage_some,
        PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _), choicePMF_apply]
      have hj : ¬ (c.1.1 : ℕ) < 1 := by
        intro h
        apply c.1.2
        apply Fin.ext
        omega
      simp only [jumpRate, drift, dif_neg hj, Int.cast_zero, mul_zero, add_zero]
      change ENNReal.ofReal ((1 : ℝ) / 2 / 3) = 1 / 6
      rw [show (1 : ℝ) / 2 / 3 = 1 / 6 by norm_num,
        ENNReal.ofReal_div_of_pos (by norm_num)]
      norm_num

private theorem measurable_transverseMark : Measurable transverseMark :=
  measurable_of_countable _

private theorem markPrefix_product (ω : Environment 1) (z : Lattice)
    (A : ℕ → Set TransverseMark) (hA : ∀ n, MeasurableSet (A n)) (n : ℕ) :
    skeletonLaw ω z {C | ∀ j < n, transverseMark (C j) ∈ A j} =
      ∏ j ∈ Finset.range n, transverseMarkPMF.toMeasure (A j) := by
  classical
  induction n with
  | zero =>
      simp
  | succ n ih =>
      rw [Finset.prod_range_succ, ← ih]
      cases n with
      | zero =>
          have heq : {C : ℕ → Choice | ∀ j < 1, transverseMark (C j) ∈ A j} =
              (fun C => C 0) ⁻¹' (transverseMark ⁻¹' A 0) := by
            ext C
            simp
          rw [heq, ← Measure.map_apply (measurable_pi_apply 0) (measurable_transverseMark (hA 0)),
            skeletonLaw_map_zero, ← Measure.map_apply measurable_transverseMark (hA 0),
            map_choicePMF_transverseMark]
          simp
      | succ k =>
          let P : Set ((j : Finset.Iic k) → Choice) :=
            {C | ∀ j : Finset.Iic k, transverseMark (C j) ∈ A j}
          let S : Set Choice := transverseMark ⁻¹' A (k + 1)
          have hP : MeasurableSet P := by
            have heq : P = ⋂ j : Finset.Iic k, (fun C : (j : Finset.Iic k) → Choice => C j) ⁻¹'
                (transverseMark ⁻¹' A j) := by
              ext x
              simp [P]
            rw [heq]
            exact MeasurableSet.iInter fun j =>
              (measurable_pi_apply j) (measurable_transverseMark (hA j))
          have hS : MeasurableSet S := measurable_transverseMark (hA (k + 1))
          have hprefix : (frestrictLe k : (ℕ → Choice) → _) ⁻¹' P =
              {C | ∀ j < k + 1, transverseMark (C j) ∈ A j} := by
            ext C
            change (∀ j : Finset.Iic k, transverseMark (C j) ∈ A j) ↔
              ∀ j < k + 1, transverseMark (C j) ∈ A j
            exact ⟨fun h j hj => h ⟨j, Finset.mem_Iic.mpr (Nat.lt_succ_iff.mp hj)⟩,
              fun h j => h j (Nat.lt_succ_iff.mpr (Finset.mem_Iic.mp j.2))⟩
          have hsuccessor : {C : ℕ → Choice | ∀ j < k + 1 + 1, transverseMark (C j) ∈ A j} =
              (fun C => (frestrictLe k C, C (k + 1))) ⁻¹' (P ×ˢ S) := by
            ext C
            change (∀ j < k + 1 + 1, transverseMark (C j) ∈ A j) ↔
              C ∈ (frestrictLe k : (ℕ → Choice) → _) ⁻¹' P ∧
                transverseMark (C (k + 1)) ∈ A (k + 1)
            rw [hprefix]
            constructor
            · intro h
              exact ⟨fun j hj => h j (by omega), h _ (by omega)⟩
            · rintro ⟨hlo, hlast⟩ j hj
              rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hj' | hj'
              · exact hlo j hj'
              · simpa only [hj'] using hlast
          have hkernel (p : (j : Finset.Iic k) → Choice) :
              nextChoiceKernel ω z k p S = transverseMarkPMF.toMeasure (A (k + 1)) := by
            rw [nextChoiceKernel_apply]
            change (choicePMF ω (prefixState z p)).toMeasure (transverseMark ⁻¹' A (k + 1)) = _
            rw [← Measure.map_apply measurable_transverseMark (hA (k + 1)),
              map_choicePMF_transverseMark]
          rw [hsuccessor, ← Measure.map_apply
            ((measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1))) (hP.prod hS),
            skeleton_step, Measure.compProd_apply_prod hP hS]
          simp_rw [hkernel]
          rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter,
            Measure.map_apply (measurable_frestrictLe k) hP, hprefix, mul_comm]

/-- Under every fixed environment, the complete transverse mark sequence has
the same independent product law, even though the original choices are not independent. -/
theorem map_skeletonLaw_transverseMark (ω : Environment 1) (z : Lattice) :
    Measure.map (fun C : ℕ → Choice => fun n => transverseMark (C n)) (skeletonLaw ω z) =
      Measure.infinitePi (fun _ : ℕ => transverseMarkPMF.toMeasure) := by
  classical
  apply Measure.eq_infinitePi
  intro s A hA
  let n := s.sup id + 1
  have hs : s ⊆ Finset.range n := by
    intro j hj
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)
  let A' := fun j => if j ∈ s then A j else Set.univ
  have hA' (j : ℕ) : MeasurableSet (A' j) := by
    dsimp only [A']
    split
    · exact hA j
    · exact MeasurableSet.univ
  have hm : Measurable (fun C : ℕ → Choice => fun j => transverseMark (C j)) :=
    measurable_pi_lambda _ fun j => measurable_transverseMark.comp (measurable_pi_apply j)
  have heq : (fun C : ℕ → Choice => fun j => transverseMark (C j)) ⁻¹' Set.pi s A =
      {C | ∀ j < n, transverseMark (C j) ∈ A' j} := by
    ext C
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, mem_ofPred_eq]
    constructor
    · intro h j hj
      by_cases hj' : j ∈ s
      · simpa [A', hj'] using h j hj'
      · simp [A', hj']
    · intro h j hj
      simpa [A', hj] using h j (Finset.mem_range.mp (hs hj))
  rw [Measure.map_apply hm (MeasurableSet.pi s.countable_toSet fun j _ => hA j), heq,
    markPrefix_product ω z A' hA']
  calc
    _ = ∏ j ∈ s, transverseMarkPMF.toMeasure (A' j) := by
      symm
      refine Finset.prod_subset hs fun j _ hj => ?_
      simp [A', hj]
    _ = _ := Finset.prod_congr rfl fun j hj => by simp [A', hj]

private theorem measurable_markSequence :
    Measurable (fun C : ℕ → Choice => fun n => transverseMark (C n)) :=
  measurable_pi_lambda _ fun j => measurable_transverseMark.comp (measurable_pi_apply j)

/-- The retained marks and the rate-three gaps have product law under each
quenched law. -/
theorem map_quenchedLaw_transverseMarks (ω : Environment 1) (z : Lattice) :
    Measure.map (fun w : WalkSpace => (w.1, fun n => transverseMark (w.2 n)))
      (quenchedLaw ω z) =
    gapLaw.prod (Measure.infinitePi fun _ : ℕ => transverseMarkPMF.toMeasure) := by
  unfold quenchedLaw
  change Measure.map (Prod.map id (fun C : ℕ → Choice => fun n => transverseMark (C n))) _ = _
  rw [← Measure.map_prod_map _ _ measurable_id measurable_markSequence, Measure.map_id,
    map_skeletonLaw_transverseMark]

/-- The scenery, gaps and retained marks are independent under the annealed law
in the one-direction model. -/
theorem map_annealedLaw_transverseMarks (z : Lattice) :
    Measure.map (fun p : Environment 1 × WalkSpace =>
      (p.1, p.2.1, fun n => transverseMark (p.2.2 n))) (annealedLaw 1 z) =
    (environmentLaw 1).prod (gapLaw.prod
      (Measure.infinitePi fun _ : ℕ => transverseMarkPMF.toMeasure)) := by
  let f := fun w : WalkSpace => (w.1, fun n => transverseMark (w.2 n))
  have hf : Measurable f := measurable_fst.prodMk (measurable_markSequence.comp measurable_snd)
  change Measure.map (Prod.map id f) _ = _
  apply Measure.ext_prod
  intro S U hS hU
  rw [Measure.map_apply (measurable_id.prodMap hf) (hS.prod hU)]
  change annealedLaw 1 z (S ×ˢ (f ⁻¹' U)) = _
  rw [annealedLaw, Measure.compProd_apply_prod hS (hf hU), Measure.prod_prod]
  have hker (ω : Environment 1) :
      quenchedKernel 1 z ω (f ⁻¹' U) =
        (gapLaw.prod (Measure.infinitePi fun _ : ℕ => transverseMarkPMF.toMeasure)) U := by
    rw [quenchedKernel_apply, ← Measure.map_apply hf hU, map_quenchedLaw_transverseMarks]
  simp_rw [hker]
  rw [lintegral_const, Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, mul_comm]

/-- The displacement of a transverse mark, zero for an axial jump. -/
def transverseMarkJump : TransverseMark → Lattice
  | none => 0
  | some c => spatialJump (c.1.1, c.2)

theorem transverseMarkJump_apply_of_ne (c : Choice) (j : Axis) (hj : j ≠ 0) :
    transverseMarkJump (transverseMark c) j = spatialJump c j := by
  unfold transverseMark
  split
  · rename_i h
    simp [transverseMarkJump, spatialJump, unitVec, h, Pi.single_eq_of_ne hj]
  · rfl

/-- Each free coordinate of the walk can be read from only the gaps and the
retained marks. This identification includes the convention for the clock on
its exceptional null set. -/
theorem continuousPath_eq_sum_transverseMarks (z : Lattice) (w : WalkSpace)
    (t : ℝ) (j : Axis) (hj : j ≠ 0) :
    continuousPath z w t j = z j +
      ∑ n ∈ Finset.range ((realizedJumpClock w.1).count t),
        transverseMarkJump (transverseMark (w.2 n)) j := by
  rw [continuousPath, walkState, Pi.add_apply, Finset.sum_apply]
  simp only [transverseMarkJump_apply_of_ne _ j hj]

end OrientedLines
