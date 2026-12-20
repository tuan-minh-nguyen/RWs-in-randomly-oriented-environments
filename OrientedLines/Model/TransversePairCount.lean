module

public import OrientedLines.Model.OneDirectionScenery
public import OrientedLines.Model.ExponentialClock
import OrientedLines.Model.PathMoments
import Mathlib.Probability.Independence.InfinitePi

/-!
# Averaging the discrete same-line pair count

The two endpoint marks must be axial. The intervening transverse displacement
must return to its initial position. These conditions use disjoint mark indices.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Set
open scoped ENNReal NNReal

namespace OrientedLines

/-- The probability that the first `n` independent transverse marks have
zero accumulated displacement. Axial marks contribute zero. -/
noncomputable def transverseReturn (n : ℕ) : ℝ :=
  (Measure.infinitePi fun _ : ℕ => transverseMarkPMF.toMeasure).real
    {m | ∑ j ∈ Finset.range n, transverseMarkJump (m j) = 0}

private theorem markProbability_none : transverseMarkPMF.toMeasure {none} = 1 / 3 :=
  (PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton none)).trans rfl

theorem transverseMarkJump_axial (m : TransverseMark) :
    transverseMarkJump m 0 = 0 := by
  cases m with
  | none => rfl
  | some c => simp [transverseMarkJump, spatialJump, unitVec, Pi.smul_apply,
      Pi.single_eq_of_ne (Ne.symm c.1.2)]

private theorem markedTransverseState_axial (z : Lattice) (m : ℕ → TransverseMark) (n : ℕ) :
    markedTransverseState z m n 0 = z 0 := by
  simp [markedTransverseState, Finset.sum_apply, Pi.add_apply, transverseMarkJump_axial]

private theorem markedTransverseState_same_line (z : Lattice) (m : ℕ → TransverseMark)
    {k l : ℕ} (hkl : k < l) (hk : m k = none) :
    transverse 0 (markedTransverseState z m k) = transverse 0 (markedTransverseState z m l) ↔
      ∑ j ∈ Finset.range (l - (k + 1)), transverseMarkJump (m (k + 1 + j)) = 0 := by
  have heq : markedTransverseState z m l = markedTransverseState z m k +
      ∑ j ∈ Finset.range (l - (k + 1)), transverseMarkJump (m (k + 1 + j)) := by
    have hn : k + 1 + (l - (k + 1)) = l := by omega
    unfold markedTransverseState
    calc
      _ = z + ∑ j ∈ Finset.range (k + 1 + (l - (k + 1))), transverseMarkJump (m j) := by
        rw [hn]
      _ = _ := by
        rw [Finset.sum_range_add, Finset.sum_range_succ, hk]
        simp only [transverseMarkJump, add_zero, add_assoc]
  have htrans :
      transverse 0 (markedTransverseState z m k) = transverse 0 (markedTransverseState z m l) ↔
        markedTransverseState z m k = markedTransverseState z m l := by
    constructor
    · intro h
      have h' := congrArg Subtype.val h
      funext j
      by_cases hj : j = 0
      · subst j
        rw [markedTransverseState_axial, markedTransverseState_axial]
      · have hh := congrFun h' j
        simpa only [transverse, Function.update_of_ne hj] using hh
    · exact congrArg (transverse 0)
  rw [htrans, heq]
  constructor
  · intro h
    apply add_left_cancel (a := markedTransverseState z m k)
    rw [add_zero]
    exact h.symm
  · intro h
    rw [h, add_zero]

theorem map_mark_shift (k : ℕ) :
    let μ := Measure.infinitePi fun _ : ℕ => transverseMarkPMF.toMeasure
    μ.map (fun m : ℕ → TransverseMark => fun j => m (k + j)) = μ := by
  let P := fun _ : ℕ => transverseMarkPMF.toMeasure
  have hi := (iIndepFun_infinitePi (P := P) (X := fun _ (x : TransverseMark) => x)
    fun _ => measurable_id).precomp (g := fun j : ℕ => k + j) (fun _ _ h => Nat.add_left_cancel h)
  have h := hi.map_fun_eq_infinitePi_map (fun j => measurable_pi_apply (k + j))
  simp only [Measure.infinitePi_map_eval] at h
  exact h

private theorem mark_interval_return_measure (k n : ℕ) :
    (Measure.infinitePi fun _ : ℕ => transverseMarkPMF.toMeasure)
      {m | ∑ j ∈ Finset.range n, transverseMarkJump (m (k + j)) = 0} =
    (Measure.infinitePi fun _ : ℕ => transverseMarkPMF.toMeasure)
      {m | ∑ j ∈ Finset.range n, transverseMarkJump (m j) = 0} := by
  let f := fun m : ℕ → TransverseMark => fun j => m (k + j)
  let S : Set (ℕ → TransverseMark) := {m | ∑ j ∈ Finset.range n, transverseMarkJump (m j) = 0}
  have hS : MeasurableSet S :=
    (Finset.measurable_sum _ fun j _ =>
      (measurable_of_countable transverseMarkJump).comp (measurable_pi_apply j))
      (measurableSet_singleton (0 : Lattice))
  have hf : Measurable f := measurable_pi_lambda _ fun j => measurable_pi_apply (k + j)
  let μ := Measure.infinitePi fun _ : ℕ => transverseMarkPMF.toMeasure
  change μ (f ⁻¹' S) = μ S
  rw [← Measure.map_apply hf hS, map_mark_shift k]

/-- For two ordered distinct jump indices, the same-line axial event has
probability `(1/3)^2` times the intervening return probability. -/
theorem measureReal_axial_same_line (z : Lattice) {k l : ℕ} (hkl : k < l) :
    (Measure.infinitePi fun _ : ℕ => transverseMarkPMF.toMeasure).real
      {m | m k = none ∧ m l = none ∧
        transverse 0 (markedTransverseState z m k) = transverse 0 (markedTransverseState z m l)} =
      (1 / 9) * transverseReturn (l - (k + 1)) := by
  classical
  let μ := Measure.infinitePi fun _ : ℕ => transverseMarkPMF.toMeasure
  let S : Finset ℕ := {k, l}
  let e : ℕ ↪ ℕ := ⟨fun j => k + 1 + j, fun _ _ h => Nat.add_left_cancel h⟩
  let T := (Finset.range (l - (k + 1))).map e
  have hk : k ∈ S := by simp [S]
  have hl : l ∈ S := by simp [S]
  have hT (j : ℕ) (hj : j ∈ T) : k < j ∧ j < l := by
    obtain ⟨a, ha, rfl⟩ := Finset.mem_map.mp hj
    have hh := Finset.mem_range.mp ha
    change k < k + 1 + a ∧ k + 1 + a < l
    omega
  have hd : Disjoint S T := by
    refine Finset.disjoint_left.mpr fun j hj hj' => ?_
    have hj'' := hT j hj'
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hj
    rcases hj with rfl | rfl <;> omega
  let F : (S → TransverseMark) → TransverseMark × TransverseMark :=
    fun a => (a ⟨k, hk⟩, a ⟨l, hl⟩)
  let G : (T → TransverseMark) → Lattice :=
    fun a => ∑ j : T, transverseMarkJump (a j)
  have hm₁ : Measurable (fun a : S → TransverseMark => a ⟨k, hk⟩) :=
    measurable_pi_apply (⟨k, hk⟩ : S)
  have hm₂ : Measurable (fun a : S → TransverseMark => a ⟨l, hl⟩) :=
    measurable_pi_apply (⟨l, hl⟩ : S)
  have hF : Measurable F := hm₁.prodMk hm₂
  have hG : Measurable G := Finset.measurable_sum _ fun j _ =>
    (measurable_of_countable transverseMarkJump).comp (measurable_pi_apply j)
  have hi := iIndepFun_infinitePi
    (P := fun _ : ℕ => transverseMarkPMF.toMeasure) (X := fun _ (x : TransverseMark) => x)
    (fun _ => measurable_id)
  have hind := (hi.indepFun_finset S T hd fun j => measurable_pi_apply j).comp hF hG
  have hind' : IndepFun (fun m : ℕ → TransverseMark => (m k, m l))
      (fun m => ∑ j ∈ Finset.range (l - (k + 1)), transverseMarkJump (m (k + 1 + j))) μ := by
    have hG' : (G ∘ fun (m : ℕ → TransverseMark) (j : T) => m j) =
        (fun m => ∑ j ∈ Finset.range (l - (k + 1)), transverseMarkJump (m (k + 1 + j))) := by
      funext m
      dsimp only [Function.comp_apply, G]
      rw [Finset.sum_coe_sort T (fun j => transverseMarkJump (m j)), Finset.sum_map]
      rfl
    change IndepFun (fun m : ℕ → TransverseMark => (m k, m l))
      (G ∘ fun (m : ℕ → TransverseMark) (j : T) => m j) μ at hind
    rw [hG'] at hind
    exact hind
  let V : Set (ℕ → TransverseMark) :=
    {m | ∑ j ∈ Finset.range (l - (k + 1)), transverseMarkJump (m (k + 1 + j)) = 0}
  let U : Set (ℕ → TransverseMark) := {m | (m k, m l) = (none, none)}
  have heq : {m : ℕ → TransverseMark | m k = none ∧ m l = none ∧
      transverse 0 (markedTransverseState z m k) = transverse 0 (markedTransverseState z m l)} =
      U ∩ V := by
    ext m
    simp only [U, V, Set.mem_inter_iff, mem_ofPred_eq, Prod.mk.injEq]
    exact ⟨fun h => ⟨⟨h.1, h.2.1⟩, (markedTransverseState_same_line z m hkl h.1).mp h.2.2⟩,
      fun h => ⟨h.1.1, h.1.2, (markedTransverseState_same_line z m hkl h.1.1).mpr h.2⟩⟩
  have hUV : μ (U ∩ V) = μ U * μ V :=
    hind'.measure_inter_preimage_eq_mul {(none, none)} {0} (measurableSet_singleton (none, none))
      (measurableSet_singleton (0 : Lattice))
  have hU : μ U = (1 / 3) * (1 / 3) := by
    have hh := Measure.infinitePi_map_eval_prod (P := fun _ : ℕ => transverseMarkPMF.toMeasure)
      (ne_of_lt hkl)
    have hm : Measurable (fun m : ℕ → TransverseMark => (m k, m l)) :=
      (measurable_pi_apply k).prodMk (measurable_pi_apply l)
    change μ ((fun m : ℕ → TransverseMark => (m k, m l)) ⁻¹' {(none, none)}) = _
    rw [← Measure.map_apply hm (measurableSet_singleton _), hh,
      ← singleton_prod_singleton, Measure.prod_prod, markProbability_none]
  have hV := mark_interval_return_measure (k + 1) (l - (k + 1))
  change μ.real _ = _
  rw [heq, measureReal_def, hUV, hU, show μ V = _ from hV, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]
  change (1 / 3 : ℝ) * (1 / 3) * transverseReturn (l - (k + 1)) = _
  ring

private theorem measurable_same_line_pair (z : Lattice) (k l : ℕ) :
    MeasurableSet {m : ℕ → TransverseMark | m k = none ∧ m l = none ∧
      transverse 0 (markedTransverseState z m k) = transverse 0 (markedTransverseState z m l)} := by
  have hm (n : ℕ) : Measurable (fun m : ℕ → TransverseMark =>
      transverse 0 (markedTransverseState z m n)) := by
    have hs : Measurable (fun m : ℕ → TransverseMark => markedTransverseState z m n) := by
      unfold markedTransverseState
      exact measurable_const.add (Finset.measurable_sum _ fun j _ =>
        (measurable_of_countable transverseMarkJump).comp (measurable_pi_apply j))
    exact (measurable_of_countable (transverse 0)).comp hs
  exact ((measurable_pi_apply k) (measurableSet_singleton (none : TransverseMark))).inter
    (((measurable_pi_apply l) (measurableSet_singleton (none : TransverseMark))).inter
      (measurableSet_eq_fun (hm k) (hm l)))

/-- The integrand of the annealed second moment after averaging the scenery.
The starting position is part of the definition, not an assumption on the mark law. -/
def markedPairCount (z : Lattice) (m : ℕ → TransverseMark) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
    if m k = none ∧ m l = none ∧
      transverse 0 (markedTransverseState z m k) = transverse 0 (markedTransverseState z m l)
    then 1 else 0

theorem measurable_markedPairCount (z : Lattice) (n : ℕ) :
    Measurable (fun m => markedPairCount z m n) := by
  classical
  unfold markedPairCount
  exact Finset.measurable_sum _ fun k _ => Finset.measurable_sum _ fun l _ =>
    Measurable.ite (measurable_same_line_pair z k l) measurable_const measurable_const

theorem markedPairCount_bounds (z : Lattice) (m : ℕ → TransverseMark) (n : ℕ) :
    0 ≤ markedPairCount z m n ∧ markedPairCount z m n ≤ (n : ℝ) ^ 2 := by
  classical
  constructor
  · exact Finset.sum_nonneg fun k _ => Finset.sum_nonneg fun l _ => by split <;> norm_num
  · unfold markedPairCount
    calc
      _ ≤ ∑ _k ∈ Finset.range n, ∑ _l ∈ Finset.range n, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ => Finset.sum_le_sum fun l _ => by split <;> norm_num
      _ = _ := by simp [pow_two, nsmul_eq_mul]

/-- The expected same-line pair count at a deterministic number of jumps. -/
theorem integral_markedPairCount (z : Lattice) (n : ℕ) :
    (∫ m, markedPairCount z m n ∂(Measure.infinitePi fun _ : ℕ => transverseMarkPMF.toMeasure)) =
      ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
        if k = l then (1 / 3 : ℝ) else
          (1 / 9 : ℝ) * transverseReturn (max k l - (min k l + 1)) := by
  classical
  let μ := Measure.infinitePi fun _ : ℕ => transverseMarkPMF.toMeasure
  let V := fun k l => {m : ℕ → TransverseMark | m k = none ∧ m l = none ∧
      transverse 0 (markedTransverseState z m k) = transverse 0 (markedTransverseState z m l)}
  have hi (k l : ℕ) : Integrable ((V k l).indicator (fun _ => (1 : ℝ))) μ :=
    (integrable_const _).indicator (measurable_same_line_pair z k l)
  change (∫ m, markedPairCount z m n ∂μ) = _
  have hcount (m : ℕ → TransverseMark) : markedPairCount z m n =
      ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, (V k l).indicator (fun _ => (1 : ℝ)) m := by
    simp only [markedPairCount, Set.indicator, V, mem_ofPred_eq]
  simp_rw [hcount]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi k l]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_finsetSum _ fun l _ => hi k l]
  apply Finset.sum_congr rfl
  intro l _
  change (∫ m, (V k l).indicator (1 : (ℕ → TransverseMark) → ℝ) m ∂μ) = _
  rw [integral_indicator_one (measurable_same_line_pair z k l)]
  change μ.real (V k l) = _
  rcases lt_trichotomy k l with h | rfl | h
  · rw [if_neg h.ne, max_eq_right h.le, min_eq_left h.le]
    exact measureReal_axial_same_line z h
  · rw [if_pos rfl]
    have hV : V k k = (fun m : ℕ → TransverseMark => m k) ⁻¹' {none} := by
      ext m
      simp [V]
    rw [hV, measureReal_def, ← Measure.map_apply (measurable_pi_apply k)
      (measurableSet_singleton (none : TransverseMark))]
    change (Measure.map (fun m => m k) (Measure.infinitePi
      fun _ : ℕ => transverseMarkPMF.toMeasure) {none}).toReal = _
    rw [Measure.infinitePi_map_eval, markProbability_none, ENNReal.toReal_div,
      ENNReal.toReal_one, ENNReal.toReal_ofNat]
  · rw [if_neg h.ne', max_eq_left h.le, min_eq_right h.le]
    have heq : V k l = V l k := by
      ext m
      simp only [V, mem_ofPred_eq]
      constructor <;> rintro ⟨hk, hl, he⟩ <;> exact ⟨hl, hk, he.symm⟩
    rw [heq]
    exact measureReal_axial_same_line z h

/-- The exact annealed axial second moment is a Poisson mixture of the
deterministic-count formula. The return probabilities here refer to the
lazy transverse walk at the original rate-three marks. -/
theorem integral_sq_axial_eq_poisson_sum {t : ℝ} (ht : 0 ≤ t) :
    (∫ p : Environment 1 × WalkSpace,
      (continuousPath 0 p.2 t 0 : ℝ) ^ 2 ∂annealedLaw 1 0) =
      ∑' n : ℕ, (Real.exp (-(3 * t)) * (3 * t) ^ n / (n.factorial : ℝ)) *
        (∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
          if k = l then (1 / 3 : ℝ) else
            (1 / 9 : ℝ) * transverseReturn (max k l - (min k l + 1))) := by
  classical
  let μ := Measure.infinitePi fun _ : ℕ => transverseMarkPMF.toMeasure
  let N (g : ClockSpace) := (realizedJumpClock g).count t
  let F := fun p : ClockSpace × (ℕ → TransverseMark) => markedPairCount 0 p.2 (N p.1)
  have hNm : Measurable N := measurable_count t
  have hNi : Integrable (fun g => (N g : ℝ) ^ 2) gapLaw :=
    (memLp_two_of_lintegral_sq N hNm (lintegral_count_sq_lt_top ht)).integrable_sq
  have hFm : Measurable F := by
    have h : Measurable (fun p : (ℕ → TransverseMark) × ℕ => markedPairCount 0 p.1 p.2) :=
      measurable_from_prod_countable_left (measurable_markedPairCount 0)
    exact h.comp (measurable_snd.prodMk (hNm.comp measurable_fst))
  have hFi : Integrable F (gapLaw.prod μ) := by
    refine (hNi.comp_fst μ).mono' hFm.aestronglyMeasurable
      (Filter.Eventually.of_forall fun p => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (markedPairCount_bounds 0 p.2 (N p.1)).1]
    exact (markedPairCount_bounds 0 p.2 (N p.1)).2
  rw [integral_sq_axial_eq_marked_pair_count ht]
  change (∫ p, F p ∂gapLaw.prod μ) = _
  rw [integral_prod F hFi]
  let b : ℕ → ℝ := fun n => ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
    if k = l then 1 / 3 else (1 / 9) * transverseReturn (max k l - (min k l + 1))
  have hm : Measurable b := measurable_of_countable _
  have heq : (∫ g, ∫ m, F (g, m) ∂μ ∂gapLaw) = ∫ g, b (N g) ∂gapLaw := by
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun g => integral_markedPairCount 0 (N g)
  change (∫ g, ∫ m, F (g, m) ∂μ ∂gapLaw) = _
  rw [heq, ← integral_map hNm.aemeasurable hm.aestronglyMeasurable]
  let r : ℝ≥0 := ⟨3 * t, by positivity⟩
  have hmap : gapLaw.map N = poissonMeasure r := map_count_eq_poisson ht
  rw [hmap]
  exact integral_poissonMeasure r b

end OrientedLines
