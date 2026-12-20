module

public import OrientedLines.Model.TransverseMarks
import OrientedLines.Model.DriftCovariance
import OrientedLines.Model.PathMoments

/-!
# The one-direction walk as a sampled scenery sum

The longitudinal displacement is read from the environment and the independent
transverse marks. The equality here precedes any change of clock representation.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Set Preorder
open scoped ENNReal

namespace OrientedLines

private theorem ae_jumpRate_pos_choicePMF {dfix : ℕ} (ω : Environment dfix) (x : Lattice) :
    ∀ᵐ c ∂(choicePMF ω x).toMeasure, 0 < jumpRate ω x c := by
  apply ae_iff.mpr
  rw [PMF.toMeasure_apply_fintype]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases hc : 0 < jumpRate ω x c
  · exact indicator_of_notMem (show c ∉ {b : Choice | ¬ 0 < jumpRate ω x b}
      from fun h => h hc) _
  · rw [indicator_of_mem (show c ∈ {b : Choice | ¬ 0 < jumpRate ω x b} from hc),
      choicePMF_apply, le_antisymm (le_of_not_gt hc) (jumpRate_nonneg ω x c)]
    simp

/-- Every move of the quenched skeleton has positive rate at its departure vertex. -/
theorem ae_skeleton_jumpRate_pos {dfix : ℕ} (ω : Environment dfix) (z : Lattice) :
    ∀ᵐ C ∂skeletonLaw ω z, ∀ n, 0 < jumpRate ω (walkState z C n) (C n) := by
  rw [ae_all_iff]
  intro n
  cases n with
  | zero =>
      simp only [walkState_zero]
      have hs : MeasurableSet {c : Choice | 0 < jumpRate ω z c} :=
        (Set.to_countable _).measurableSet
      apply (ae_map_iff (f := fun C : ℕ → Choice => C 0)
        (measurable_pi_apply 0).aemeasurable hs).mp
      rw [skeletonLaw_map_zero]
      exact ae_jumpRate_pos_choicePMF ω z
  | succ k =>
      have hm : Measurable (fun C : ℕ → Choice => (frestrictLe k C, C (k + 1))) :=
        (measurable_frestrictLe k).prodMk (measurable_pi_apply (k + 1))
      have hs : MeasurableSet {p : ((j : Finset.Iic k) → Choice) × Choice |
          0 < jumpRate ω (prefixState z p.1) p.2} := (Set.to_countable _).measurableSet
      simp only [← prefixState_frestrictLe z _ k]
      rw [← ae_map_iff hm.aemeasurable hs, skeleton_step, Measure.ae_compProd_iff hs]
      exact Filter.Eventually.of_forall fun p => ae_jumpRate_pos_choicePMF ω (prefixState z p)

/-- All positive-rate axial choices have the prescribed scenery sign. -/
private theorem choice_sign_eq_drift (ω : Environment 1) (x : Lattice) (c : Choice)
    (hc : c.1 = 0) (hp : 0 < jumpRate ω x c) :
    sgn c.2 = drift ω x 0 := by
  have haxis : ((0 : Axis) : ℕ) < 1 := by decide
  have hsign : drift ω x 0 = sgn (ω ⟨0, haxis⟩ (transverse 0 x)) := by
    simp only [drift, dif_pos haxis]
  have hr : 0 < (1 + (sgn c.2 : ℝ) *
      (sgn (ω ⟨0, haxis⟩ (transverse 0 x)) : ℝ)) / 2 := by
    simpa only [jumpRate, hc, hsign] using hp
  rw [hsign]
  rcases sgn_eq_one_or c.2 with h | h <;>
    rcases sgn_eq_one_or (ω ⟨0, haxis⟩ (transverse 0 x)) with h' | h' <;>
    simp [h, h'] at hr ⊢

/-- The position read from the transverse marks before step `k`. Its axial
entry is irrelevant when used to read the scenery. -/
def markedTransverseState (z : Lattice) (m : ℕ → TransverseMark) (k : ℕ) : Lattice :=
  z + ∑ n ∈ Finset.range k, transverseMarkJump (m n)

private theorem transverse_markedState_eq (z : Lattice) (C : ℕ → Choice) (n : ℕ) :
    transverse 0 (markedTransverseState z (fun k => transverseMark (C k)) n) =
      transverse 0 (walkState z C n) := by
  apply Subtype.ext
  funext j
  by_cases hj : j = 0
  · subst j
    simp [transverse]
  · simp only [transverse, Function.update_of_ne hj, markedTransverseState, walkState,
      Pi.add_apply, Finset.sum_apply]
    congr 1
    exact Finset.sum_congr rfl fun k _ => transverseMarkJump_apply_of_ne (C k) j hj

/-- The longitudinal displacement from step zero to step `n` is a sum of
scenery values at the axial marks. -/
theorem walkState_axial_eq_scenerySum (ω : Environment 1) (z : Lattice) (C : ℕ → Choice)
    (hC : ∀ k, 0 < jumpRate ω (walkState z C k) (C k)) (n : ℕ) :
    walkState z C n 0 = z 0 +
      ∑ k ∈ Finset.range n, if transverseMark (C k) = none then
        drift ω (markedTransverseState z (fun j => transverseMark (C j)) k) 0 else 0 := by
  rw [walkState, Pi.add_apply, Finset.sum_apply]
  congr 1
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : (C k).1 = 0
  · rw [if_pos ((transverseMark_none_iff _).mpr hk)]
    have h := choice_sign_eq_drift ω (walkState z C k) (C k) hk (hC k)
    simp only [spatialJump, Pi.smul_apply, hk, unitVec, Pi.single_eq_same, smul_eq_mul, mul_one]
    rw [h]
    have haxis : ((0 : Axis) : ℕ) < 1 := by decide
    simp only [drift, dif_pos haxis, transverse_markedState_eq]
  · rw [if_neg (fun h => hk ((transverseMark_none_iff _).mp h))]
    simp [spatialJump, Pi.smul_apply, unitVec, Pi.single_eq_of_ne (Ne.symm hk)]

/-- Almost surely under each quenched law, the continuous-time longitudinal
displacement is the same scenery sum stopped at the clock count. -/
theorem ae_continuousPath_axial_eq_scenerySum (ω : Environment 1) (z : Lattice) :
    ∀ᵐ w ∂quenchedLaw ω z, ∀ t : ℝ,
      continuousPath z w t 0 = z 0 +
        ∑ k ∈ Finset.range ((realizedJumpClock w.1).count t),
          if transverseMark (w.2 k) = none then
            drift ω (markedTransverseState z (fun j => transverseMark (w.2 j)) k) 0 else 0 := by
  have h : ∀ᵐ w : WalkSpace ∂quenchedLaw ω z,
      ∀ k, 0 < jumpRate ω (walkState z w.2 k) (w.2 k) := by
    unfold quenchedLaw
    let S : Set (ℕ → Choice) := {C | ∀ k, 0 < jumpRate ω (walkState z C k) (C k)}
    have hS : MeasurableSet S := by
      have hset : S = ⋂ k : ℕ, (fun C : ℕ → Choice => (walkState z C k, C k)) ⁻¹'
          {p | 0 < jumpRate ω p.1 p.2} := by ext; simp [S]
      rw [hset]
      exact MeasurableSet.iInter fun k => ((measurable_walkState z k).prodMk
        (measurable_pi_apply k)) ((Set.to_countable _).measurableSet)
    apply (ae_map_iff measurable_snd.aemeasurable hS).mp
    rw [Measure.map_snd_prod, measure_univ, one_smul]
    exact ae_skeleton_jumpRate_pos ω z
  filter_upwards [h] with w hw t
  exact walkState_axial_eq_scenerySum ω z w.2 hw _

private theorem integral_drift_mul_same_axis (x y : Lattice) :
    (∫ ω : Environment 1, (drift ω x 0 : ℝ) * (drift ω y 0 : ℝ) ∂environmentLaw 1) =
      if transverse 0 x = transverse 0 y then 1 else 0 := by
  classical
  have haxis : ((0 : Axis) : ℕ) < 1 := by decide
  let i : OrientedAxis 1 := ⟨0, haxis⟩
  simp_rw [drift_eq_sgn haxis]
  change (∫ ω : Environment 1, (sgn (ω i (transverse 0 x)) : ℝ) *
    (sgn (ω i (transverse 0 y)) : ℝ) ∂environmentLaw 1) = _
  by_cases h : transverse 0 x = transverse 0 y
  · rw [if_pos h, h]
    have heq : ∀ ω : Environment 1,
        (sgn (ω i (transverse 0 y)) : ℝ) * (sgn (ω i (transverse 0 y)) : ℝ) = 1 := by
      intro ω
      rcases sgn_eq_one_or (ω i (transverse 0 y)) with hh | hh <;> simp [hh]
    rw [integral_congr_ae (Filter.Eventually.of_forall heq)]
    simp
  · rw [if_neg h]
    have hd := indepFun_coord_of_ne_line i h
    have hi : IndepFun (fun ω : Environment 1 => (sgn (ω i (transverse 0 x)) : ℝ))
        (fun ω => (sgn (ω i (transverse 0 y)) : ℝ)) (environmentLaw 1) :=
      hd.comp measurable_sgn_real measurable_sgn_real
    rw [hi.integral_fun_mul_eq_mul_integral
      ((measurable_sgn_real.comp ((measurable_pi_apply _).comp
        (measurable_pi_apply i))).aestronglyMeasurable)
      ((measurable_sgn_real.comp ((measurable_pi_apply _).comp
        (measurable_pi_apply i))).aestronglyMeasurable),
      integral_sgn_eval, zero_mul]

/-- Averaging a fixed marked path over the independent scenery gives its exact
second moment: count ordered pairs of axial jumps on the same line. -/
theorem integral_sq_scenerySum (z : Lattice) (m : ℕ → TransverseMark) (n : ℕ) :
    (∫ ω : Environment 1,
      (∑ k ∈ Finset.range n,
        if m k = none then (drift ω (markedTransverseState z m k) 0 : ℝ) else 0) ^ 2
          ∂environmentLaw 1) =
      ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
        if m k = none ∧ m l = none ∧
          transverse 0 (markedTransverseState z m k) =
            transverse 0 (markedTransverseState z m l) then 1 else 0 := by
  classical
  let f := fun k (ω : Environment 1) =>
    if m k = none then (drift ω (markedTransverseState z m k) 0 : ℝ) else 0
  have hfm (k : ℕ) : Measurable (f k) := by
    by_cases hk : m k = none
    · have h : Measurable (fun ω : Environment 1 =>
          (drift ω (markedTransverseState z m k) 0 : ℝ)) :=
        Int.cast_continuous.measurable.comp (measurable_drift (markedTransverseState z m k) 0)
      simpa only [f, hk, if_true] using h
    · simp [f, hk]
  have hfb (k : ℕ) (ω : Environment 1) : ‖f k ω‖ ≤ 1 := by
    have h := drift_eq ω (markedTransverseState z m k) 0
    rcases h with h | h | h <;> by_cases hk : m k = none <;> simp [f, hk, h]
  have hi (k l : ℕ) : Integrable (fun ω => f k ω * f l ω) (environmentLaw 1) := by
    refine (integrable_const (1 : ℝ)).mono' ((hfm k).mul (hfm l)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [norm_mul]
    exact mul_le_one₀ (hfb k ω) (norm_nonneg _) (hfb l ω)
  change (∫ ω, (∑ k ∈ Finset.range n, f k ω) ^ 2 ∂environmentLaw 1) = _
  simp_rw [pow_two, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hi k l]
  apply Finset.sum_congr rfl
  intro k _
  rw [integral_finsetSum _ fun l _ => hi k l]
  apply Finset.sum_congr rfl
  intro l _
  by_cases hk : m k = none <;> by_cases hl : m l = none <;>
    simp [f, hk, hl, integral_drift_mul_same_axis]

/-- Positive-rate moves also hold jointly under the annealed law. -/
theorem ae_annealed_skeleton_jumpRate_pos {dfix : ℕ} (z : Lattice) :
    ∀ᵐ p ∂annealedLaw dfix z,
      ∀ k, 0 < jumpRate p.1 (walkState z p.2.2 k) (p.2.2 k) := by
  have hm (k : ℕ) : Measurable (fun p : Environment dfix × WalkSpace =>
      jumpRate p.1 (walkState z p.2.2 k) (p.2.2 k)) := by
    have h : Measurable (fun v : Environment dfix × (Lattice × Choice) =>
        jumpRate v.1 v.2.1 v.2.2) :=
      measurable_from_prod_countable_left fun v => measurable_jumpRate v.1 v.2
    have hC : Measurable (fun p : Environment dfix × WalkSpace => p.2.2) :=
      measurable_snd.comp measurable_snd
    have hW : Measurable (fun p : Environment dfix × WalkSpace => walkState z p.2.2 k) :=
      (measurable_walkState z k).comp hC
    have hK : Measurable (fun p : Environment dfix × WalkSpace => p.2.2 k) :=
      (measurable_pi_apply k).comp hC
    have hP : Measurable (fun p : Environment dfix × WalkSpace =>
        (p.1, (walkState z p.2.2 k, p.2.2 k))) := measurable_fst.prodMk (hW.prodMk hK)
    rw [show (fun p : Environment dfix × WalkSpace =>
          jumpRate p.1 (walkState z p.2.2 k) (p.2.2 k)) =
        (fun v : Environment dfix × (Lattice × Choice) => jumpRate v.1 v.2.1 v.2.2) ∘
          (fun p : Environment dfix × WalkSpace => (p.1, (walkState z p.2.2 k, p.2.2 k)))
          from rfl]
    exact h.comp hP
  have hset : {p : Environment dfix × WalkSpace |
      ∀ k, 0 < jumpRate p.1 (walkState z p.2.2 k) (p.2.2 k)} =
      ⋂ k : ℕ, (fun p : Environment dfix × WalkSpace =>
        jumpRate p.1 (walkState z p.2.2 k) (p.2.2 k)) ⁻¹' Ioi 0 := by ext; simp
  have hmeas : MeasurableSet {p : Environment dfix × WalkSpace |
      ∀ k, 0 < jumpRate p.1 (walkState z p.2.2 k) (p.2.2 k)} := by
    rw [hset]
    exact MeasurableSet.iInter fun k => hm k measurableSet_Ioi
  rw [annealedLaw, Measure.ae_compProd_iff hmeas]
  filter_upwards with ω
  rw [quenchedKernel_apply, quenchedLaw]
  have hs : MeasurableSet {C : ℕ → Choice |
      ∀ k, 0 < jumpRate ω (walkState z C k) (C k)} := by
    have heq : {C : ℕ → Choice | ∀ k, 0 < jumpRate ω (walkState z C k) (C k)} =
        ⋂ k : ℕ, (fun C : ℕ → Choice => (walkState z C k, C k)) ⁻¹'
          {v | 0 < jumpRate ω v.1 v.2} := by ext; simp
    rw [heq]
    exact MeasurableSet.iInter fun k => ((measurable_walkState z k).prodMk
      (measurable_pi_apply k)) ((Set.to_countable _).measurableSet)
  apply (ae_map_iff measurable_snd.aemeasurable hs).mp
  rw [Measure.map_snd_prod, measure_univ, one_smul]
  exact ae_skeleton_jumpRate_pos ω z

private theorem measurable_markedTransverseState (z : Lattice) (n : ℕ) :
    Measurable (fun m : ℕ → TransverseMark => markedTransverseState z m n) := by
  unfold markedTransverseState
  exact measurable_const.add (Finset.measurable_sum _ fun k _ =>
    (measurable_of_countable transverseMarkJump).comp (measurable_pi_apply k))

private theorem measurable_scenerySum (z : Lattice) (n : ℕ) :
    Measurable (fun p : Environment 1 × (ℕ → TransverseMark) => ∑ k ∈ Finset.range n,
      if p.2 k = none then (drift p.1 (markedTransverseState z p.2 k) 0 : ℝ) else 0) := by
  refine Finset.measurable_sum _ fun k _ => Measurable.ite ?_ ?_ measurable_const
  · have h : Measurable (fun p : Environment 1 × (ℕ → TransverseMark) => p.2 k) :=
      (measurable_pi_apply k).comp measurable_snd
    exact h (measurableSet_singleton (none : TransverseMark))
  · have hm : Measurable (fun v : Environment 1 × Lattice => (drift v.1 v.2 0 : ℝ)) :=
      measurable_from_prod_countable_left fun x =>
        Int.cast_continuous.measurable.comp (measurable_drift x 0)
    exact hm.comp (measurable_fst.prodMk
      ((measurable_markedTransverseState z k).comp measurable_snd))

/-- The exact annealed longitudinal second moment as a same-line pair count
at the original rate-three clock. No continuous-time thinning law is assumed. -/
theorem integral_sq_axial_eq_marked_pair_count {t : ℝ} (ht : 0 ≤ t) :
    (∫ p : Environment 1 × WalkSpace,
      (continuousPath 0 p.2 t 0 : ℝ) ^ 2 ∂annealedLaw 1 0) =
      ∫ p : ClockSpace × (ℕ → TransverseMark),
        ∑ k ∈ Finset.range ((realizedJumpClock p.1).count t),
          ∑ l ∈ Finset.range ((realizedJumpClock p.1).count t),
            if p.2 k = none ∧ p.2 l = none ∧
              transverse 0 (markedTransverseState 0 p.2 k) =
                transverse 0 (markedTransverseState 0 p.2 l) then (1 : ℝ) else 0
          ∂gapLaw.prod (Measure.infinitePi fun _ : ℕ => transverseMarkPMF.toMeasure) := by
  classical
  let ν := gapLaw.prod (Measure.infinitePi fun _ : ℕ => transverseMarkPMF.toMeasure)
  let T := fun p : Environment 1 × WalkSpace =>
    (p.1, p.2.1, fun n => transverseMark (p.2.2 n))
  let F := fun p : Environment 1 × (ClockSpace × (ℕ → TransverseMark)) =>
    ∑ k ∈ Finset.range ((realizedJumpClock p.2.1).count t),
      if p.2.2 k = none then (drift p.1 (markedTransverseState 0 p.2.2 k) 0 : ℝ) else 0
  let X := fun p : Environment 1 × WalkSpace => (continuousPath 0 p.2 t 0 : ℝ)
  have hT : Measurable T := measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      (measurable_pi_lambda _ fun n => (measurable_of_countable transverseMark).comp
        ((measurable_pi_apply n).comp (measurable_snd.comp measurable_snd))))
  have hF : Measurable F := by
    have h : Measurable (fun p : (Environment 1 × (ℕ → TransverseMark)) × ℕ =>
        ∑ k ∈ Finset.range p.2,
          if p.1.2 k = none then
            (drift p.1.1 (markedTransverseState 0 p.1.2 k) 0 : ℝ) else 0) :=
      measurable_from_prod_countable_left fun n => measurable_scenerySum 0 n
    exact h.comp ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
      ((measurable_count t).comp (measurable_fst.comp measurable_snd)))
  have hXF : X =ᵐ[annealedLaw 1 0] fun p => F (T p) := by
    filter_upwards [ae_annealed_skeleton_jumpRate_pos (dfix := 1) 0] with p hp
    dsimp only [X, F, T, continuousPath]
    rw [walkState_axial_eq_scenerySum p.1 0 p.2.2 hp]
    push_cast
    simp
  have hX : Integrable (fun p => X p ^ 2) (annealedLaw 1 0) :=
    (memLp_two_continuousPath 0 ht 0).integrable_sq
  have hmap : (annealedLaw 1 0).map T = (environmentLaw 1).prod ν :=
    map_annealedLaw_transverseMarks 0
  have hI : Integrable (fun p => F p ^ 2) ((environmentLaw 1).prod ν) := by
    rw [← hmap, integrable_map_measure (hF.pow_const 2).aestronglyMeasurable hT.aemeasurable]
    apply hX.congr
    exact hXF.mono fun p hp => congrArg (fun u : ℝ => u ^ 2) hp
  change (∫ p, X p ^ 2 ∂annealedLaw 1 0) = _
  rw [integral_congr_ae (hXF.mono fun _ hp => congrArg (fun u : ℝ => u ^ 2) hp),
    ← integral_map hT.aemeasurable (hF.pow_const 2).aestronglyMeasurable, hmap,
    integral_prod_symm _ hI]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun p =>
    integral_sq_scenerySum 0 p.2 ((realizedJumpClock p.1).count t)

theorem measurable_markedTransverseState_count (t : ℝ) (j : Axis) :
    Measurable (fun p : ClockSpace × (ℕ → TransverseMark) =>
      (markedTransverseState 0 p.2 ((realizedJumpClock p.1).count t) j : ℝ)) := by
  let G : ((ℕ → TransverseMark) × ℕ) → Lattice :=
    fun p => markedTransverseState 0 p.1 p.2
  let K : ClockSpace × (ℕ → TransverseMark) → (ℕ → TransverseMark) × ℕ :=
    fun p => (p.2, (realizedJumpClock p.1).count t)
  have hG : Measurable G :=
    measurable_from_prod_countable_left (fun n => measurable_markedTransverseState 0 n)
  have hK : Measurable K :=
    measurable_snd.prodMk ((measurable_count t).comp measurable_fst)
  have hE : Measurable (fun x : Lattice => (x j : ℝ)) :=
    Int.cast_continuous.measurable.comp (measurable_pi_apply j)
  change Measurable ((fun x : Lattice => (x j : ℝ)) ∘ G ∘ K)
  exact hE.comp (hG.comp hK)

/-- The longitudinal coordinate has zero mixed annealed second moment with
each free coordinate. The free position is determined by the gaps and marks;
each scenery sum has conditional mean zero given those data. -/
theorem integral_axial_mul_free_eq_zero {t : ℝ} (ht : 0 ≤ t) (j : Axis) (hj : j ≠ 0) :
    (∫ p : Environment 1 × WalkSpace,
      (continuousPath 0 p.2 t 0 : ℝ) * (continuousPath 0 p.2 t j : ℝ)
        ∂annealedLaw 1 0) = 0 := by
  classical
  let ν := gapLaw.prod (Measure.infinitePi fun _ : ℕ => transverseMarkPMF.toMeasure)
  let T := fun p : Environment 1 × WalkSpace =>
    (p.1, p.2.1, fun n => transverseMark (p.2.2 n))
  let N := fun g : ClockSpace => (realizedJumpClock g).count t
  let F := fun p : Environment 1 × (ClockSpace × (ℕ → TransverseMark)) =>
    ∑ k ∈ Finset.range (N p.2.1),
      if p.2.2 k = none then (drift p.1 (markedTransverseState 0 p.2.2 k) 0 : ℝ) else 0
  let U := fun p : ClockSpace × (ℕ → TransverseMark) =>
    (markedTransverseState 0 p.2 (N p.1) j : ℝ)
  let X := fun p : Environment 1 × WalkSpace => (continuousPath 0 p.2 t 0 : ℝ)
  let Y := fun p : Environment 1 × WalkSpace => (continuousPath 0 p.2 t j : ℝ)
  let H := fun p : Environment 1 × (ClockSpace × (ℕ → TransverseMark)) => F p * U p.2
  have hT : Measurable T := measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      (measurable_pi_lambda _ fun n => (measurable_of_countable transverseMark).comp
        ((measurable_pi_apply n).comp (measurable_snd.comp measurable_snd))))
  have hF : Measurable F := by
    have h : Measurable (fun p : (Environment 1 × (ℕ → TransverseMark)) × ℕ =>
        ∑ k ∈ Finset.range p.2,
          if p.1.2 k = none then
            (drift p.1.1 (markedTransverseState 0 p.1.2 k) 0 : ℝ) else 0) :=
      measurable_from_prod_countable_left fun n => measurable_scenerySum 0 n
    exact h.comp ((measurable_fst.prodMk (measurable_snd.comp measurable_snd)).prodMk
      ((measurable_count t).comp (measurable_fst.comp measurable_snd)))
  have hU : Measurable U := measurable_markedTransverseState_count t j
  have hH : Measurable H := hF.mul (hU.comp measurable_snd)
  have hXY : (fun p => X p * Y p) =ᵐ[annealedLaw 1 0] fun p => H (T p) := by
    filter_upwards [ae_annealed_skeleton_jumpRate_pos (dfix := 1) 0] with p hp
    have hx : X p = F (T p) := by
      dsimp only [X, F, T, N, continuousPath]
      rw [walkState_axial_eq_scenerySum p.1 0 p.2.2 hp]
      push_cast
      simp
    have hy : Y p = U (T p).2 := by
      dsimp only [Y, U, T, N]
      rw [continuousPath_eq_sum_transverseMarks 0 p.2 t j hj]
      simp only [markedTransverseState, Pi.add_apply, Finset.sum_apply]
    exact congrArg₂ (· * ·) hx hy
  have hI : Integrable (fun p => X p * Y p) (annealedLaw 1 0) :=
    (memLp_two_continuousPath 0 ht 0).integrable_mul (memLp_two_continuousPath 0 ht j)
  have hmap : (annealedLaw 1 0).map T = (environmentLaw 1).prod ν :=
    map_annealedLaw_transverseMarks 0
  have hHI : Integrable H ((environmentLaw 1).prod ν) := by
    rw [← hmap, integrable_map_measure hH.aestronglyMeasurable hT.aemeasurable]
    exact hI.congr hXY
  change (∫ p, X p * Y p ∂annealedLaw 1 0) = _
  rw [integral_congr_ae hXY, ← integral_map hT.aemeasurable hH.aestronglyMeasurable, hmap,
    integral_prod_symm H hHI]
  have hterm (p : ClockSpace × (ℕ → TransverseMark)) (k : ℕ) :
      Integrable (fun ω : Environment 1 => if p.2 k = none then
        (drift ω (markedTransverseState 0 p.2 k) 0 : ℝ) else 0) (environmentLaw 1) := by
    by_cases h : p.2 k = none
    · simp only [h, if_true]
      have hm : Measurable (fun ω : Environment 1 =>
          (drift ω (markedTransverseState 0 p.2 k) 0 : ℝ)) :=
        Int.cast_continuous.measurable.comp (measurable_drift _ _)
      refine (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable ?_
      exact Filter.Eventually.of_forall fun ω => by
        rcases drift_eq ω (markedTransverseState 0 p.2 k) 0 with hh | hh | hh <;> simp [hh]
    · simp [h]
  have hf_zero (p : ClockSpace × (ℕ → TransverseMark)) :
      (∫ ω, F (ω, p) ∂environmentLaw 1) = 0 := by
    dsimp only [F]
    rw [integral_finsetSum _ fun k _ => hterm p k]
    refine Finset.sum_eq_zero fun k _ => ?_
    by_cases h : p.2 k = none
    · simp only [h, if_true]
      have haxis : ((0 : Axis) : ℕ) < 1 := by decide
      simp_rw [drift_eq_sgn haxis]
      exact integral_sgn_eval ⟨0, haxis⟩ (transverse 0 (markedTransverseState 0 p.2 k))
    · simp [h]
  have hzero (p : ClockSpace × (ℕ → TransverseMark)) :
      (∫ ω, H (ω, p) ∂environmentLaw 1) = 0 := by
    dsimp only [H]
    rw [integral_mul_const, hf_zero, zero_mul]
  simp_rw [hzero, integral_zero]

end OrientedLines
