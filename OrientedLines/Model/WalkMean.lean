module

public import OrientedLines.Model.DriftCovariance
public import OrientedLines.Model.EnvironmentChain
public import OrientedLines.Model.PathMeasurability

/-!
# The walk has mean zero

Averaged over the environment, every move of the walk has mean zero, and therefore so does its
position after any number of jumps.

Conditionally on the past, the mean displacement of a move from `x` is
`∑_c (jumpRate ω x c / 3) · v_c = φ(x) / 3` (`OrientedLines.sum_choice_spatialJump`), one third
of the local drift. The local drift at the position of the walk is the drift at the origin of
the environment seen from the walker, which is distributed as `ℙ`
(`OrientedLines.integral_envSeen`), and the drift at the origin has mean zero under `ℙ`
(`OrientedLines.integral_drift`). So every move has mean zero
(`OrientedLines.integral_annealed_jump`), and summing gives
`OrientedLines.integral_annealed_walkState`:

`𝐄[X_k(i)] = 0` for every axis `i` and every number `k` of jumps.

This is the centring recorded as an obligation by the audit of Theorem 1.1, whose fourth
conclusion is stated with the centred covariance while Section 5 of the manuscript computes
second moments.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory Preorder
open scoped ENNReal NNReal

namespace OrientedLines

noncomputable section

variable {dfix : ℕ}

theorem integral_drift (x : Lattice) (i : Axis) :
    ∫ ω, (drift ω x i : ℝ) ∂environmentLaw dfix = 0 := by
  by_cases hi : (i : ℕ) < dfix
  · have h : ∀ ω : Environment dfix, (drift ω x i : ℝ)
        = (sgn (ω ⟨i, hi⟩ (transverse i x)) : ℝ) := fun ω => drift_eq_sgn hi ω x
    rw [integral_congr_ae (Filter.Eventually.of_forall h)]
    exact integral_sgn_eval ⟨i, hi⟩ (transverse i x)
  · have h : ∀ ω : Environment dfix, (drift ω x i : ℝ) = 0 := by
      intro ω; simp [drift, hi]
    simp [integral_congr_ae (Filter.Eventually.of_forall h)]

theorem abs_drift_le (ω : Environment dfix) (x : Lattice) (i : Axis) :
    |(drift ω x i : ℝ)| ≤ 1 := by
  rcases drift_eq ω x i with h | h | h <;> simp [h]

theorem abs_spatialJump_le (c : Choice) (i : Axis) : |((spatialJump c i : ℤ) : ℝ)| ≤ 1 := by
  rcases hc : c with ⟨j, b⟩
  by_cases hij : i = j
  · subst hij
    rcases sgn_eq_one_or b with h | h <;>
      simp [spatialJump, h, unitVec, Pi.smul_apply, Pi.single_eq_same]
  · simp [spatialJump, unitVec, Pi.smul_apply, Pi.single_apply, if_neg hij]

theorem sum_choice_spatialJump (ω : Environment dfix) (x : Lattice) (i : Axis) :
    ∑ c : Choice, (jumpRate ω x c / 3) * ((spatialJump c i : ℤ) : ℝ)
      = (drift ω x i : ℝ) / 3 := by
  rw [Fintype.sum_prod_type]
  have hterm : ∀ j : Axis, ∑ b : Bool, (jumpRate ω x (j, b) / 3) * ((spatialJump (j, b) i : ℤ) : ℝ)
      = (if j = i then (drift ω x j : ℝ) / 3 else 0) := by
    intro j
    rw [Fintype.sum_bool]
    by_cases hj : j = i
    · subst hj
      simp only [jumpRate, spatialJump, sgn, unitVec, Pi.smul_apply,
        Pi.single_eq_same, smul_eq_mul]
      push_cast
      ring
    · simp only [jumpRate, spatialJump, sgn, unitVec, if_neg hj, Pi.smul_apply,
        Pi.single_apply, if_neg (Ne.symm hj), smul_eq_mul]
      push_cast
      ring
  rw [Finset.sum_congr rfl (fun j _ => hterm j), Finset.sum_ite_eq' Finset.univ i]
  simp

theorem measurable_jump_coord (k : ℕ) (i : Axis) :
    Measurable (fun C : ℕ → Choice => ((spatialJump (C k) i : ℤ) : ℝ)) :=
  (Measurable.of_discrete (f := fun c : Choice => ((spatialJump c i : ℤ) : ℝ))).comp
    (measurable_pi_apply k)

/-- the mean of the first move of the quenched chain -/
theorem quenched_jump_zero (ω : Environment dfix) (i : Axis) :
    ∫ C, ((spatialJump (C 0) i : ℤ) : ℝ) ∂(skeletonLaw ω 0) = (drift ω 0 i : ℝ) / 3 := by
  calc ∫ C, ((spatialJump (C 0) i : ℤ) : ℝ) ∂(skeletonLaw ω 0)
      = ∫ c, ((spatialJump c i : ℤ) : ℝ) ∂((skeletonLaw ω 0).map (fun C => C 0)) := by
        rw [integral_map (measurable_pi_apply 0).aemeasurable
          (Measurable.of_discrete (f := fun c : Choice =>
            ((spatialJump c i : ℤ) : ℝ))).aestronglyMeasurable]
    _ = ∫ c, ((spatialJump c i : ℤ) : ℝ) ∂((choicePMF ω 0).toMeasure) := by
        rw [skeletonLaw_map_zero]
    _ = (drift ω 0 i : ℝ) / 3 := by
        rw [PMF.integral_eq_sum, ← sum_choice_spatialJump ω 0 i]
        exact Finset.sum_congr rfl fun c _ => by rw [toReal_choicePMF]; rfl

/-- the mean of every later move of the quenched chain -/
theorem quenched_jump_succ (ω : Environment dfix) (i : Axis) (j : ℕ) :
    ∫ C, ((spatialJump (C (j + 1)) i : ℤ) : ℝ) ∂(skeletonLaw ω 0)
      = (∫ C, (drift ω (walkState 0 C (j + 1)) i : ℝ) ∂(skeletonLaw ω 0)) / 3 := by
  classical
  set μ := skeletonLaw ω 0 with hμ
  set F : (((i : Finset.Iic j) → Choice) × Choice) → ℝ :=
    fun p => ((spatialJump p.2 i : ℤ) : ℝ) with hF
  have hFmeas : Measurable F := Measurable.of_discrete
  have hpair : Measurable (fun C : ℕ → Choice => (frestrictLe j C, C (j + 1))) :=
    (measurable_frestrictLe j).prodMk (measurable_pi_apply (j + 1))
  have hstep2 : ∫ C, ((spatialJump (C (j + 1)) i : ℤ) : ℝ) ∂μ
      = ∫ p, F p ∂(μ.map (fun C => (frestrictLe j C, C (j + 1)))) :=
    (integral_map hpair.aemeasurable hFmeas.aestronglyMeasurable).symm
  have hstep3 : ∫ p, F p ∂(μ.map (fun C => (frestrictLe j C, C (j + 1))))
      = ∫ u, (∫ c, F (u, c) ∂(nextChoiceKernel ω 0 j u)) ∂(μ.map (frestrictLe j)) := by
    rw [skeleton_step]
    refine Measure.integral_compProd ?_
    have : IsProbabilityMeasure (μ.map (frestrictLe j)) :=
      Measure.isProbabilityMeasure_map (measurable_frestrictLe j).aemeasurable
    exact Integrable.of_bound hFmeas.aestronglyMeasurable 1
      (Filter.Eventually.of_forall fun p => by
        simpa [Real.norm_eq_abs, hF] using abs_spatialJump_le p.2 i)
  have hinner : ∀ u : (i : Finset.Iic j) → Choice,
      ∫ c, F (u, c) ∂(nextChoiceKernel ω 0 j u)
        = (drift ω (prefixState 0 u) i : ℝ) / 3 := by
    intro u
    rw [nextChoiceKernel_eq, PMF.integral_eq_sum, ← sum_choice_spatialJump ω (prefixState 0 u) i]
    exact Finset.sum_congr rfl fun c _ => by rw [toReal_choicePMF]; rfl
  have hstep5 : ∫ u, (drift ω (prefixState 0 u) i : ℝ) / 3 ∂(μ.map (frestrictLe j))
      = (∫ C, (drift ω (walkState 0 C (j + 1)) i : ℝ) ∂μ) / 3 := by
    rw [integral_div, integral_map (measurable_frestrictLe j).aemeasurable
      (Measurable.of_discrete (f := fun u : (i : Finset.Iic j) → Choice =>
        (drift ω (prefixState 0 u) i : ℝ))).aestronglyMeasurable]
    congr 1
    refine integral_congr_ae (Filter.Eventually.of_forall fun C => ?_)
    show (drift ω (prefixState 0 (frestrictLe j C)) i : ℝ) = _
    rw [prefixState_frestrictLe]
  rw [hstep2, hstep3, integral_congr_ae (Filter.Eventually.of_forall hinner), hstep5]

theorem measurable_drift_walk (k : ℕ) (i : Axis) :
    Measurable (fun q : Environment dfix × (ℕ → Choice) =>
      (drift q.1 (walkState 0 q.2 k) i : ℝ)) := by
  have h1 : Measurable (fun p : Environment dfix × Lattice => (drift p.1 p.2 i : ℝ)) :=
    measurable_from_prod_countable_left
      (fun x : Lattice => Int.cast_continuous.measurable.comp (measurable_drift x i))
  exact h1.comp (measurable_fst.prodMk ((measurable_walkState 0 k).comp measurable_snd))

theorem integrable_drift_walk (k : ℕ) (i : Axis) :
    Integrable (fun q : Environment dfix × (ℕ → Choice) =>
      (drift q.1 (walkState 0 q.2 k) i : ℝ)) (annealedSkeletonLaw dfix 0) :=
  Integrable.of_bound (measurable_drift_walk k i).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun q => by
      simpa [Real.norm_eq_abs] using abs_drift_le q.1 _ i)

theorem integrable_jump (k : ℕ) (i : Axis) :
    Integrable (fun q : Environment dfix × (ℕ → Choice) =>
      ((spatialJump (q.2 k) i : ℤ) : ℝ)) (annealedSkeletonLaw dfix 0) :=
  Integrable.of_bound
    ((measurable_jump_coord k i).comp measurable_snd).aestronglyMeasurable 1
    (Filter.Eventually.of_forall fun q => by
      simpa [Real.norm_eq_abs] using abs_spatialJump_le (q.2 k) i)

/-- the drift at the position of the walk has mean zero -/
theorem integral_annealed_drift_walk (i : Axis) (k : ℕ) :
    ∫ q, (drift q.1 (walkState 0 q.2 k) i : ℝ) ∂(annealedSkeletonLaw dfix 0) = 0 := by
  have hg : Measurable (fun ω : Environment dfix => (drift ω 0 i : ℝ)) :=
    Int.cast_continuous.measurable.comp (measurable_drift 0 i)
  have hC : ∀ ω : Environment dfix, |(drift ω 0 i : ℝ)| ≤ 1 := fun ω => abs_drift_le ω 0 i
  have heq : ∀ q : Environment dfix × (ℕ → Choice),
      (drift q.1 (walkState 0 q.2 k) i : ℝ)
        = (fun ω : Environment dfix => (drift ω 0 i : ℝ))
            (translate (walkState 0 q.2 k) q.1) := by
    intro q
    show _ = ((drift (translate (walkState 0 q.2 k) q.1) 0 i : ℤ) : ℝ)
    rw [drift_translate, add_zero]
  rw [integral_congr_ae (Filter.Eventually.of_forall heq),
    integral_envSeen hg hC k, integral_drift]

/-- **every move of the walk has mean zero under the annealed law** -/
theorem integral_annealed_jump (i : Axis) (k : ℕ) :
    ∫ q, ((spatialJump (q.2 k) i : ℤ) : ℝ) ∂(annealedSkeletonLaw dfix 0) = 0 := by
  have hint := integrable_jump (dfix := dfix) k i
  unfold annealedSkeletonLaw at hint ⊢
  rw [Measure.integral_compProd hint]
  match k with
  | 0 =>
      have hinner : ∀ ω : Environment dfix,
          ∫ C, ((spatialJump (C 0) i : ℤ) : ℝ) ∂(skeletonKernel dfix 0 ω)
            = (drift ω 0 i : ℝ) / 3 := by
        intro ω; rw [skeletonKernel_apply]; exact quenched_jump_zero ω i
      rw [integral_congr_ae (Filter.Eventually.of_forall hinner), integral_div, integral_drift]
      simp
  | (j + 1) =>
      have hinner : ∀ ω : Environment dfix,
          ∫ C, ((spatialJump (C (j + 1)) i : ℤ) : ℝ) ∂(skeletonKernel dfix 0 ω)
            = (∫ C, (drift ω (walkState 0 C (j + 1)) i : ℝ)
                ∂(skeletonKernel dfix 0 ω)) / 3 := by
        intro ω; rw [skeletonKernel_apply]; exact quenched_jump_succ ω i j
      rw [integral_congr_ae (Filter.Eventually.of_forall hinner), integral_div]
      have hcp := Measure.integral_compProd (κ := skeletonKernel dfix 0)
        (μ := environmentLaw dfix) (integrable_drift_walk (dfix := dfix) (j + 1) i)
      have h0 := integral_annealed_drift_walk (dfix := dfix) i (j + 1)
      unfold annealedSkeletonLaw at h0
      rw [← hcp, h0]
      simp

theorem measurable_walkState_coord (k : ℕ) (i : Axis) :
    Measurable (fun q : Environment dfix × (ℕ → Choice) =>
      ((walkState 0 q.2 k i : ℤ) : ℝ)) :=
  (Measurable.of_discrete (f := fun x : Lattice => ((x i : ℤ) : ℝ))).comp
    ((measurable_walkState 0 k).comp measurable_snd)

theorem integrable_walkState (k : ℕ) (i : Axis) :
    Integrable (fun q : Environment dfix × (ℕ → Choice) =>
      ((walkState 0 q.2 k i : ℤ) : ℝ)) (annealedSkeletonLaw dfix 0) :=
  Integrable.of_bound (measurable_walkState_coord k i).aestronglyMeasurable (k : ℝ)
    (Filter.Eventually.of_forall fun q => by
      have h := abs_walkState_le q.2 k i
      rw [Real.norm_eq_abs, ← Int.cast_abs]
      exact_mod_cast h)

/-- **The position of the walk after `k` jumps has mean zero under the annealed law.** -/
theorem integral_annealed_walkState (i : Axis) (k : ℕ) :
    ∫ q, ((walkState 0 q.2 k i : ℤ) : ℝ) ∂(annealedSkeletonLaw dfix 0) = 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
      have hsplit : ∀ q : Environment dfix × (ℕ → Choice),
          ((walkState 0 q.2 (k + 1) i : ℤ) : ℝ)
            = ((walkState 0 q.2 k i : ℤ) : ℝ) + ((spatialJump (q.2 k) i : ℤ) : ℝ) := by
        intro q
        rw [walkState_succ]
        show ((walkState 0 q.2 k i + spatialJump (q.2 k) i : ℤ) : ℝ) = _
        push_cast
        ring
      rw [integral_congr_ae (Filter.Eventually.of_forall hsplit),
        integral_add (integrable_walkState k i) (integrable_jump k i), ih,
        integral_annealed_jump i k]
      ring

end

end OrientedLines
