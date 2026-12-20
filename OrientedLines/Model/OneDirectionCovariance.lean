module

public import OrientedLines.Model.AxialSpectralMoment
public import OrientedLines.Model.Brownian
import OrientedLines.Model.PathMoments
import OrientedLines.Model.PathMean
import OrientedLines.Analysis.PoissonPairPolynomial
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Independence.Integration

/-!
# Annealed transverse and mixed covariance in the one-direction walk
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped ENNReal NNReal Topology
namespace OrientedLines

private def markDisplacement (j : Axis) (m : TransverseMark) : ℝ := transverseMarkJump m j

private theorem markDisplacement_none (j : Axis) : markDisplacement j none = 0 := by
  simp [markDisplacement, transverseMarkJump]

private theorem markDisplacement_some (j : Axis) (a : {i : Axis // i ≠ 0}) (b : Bool) :
    markDisplacement j (some (a,b)) = if a.val = j then (sgn b : ℝ) else 0 := by
  by_cases h : a.val = j <;> simp [markDisplacement, transverseMarkJump, spatialJump,
    unitVec, Pi.smul_apply, h]

private theorem integral_markDisplacement (j : Axis) :
    (∫ m, markDisplacement j m ∂transverseMarkPMF.toMeasure) = 0 := by
  classical
  rw [PMF.integral_eq_sum, Fintype.sum_option, Fintype.sum_prod_type]
  simp only [transverseMarkPMF, PMF.ofFintype_apply, Option.elim, markDisplacement_none, smul_zero, zero_add,
    markDisplacement_some, Fintype.sum_bool]
  apply Finset.sum_eq_zero
  intro a _
  split_ifs <;> norm_num [sgn, smul_eq_mul]

private theorem integral_markDisplacement_mul (i j : Axis) (hi : i ≠ 0) :
    (∫ m, markDisplacement i m * markDisplacement j m ∂transverseMarkPMF.toMeasure) =
      if i = j then (1 / 3 : ℝ) else 0 := by
  classical
  rw [PMF.integral_eq_sum, Fintype.sum_option, Fintype.sum_prod_type]
  simp only [transverseMarkPMF, PMF.ofFintype_apply, Option.elim, markDisplacement_none, mul_zero, smul_zero,
    zero_add, markDisplacement_some, Fintype.sum_bool]
  rw [Finset.sum_eq_single (⟨i, hi⟩ : {i : Axis // i ≠ 0})]
  · by_cases h : i = j <;> norm_num [h, sgn, smul_eq_mul, ENNReal.toReal_div]
  · intro a _ h
    have h' : a.val ≠ i := fun h'' => h (Subtype.ext h'')
    simp [h']
  · simp

private noncomputable abbrev iidMarkLaw : Measure (ℕ → TransverseMark) :=
  Measure.infinitePi fun _ : ℕ => transverseMarkPMF.toMeasure

private theorem measurable_markDisplacement (j : Axis) : Measurable (markDisplacement j) :=
  measurable_of_countable _

private theorem norm_markDisplacement_le (j : Axis) (m : TransverseMark) :
    ‖markDisplacement j m‖ ≤ 1 := by
  cases m with
  | none => simp [markDisplacement_none]
  | some c =>
    obtain ⟨a,b⟩ := c
    rw [markDisplacement_some]
    split
    · cases b <;> norm_num [sgn]
    · simp

private theorem integral_eval_markDisplacement (j : Axis) (k : ℕ) :
    (∫ m, markDisplacement j (m k) ∂iidMarkLaw) = 0 := by
  rw [← integral_map (measurable_pi_apply k).aemeasurable
    (measurable_markDisplacement j).aestronglyMeasurable]
  rw [iidMarkLaw, Measure.infinitePi_map_eval, integral_markDisplacement]

private theorem integral_eval_markDisplacement_mul (i j : Axis) (hi : i ≠ 0) (k l : ℕ) :
    (∫ m, markDisplacement i (m k) * markDisplacement j (m l) ∂iidMarkLaw) =
      if k = l then (if i = j then (1 / 3 : ℝ) else 0) else 0 := by
  classical
  by_cases h : k = l
  · subst l
    rw [if_pos rfl]
    let D : TransverseMark → ℝ := fun m => markDisplacement i m * markDisplacement j m
    have hDm : Measurable D := (measurable_markDisplacement i).mul (measurable_markDisplacement j)
    change (∫ m, D (m k) ∂iidMarkLaw) = _
    rw [← integral_map (measurable_pi_apply k).aemeasurable hDm.aestronglyMeasurable]
    rw [iidMarkLaw, Measure.infinitePi_map_eval, integral_markDisplacement_mul i j hi]
  · rw [if_neg h]
    have hI := iIndepFun_infinitePi
      (P := fun _ : ℕ => transverseMarkPMF.toMeasure) (X := fun _ (m : TransverseMark) => m)
      (fun _ => measurable_id)
    have hInd : IndepFun (fun m : ℕ → TransverseMark => m k) (fun m => m l) iidMarkLaw :=
      hI.indepFun h
    have hD := hInd.comp (measurable_markDisplacement i) (measurable_markDisplacement j)
    change (∫ m, (markDisplacement i ∘ fun m => m k) m *
      (markDisplacement j ∘ fun m => m l) m ∂iidMarkLaw) = 0
    rw [hD.integral_fun_mul_eq_mul_integral
      (((measurable_markDisplacement i).comp (measurable_pi_apply k)).aestronglyMeasurable)
      (((measurable_markDisplacement j).comp (measurable_pi_apply l)).aestronglyMeasurable)]
    exact mul_eq_zero.mpr (.inl (integral_eval_markDisplacement i k))

private theorem integral_mark_sum_mul (i j : Axis) (hi : i ≠ 0) (n : ℕ) :
    (∫ m, (∑ k ∈ Finset.range n, markDisplacement i (m k)) *
      (∑ l ∈ Finset.range n, markDisplacement j (m l)) ∂iidMarkLaw) =
      if i = j then (n : ℝ) / 3 else 0 := by
  classical
  let f := fun (k l : ℕ) (m : ℕ → TransverseMark) =>
    markDisplacement i (m k) * markDisplacement j (m l)
  have hI (k l : ℕ) : Integrable (f k l) iidMarkLaw := by
    have hM : Measurable (f k l) :=
      ((measurable_markDisplacement i).comp (measurable_pi_apply k)).mul
        ((measurable_markDisplacement j).comp (measurable_pi_apply l))
    refine (integrable_const (1 : ℝ)).mono' hM.aestronglyMeasurable
      (Filter.Eventually.of_forall fun m => ?_)
    change ‖markDisplacement i (m k) * markDisplacement j (m l)‖ ≤ 1
    rw [norm_mul]
    exact mul_le_one₀ (norm_markDisplacement_le i _) (norm_nonneg _) (norm_markDisplacement_le j _)
  simp_rw [Finset.sum_mul_sum]
  change (∫ m, ∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n, f k l m ∂iidMarkLaw) = _
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hI k l]
  simp_rw [integral_finsetSum _ fun l _ => hI _ l, f, integral_eval_markDisplacement_mul i j hi]
  have h (k : ℕ) (hk : k ∈ Finset.range n) :
      (∑ l ∈ Finset.range n, if k = l then (if i = j then (1 / 3 : ℝ) else 0) else 0) =
        if i = j then 1 / 3 else 0 := by
    rw [Finset.sum_eq_single_of_mem k hk fun l _ h => if_neg (Ne.symm h), if_pos rfl]
  rw [Finset.sum_congr rfl h]
  split_ifs <;> simp [nsmul_eq_mul, div_eq_mul_inv]

/-- The unscaled transverse second-moment block is exactly (tI_2). -/
theorem integral_free_mul_free {t : ℝ} (ht : 0 ≤ t) (i j : Axis) (hi : i ≠ 0)
    (hj : j ≠ 0) :
    (∫ p : Environment 1 × WalkSpace,
        (continuousPath 0 p.2 t i : ℝ) * (continuousPath 0 p.2 t j : ℝ)
          ∂annealedLaw 1 0) = if i = j then t else 0 := by
  classical
  let G : Environment 1 × WalkSpace → Environment 1 × (ClockSpace × (ℕ → TransverseMark)) :=
    fun p => (p.1, p.2.1, fun n => transverseMark (p.2.2 n))
  let T : Environment 1 × WalkSpace → ClockSpace × (ℕ → TransverseMark) :=
    Prod.snd ∘ G
  let N : ClockSpace → ℕ := fun g => (realizedJumpClock g).count t
  let U (k : Axis) : ClockSpace × (ℕ → TransverseMark) → ℝ :=
    fun p => (markedTransverseState 0 p.2 (N p.1) k : ℝ)
  let H : ClockSpace × (ℕ → TransverseMark) → ℝ := fun p => U i p * U j p
  have hG : Measurable G := measurable_fst.prodMk
    ((measurable_fst.comp measurable_snd).prodMk
      (measurable_pi_lambda _ fun n => (measurable_of_countable transverseMark).comp
        ((measurable_pi_apply n).comp (measurable_snd.comp measurable_snd))))
  have hT : Measurable T := measurable_snd.comp hG
  have hmap : (annealedLaw 1 0).map T = gapLaw.prod iidMarkLaw := by
    change (annealedLaw 1 0).map (Prod.snd ∘ G) = _
    rw [← Measure.map_map measurable_snd hG, map_annealedLaw_transverseMarks 0,
      Measure.map_snd_prod, measure_univ, one_smul]
  have hUm (k : Axis) : Measurable (U k) := measurable_markedTransverseState_count t k
  have hHm : Measurable H := (hUm i).mul (hUm j)
  have hu (k : Axis) (p : ClockSpace × (ℕ → TransverseMark)) :
      U k p = ∑ n ∈ Finset.range (N p.1), markDisplacement k (p.2 n) := by
    simp [U, markedTransverseState, markDisplacement, Pi.add_apply, Finset.sum_apply]
  have hx (k : Axis) (hk : k ≠ 0) (p : Environment 1 × WalkSpace) :
      (continuousPath 0 p.2 t k : ℝ) = U k (T p) := by
    rw [continuousPath_eq_sum_transverseMarks 0 p.2 t k hk, hu]
    simp [T, G, N, markDisplacement]
  have heq : (fun p : Environment 1 × WalkSpace =>
      (continuousPath 0 p.2 t i : ℝ) * (continuousPath 0 p.2 t j : ℝ)) =
      fun p => H (T p) := funext fun p => congrArg₂ (· * ·) (hx i hi p) (hx j hj p)
  have hI := (memLp_two_continuousPath (dfix := 1) 0 ht i).integrable_mul (memLp_two_continuousPath 0 ht j)
  have hHI : Integrable H (gapLaw.prod iidMarkLaw) := by
    rw [← hmap, integrable_map_measure hHm.aestronglyMeasurable hT.aemeasurable]
    change Integrable (fun p => H (T p)) (annealedLaw 1 0)
    rw [← heq]
    exact hI
  rw [heq, ← integral_map hT.aemeasurable hHm.aestronglyMeasurable, hmap, integral_prod H hHI]
  have hInner (g : ClockSpace) :
      (∫ m, H (g, m) ∂iidMarkLaw) = if i = j then (N g : ℝ) / 3 else 0 := by
    simpa only [H, hu] using integral_mark_sum_mul i j hi (N g)
  simp_rw [hInner]
  by_cases h : i = j
  · simp only [h, if_true]
    simp_rw [div_eq_mul_inv]
    rw [integral_mul_const, ← integral_map (measurable_count t).aemeasurable
      (measurable_of_countable (fun n : ℕ => (n : ℝ))).aestronglyMeasurable]
    let r : ℝ≥0 := ⟨3 * t, by positivity⟩
    have hNmap : gapLaw.map N = poissonMeasure r := map_count_eq_poisson ht
    rw [hNmap, OrientedLines.Analysis.poisson_integral_count]
    change (3 * t) * 3⁻¹ = t
    ring
  · simp [h]

private noncomputable def scaledCoordinate (T : ℝ≥0) (i : Axis)
    (p : Environment 1 × WalkSpace) : ℝ :=
  scaledPath (spatialScale LineModel.one.dfix LineModel.one.logExponent T) T p.2 1 i

private theorem covariance_scaledCoordinate (T : ℝ≥0) (i j : Axis) :
    cov[scaledCoordinate T i, scaledCoordinate T j; annealedLaw 1 0] =
      (spatialScale LineModel.one.dfix LineModel.one.logExponent T i)⁻¹ *
        ((spatialScale LineModel.one.dfix LineModel.one.logExponent T j)⁻¹ *
        (∫ p : Environment 1 × WalkSpace,
          (continuousPath 0 p.2 T i : ℝ) * (continuousPath 0 p.2 T j : ℝ) ∂annealedLaw 1 0)) := by
  have h (k : Axis) : scaledCoordinate T k = fun p =>
      (spatialScale LineModel.one.dfix LineModel.one.logExponent T k)⁻¹ *
        (continuousPath 0 p.2 T k : ℝ) := by
    funext p
    simp [scaledCoordinate]
  rw [h i, h j]
  rw [covariance_const_mul_left, covariance_const_mul_right, covariance]
  simp only [integral_annealed_continuousPath T.coe_nonneg, sub_zero]

private theorem spatialScale_one_free (T : ℝ) (i : Axis) (hi : i ≠ 0) :
    spatialScale LineModel.one.dfix LineModel.one.logExponent T i = Real.sqrt T := by
  rw [spatialScale_one]
  fin_cases i <;> simp_all

private theorem covariance_scaledCoordinate_free {T : ℝ≥0} (hT : 0 < T)
    (i j : Axis) (hi : i ≠ 0) (hj : j ≠ 0) :
    cov[scaledCoordinate T i, scaledCoordinate T j; annealedLaw 1 0] =
      if i = j then 1 else 0 := by
  rw [covariance_scaledCoordinate, spatialScale_one_free _ _ hi, spatialScale_one_free _ _ hj,
    integral_free_mul_free T.coe_nonneg i j hi hj]
  split_ifs
  · have h : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hT)
    rw [← mul_assoc, ← pow_two, inv_pow, Real.sq_sqrt T.coe_nonneg]
    exact inv_mul_cancel₀ (by exact_mod_cast hT.ne')
  · simp

private theorem covariance_scaledCoordinate_mixed (T : ℝ≥0) (j : Axis) (hj : j ≠ 0) :
    cov[scaledCoordinate T 0, scaledCoordinate T j; annealedLaw 1 0] = 0 := by
  rw [covariance_scaledCoordinate, integral_axial_mul_free_eq_zero T.coe_nonneg j hj]
  simp

private theorem one_limitCoeff_square (i : Axis) :
    LineModel.one.limitCoeff i ^ 2 = if i = 0 then Real.pi⁻¹ else 1 := by
  rw [limitCoeff_one]
  fin_cases i
  · change (Real.pi ^ (-(1 / 2) : ℝ)) ^ 2 = Real.pi⁻¹
    have h := Real.rpow_mul Real.pi_pos.le (-(1 / 2 : ℝ)) 2
    rw [Real.rpow_two] at h
    rw [← h, show -(1 / 2 : ℝ) * 2 = -1 by norm_num, Real.rpow_neg_one]
  · norm_num
  · norm_num

private theorem covariance_one_scaledBrownian (M : StandardBrownianModel) (i j : Axis) :
    cov[fun w => M.scaledPath LineModel.one.limitCoeff w 1 i,
        fun w => M.scaledPath LineModel.one.limitCoeff w 1 j; M.P] =
      if i = j then (if i = 0 then Real.pi⁻¹ else 1) else 0 := by
  simp only [StandardBrownianModel.scaledPath_apply]
  rw [covariance_const_mul_left, covariance_const_mul_right, M.isStandard.covariance, min_self]
  by_cases h : i = j
  · subst j
    simp only [if_true, NNReal.coe_one, mul_one, ← pow_two, one_limitCoeff_square]
  · simp [h]

/-- In the one-direction case, every annealed covariance entry at time one
converges to the corresponding entry of the Brownian path in Theorem 1.1.
This establishes one-time second-moment matching, not convergence in law. -/
theorem oneDirection_annealed_scaled_covariance_tendsto (M : StandardBrownianModel) (i j : Axis) :
    Tendsto (fun T : ℝ≥0 =>
      cov[fun p : Environment 1 × WalkSpace =>
        scaledPath (spatialScale LineModel.one.dfix LineModel.one.logExponent T) T p.2 1 i,
      fun p : Environment 1 × WalkSpace =>
        scaledPath (spatialScale LineModel.one.dfix LineModel.one.logExponent T) T p.2 1 j;
      annealedLaw 1 0]) atTop
      (𝓝 cov[fun w => M.scaledPath LineModel.one.limitCoeff w 1 i,
        fun w => M.scaledPath LineModel.one.limitCoeff w 1 j; M.P]) := by
  rw [covariance_one_scaledBrownian]
  change Tendsto (fun T : ℝ≥0 =>
    cov[scaledCoordinate T i, scaledCoordinate T j; annealedLaw 1 0]) atTop _
  by_cases hi : i = 0
  · subst i
    by_cases hj : j = 0
    · subst j
      exact axial_annealed_scaled_covariance_tendsto
    · simp only [if_neg (Ne.symm hj)]
      exact tendsto_const_nhds.congr (fun T => (covariance_scaledCoordinate_mixed T j hj).symm)
  · by_cases hj : j = 0
    · subst j
      simp only [if_neg hi]
      refine tendsto_const_nhds.congr fun T => ?_
      rw [covariance_comm, covariance_scaledCoordinate_mixed T i hi]
    · simp only [if_neg hi]
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℝ≥0)] with T hT
      exact (covariance_scaledCoordinate_free (zero_lt_one.trans_le hT) i j hi hj).symm

end OrientedLines
