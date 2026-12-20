module

public import OrientedLines.Model.OneDirectionVectorQV
import OrientedLines.Whitt.PartialSums
import Mathlib.Algebra.Order.Chebyshev

/-!
# Quenched joint limits on finite sets of skeleton times and axes

Each linear combination is one triangular martingale array. Its
predictable variance uses the mixed covariance of the original rewards
up to the earlier of the two times.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset Set
open scoped Topology NNReal
namespace OrientedLines

abbrev UnitTime := Icc (0 : ℝ) 1

theorem ae_quenched_vector_array_fourth {H : ℕ} (hH : 0 < H) :
    ∀ᵐ ω ∂environmentLaw 1, ∀ a : Axis,
      Tendsto (fun n => ∫ p, ∑ k ∈ Finset.range (axialArrayLength H n),
        (vectorMartingaleArray ω H a).d n k p ^ 4 ∂skeletonLaw ω 0) atTop (𝓝 0) := by
  apply ae_all_iff.2
  intro a
  by_cases ha : a = 0
  · subst a
    have ha' := ae_quenched_dyadicMartingaleArray_fourth 0 H (axialArrayScale H)
      (Real.sqrt_pos.2 (axialVarianceFactor_pos hH))
      (fun n => by
        unfold axialArrayScale axialDyadicScale
        gcongr
        exact le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_left (Nat.cast_nonneg _)))
    exact ha'
  · have hf := ae_quenched_dyadicMartingaleArray_fourth a H (freeArrayScale H)
      (Real.sqrt_pos.2 (show 0 < (H:ℝ) by positivity)) (fun n => by
        rw [freeArrayScale, Real.sqrt_mul (by positivity)])
    have hs : vectorArrayScale H a = freeArrayScale H := funext fun n => by
      simp only [vectorArrayScale,ha,if_false]
    simpa only [vectorMartingaleArray, hs] using hf

private theorem eventually_vectorLindeberg {H : ℕ} (hH : 0 < H) :
    ∀ᵐ ω ∂environmentLaw 1, ∀ a : Axis, ∀ ε, 0 < ε →
      TendstoInMeasure (skeletonLaw ω 0)
        (fun n => (vectorMartingaleArray ω H a).lindeberg n ε) atTop 0 := by
  filter_upwards [ae_quenched_vector_array_fourth hH] with ω hω a
  let A := vectorMartingaleArray ω H a
  exact A.lindeberg_of_sum_fourth
    (fun n k => integrable_of_measurable_prefix _ ((A.adapted n k).measurable.pow_const _)) (hω a)

theorem ae_quenched_vector_lindeberg {H : ℕ} (hH : 0 < H) :
    ∀ᵐ ω ∂environmentLaw 1, ∀ a : Axis, ∀ ε, 0 < ε →
      TendstoInMeasure (skeletonLaw ω 0)
        (fun n => (vectorMartingaleArray ω H a).lindeberg n ε) atTop 0 :=
  eventually_vectorLindeberg hH

section Weighted

variable {I : Type*} [Fintype I]

private noncomputable def gate (H : ℕ) (t : I → UnitTime) (c : I → ℝ) (n k : ℕ) (i : I) : ℝ :=
  if k < axialArrayPrefix H n (t i) then c i else 0

private noncomputable def weightedArray (ω : Environment 1) (H : ℕ)
    (a : I → Axis) (t : I → UnitTime) (c : I → ℝ) :
    Whitt.Scalar.MartDiffArray (skeletonLaw ω 0) where
  𝓕 := fun _ => skeletonFiltration
  k := axialArrayLength H
  d n k := fun p => ∑ i, gate H t c n k i * (vectorMartingaleArray ω H (a i)).d n k p
  memLp n k := memLp_finsetSum _ fun i _ => ((vectorMartingaleArray ω H (a i)).memLp n k).const_mul _
  adapted n k := Finset.stronglyMeasurable_fun_sum _ fun i _ =>
    ((vectorMartingaleArray ω H (a i)).adapted n k).const_mul _
  mgdiff n k := by
    let A i := vectorMartingaleArray ω H (a i)
    let f (i : I) := fun p => gate H t c n k i * (A i).d n k p
    have hf (i : I) : Integrable (f i) (skeletonLaw ω 0) :=
      (((A i).memLp n k).const_mul _).integrable one_le_two
    have he (i : I) : (skeletonLaw ω 0)[f i | skeletonFiltration k] =ᵐ[skeletonLaw ω 0] 0 := by
      refine (Whitt.Scalar.condExp_const_mul _ _).trans ?_
      filter_upwards [(A i).mgdiff n k] with p hp
      change ((skeletonLaw ω 0)[(A i).d n k | skeletonFiltration k]) p = (0 : Skeleton → ℝ) p at hp
      rw [hp]
      simp
    change (skeletonLaw ω 0)[fun p => ∑ i, f i p | skeletonFiltration k] =ᵐ[skeletonLaw ω 0] 0
    rw [show (fun p => ∑ i, f i p) = ∑ i, f i by funext p; simp only [Finset.sum_apply]]
    have h := condExp_finsetSum (s := Finset.univ) (f := f) (fun i _ => hf i) (skeletonFiltration k)
    filter_upwards [h, ae_all_iff.2 he] with p hp h0
    change ((skeletonLaw ω 0)[∑ i, f i | skeletonFiltration k]) p = 0
    simp only [hp, Finset.sum_apply, h0, Pi.zero_apply, Finset.sum_const_zero]

private theorem weightedArray_rowSum (ω : Environment 1) (H : ℕ)
    (a : I → Axis) (t : I → UnitTime) (c : I → ℝ) (n : ℕ) (p : Skeleton) :
    (weightedArray ω H a t c).rowSum n p =
      ∑ i, c i * ∑ k ∈ Finset.range (axialArrayPrefix H n (t i)),
        (vectorMartingaleArray ω H (a i)).d n k p := by
  simp only [weightedArray, Whitt.Scalar.MartDiffArray.rowSum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [gate, ite_mul, zero_mul, ← Finset.sum_filter, ← Finset.mul_sum]
  have hpre : axialArrayPrefix H n (t i) ≤ axialArrayLength H n := by
    unfold axialArrayPrefix
    simpa only [mul_one, Nat.floor_natCast] using
      Nat.floor_mono (mul_le_mul_of_nonneg_left (t i).2.2 (by positivity : 0 ≤ (axialArrayLength H n:ℝ)))
  have hf : (Finset.range (axialArrayLength H n)).filter
      (fun k => k < axialArrayPrefix H n (t i)) = Finset.range (axialArrayPrefix H n (t i)) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun h => ⟨h.trans_le hpre,h⟩⟩
  rw [hf]

private theorem weightedArray_condVar (ω : Environment 1) (H : ℕ)
    (a : I → Axis) (t : I → UnitTime) (c : I → ℝ) (n k : ℕ) :
    (weightedArray ω H a t c).condVar n k =ᵐ[skeletonLaw ω 0] fun p =>
      ∑ i, ∑ j, (gate H t c n k i * gate H t c n k j) * vectorCondCov ω H (a i) (a j) n k p := by
  let A i := vectorMartingaleArray ω H (a i)
  let P := skeletonLaw ω 0
  let F := skeletonFiltration k
  let g i := gate H t c n k i
  let f (i j : I) (p : Skeleton) := (g i * g j) * (A i).d n k p * (A j).d n k p
  have he : (fun p => (weightedArray ω H a t c).d n k p ^ 2) = fun p => ∑ i, ∑ j, f i j p := by
    funext p
    simp only [weightedArray, pow_two, Finset.sum_mul, Finset.mul_sum, A, f, g]
    apply Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hi (i j : I) : Integrable (f i j) P :=
    (((A i).memLp n k).const_mul _).integrable_mul ((A j).memLp n k)
  have h₁ := condExp_finsetSum (s := Finset.univ) (f := fun i => ∑ j, f i j)
    (fun i _ => integrable_finsetSum' _ (fun j _ => hi i j)) F
  have h₂ (i : I) := condExp_finsetSum (s := Finset.univ) (f := f i) (fun j _ => hi i j) F
  have h₃ (i j : I) : P[f i j | F] =ᵐ[P]
      fun p => (g i * g j) * vectorCondCov ω H (a i) (a j) n k p := by
    have hf : f i j = fun p => (g i * g j) * ((A i).d n k p * (A j).d n k p) := by
      funext p; unfold f; ring
    rw [hf]
    exact Whitt.Scalar.condExp_const_mul _ _
  rw [Whitt.Scalar.MartDiffArray.condVar, he,
    show (fun p => ∑ i, ∑ j, f i j p) = ∑ i, ∑ j, f i j by
      funext p; simp only [Finset.sum_apply]]
  filter_upwards [h₁, ae_all_iff.2 h₂, ae_all_iff.2 (fun i => ae_all_iff.2 (h₃ i))]
    with p h₁' h₂' h₃'
  change (P[∑ i, ∑ j, f i j | F]) p = _
  simp only [h₁', Finset.sum_apply, h₂', h₃', g]

private theorem weightedArray_predVar (ω : Environment 1) (H : ℕ)
    (a : I → Axis) (t : I → UnitTime) (c : I → ℝ) (n : ℕ) :
    (weightedArray ω H a t c).predVar n =ᵐ[skeletonLaw ω 0] fun p =>
      ∑ i, ∑ j, (c i*c j) * ∑ k ∈ Finset.range (axialArrayPrefix H n (min (t i).1 (t j).1)),
        vectorCondCov ω H (a i) (a j) n k p := by
  filter_upwards [ae_all_iff.2 (weightedArray_condVar ω H a t c n)] with p hp
  simp only [Whitt.Scalar.MartDiffArray.predVar, hp]
  change (∑ k ∈ Finset.range (axialArrayLength H n), ∑ i, ∑ j, _) = _
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hpre : axialArrayPrefix H n (min (t i).1 (t j).1) ≤ axialArrayLength H n := by
    unfold axialArrayPrefix
    simpa only [mul_one, Nat.floor_natCast] using
      Nat.floor_mono (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (t i).2.2)
        (by positivity : 0 ≤ (axialArrayLength H n:ℝ)))
  simp only [gate, ite_mul, mul_ite, zero_mul, mul_zero, ← ite_and, ← Finset.sum_filter, ← Finset.mul_sum]
  have hmin : axialArrayPrefix H n (min (t i).1 (t j).1) =
      min (axialArrayPrefix H n (t j).1) (axialArrayPrefix H n (t i).1) := by
    unfold axialArrayPrefix
    rw [mul_min_of_nonneg _ _ (by positivity), Nat.floor_mono.map_min, min_comm]
  have hf : (Finset.range (axialArrayLength H n)).filter
      (fun k => k < axialArrayPrefix H n (t j).1 ∧ k < axialArrayPrefix H n (t i).1) =
        Finset.range (axialArrayPrefix H n (min (t i).1 (t j).1)) := by
    ext k
    rw [Finset.mem_filter, Finset.mem_range, Finset.mem_range, hmin, lt_min_iff]
    exact ⟨And.right, fun h => ⟨((lt_min_iff.2 h).trans_le (hmin ▸ hpre)),h⟩⟩
  rw [hf]

private theorem fourth_sum_bound (f : I → ℝ) :
    (∑ i, f i)^4 ≤ (Fintype.card I : ℝ)^3 * ∑ i, f i ^ 4 := by
  have h := pow_sum_le_card_mul_sum_pow (s := Finset.univ) (f := fun i => |f i|)
    (fun i _ => abs_nonneg (f i)) 3
  have habs (x : ℝ) : |x|^4 = x^4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  simp only [Finset.card_univ, habs] at h
  rw [← habs]
  exact (pow_le_pow_left₀ (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) 4).trans h

private theorem weightedArray_lindeberg (ω : Environment 1) (H : ℕ)
    (a : I → Axis) (t : I → UnitTime) (c : I → ℝ)
    (h4 : ∀ j : Axis, Tendsto (fun n => ∫ p, ∑ k ∈ Finset.range (axialArrayLength H n),
      (vectorMartingaleArray ω H j).d n k p ^ 4 ∂skeletonLaw ω 0) atTop (𝓝 0)) :
    ∀ ε, 0 < ε → TendstoInMeasure (skeletonLaw ω 0)
      (fun n => (weightedArray ω H a t c).lindeberg n ε) atTop 0 := by
  let B := weightedArray ω H a t c
  let P := skeletonLaw ω 0
  have hB (n k : ℕ) : Integrable (fun p => B.d n k p ^ 4) P :=
    integrable_of_measurable_prefix _ ((B.adapted n k).measurable.pow_const _)
  apply B.lindeberg_of_sum_fourth hB
  let A i := vectorMartingaleArray ω H (a i)
  have hAi (i : I) (n k : ℕ) : Integrable (fun p => (A i).d n k p ^ 4) P :=
    integrable_of_measurable_prefix _ (((A i).adapted n k).measurable.pow_const _)
  have hh (i : I) := (tendsto_const_nhds (x := (c i)^4)).mul (h4 (a i))
  simp only [mul_zero] at hh
  have hs := ((tendsto_const_nhds (x := (Fintype.card I : ℝ)^3)).mul
    (tendsto_finsetSum Finset.univ (fun i _ => hh i)))
  simp only [Finset.sum_const_zero, mul_zero] at hs
  refine squeeze_zero (fun n => integral_nonneg fun p => Finset.sum_nonneg fun _ _ => by positivity)
    (fun n => ?_) hs
  change _ ≤ (Fintype.card I : ℝ)^3 *
    ∑ i, c i^4 * ∫ p, ∑ k ∈ Finset.range (axialArrayLength H n), (A i).d n k p ^ 4 ∂P
  simp_rw [← integral_const_mul]
  rw [← integral_finsetSum _ (fun i _ =>
    (integrable_finsetSum _ (fun k _ => hAi i n k)).const_mul _)]
  rw [← integral_const_mul]
  refine integral_mono (integrable_finsetSum _ fun k _ => hB n k)
    ((integrable_finsetSum _ fun i _ => (integrable_finsetSum _ fun k _ => hAi i n k).const_mul _).const_mul _) ?_
  intro p
  simp only [B, weightedArray]
  calc
    _ ≤ ∑ k ∈ Finset.range (axialArrayLength H n), (Fintype.card I : ℝ)^3 *
        ∑ i, (gate H t c n k i * (A i).d n k p)^4 :=
      Finset.sum_le_sum fun k _ => fourth_sum_bound _
    _ ≤ ∑ k ∈ Finset.range (axialArrayLength H n), (Fintype.card I : ℝ)^3 *
        ∑ i, c i^4 * (A i).d n k p ^ 4 := by
      apply Finset.sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Finset.sum_le_sum
      intro i hi
      rw [mul_pow]
      refine mul_le_mul_of_nonneg_right ?_ (by positivity)
      unfold gate
      split_ifs with hhgate
      · rfl
      · simp only [zero_pow (by decide : (4:ℕ) ≠ 0)]; positivity
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_comm]; simp_rw [← Finset.mul_sum]

/-- Quenched joint finite-dimensional convergence of corrected skeleton sums,
including cross-time and cross-coordinate distributions. -/
theorem ae_quenched_vector_partialSums (M : StandardBrownianModel) {H : ℕ} (hH : 0 < H) :
    ∀ᵐ ω ∂environmentLaw 1, ∀ (I : Finset (Axis × UnitTime)),
      TendstoInDistribution
        (fun n p (i : I) => ∑ k ∈ Finset.range (axialArrayPrefix H n i.1.2),
          (vectorMartingaleArray ω H i.1.1).d n k p)
        atTop (fun w (i : I) => brownianUnitPath M i.1.1 w i.1.2)
        (fun _ => skeletonLaw ω 0) M.P := by
  filter_upwards [ae_quenched_vector_predictable_covariance hH,
    ae_quenched_vector_array_fourth hH] with ω hcov h4 I
  let a (i : I) := i.1.1
  let t (i : I) := i.1.2
  let τ (i : I) : ℝ≥0 := ⟨(t i).1,(t i).2.1⟩
  let Y (i : I) := M.B (a i) (τ i)
  change TendstoInDistribution _ atTop (fun w (i : I) => Y i w) _ _
  have hG : IsGaussianProcess Y M.P := M.isStandard.gaussian.comp_right (fun i => (a i,τ i))
  have h0 (i : I) : M.P[Y i] = 0 := M.isStandard.mean _ _
  refine Whitt.tendstoInDistribution_of_gaussian_linear_combinations hG h0 fun c => ?_
  let B := weightedArray ω H a t c
  have hrow : (fun n p => ∑ i, c i * ∑ k ∈ Finset.range (axialArrayPrefix H n (t i)),
      (vectorMartingaleArray ω H (a i)).d n k p) = B.rowSum := by
    funext n p
    exact (weightedArray_rowSum ω H a t c n p).symm
  change TendstoInDistribution (fun n p => ∑ i, c i * ∑ k ∈ Finset.range (axialArrayPrefix H n (t i)),
    (vectorMartingaleArray ω H (a i)).d n k p) atTop id _ _
  rw [hrow]
  have hlim := Whitt.tendstoInMeasure_finiteSum fun i : I =>
    Whitt.tendstoInMeasure_finiteSum fun j : I =>
      Whitt.tendstoInMeasure_scale
        (hcov (a i) (a j) (min (t i).1 (t j).1) (le_min (t i).2.1 (t j).2.1)) (c i * c j)
  have hVar (i j : I) : cov[Y i, Y j; M.P] =
      if a i = a j then min (t i).1 (t j).1 else 0 := M.isStandard.covariance _ _ _ _
  have hv := (Whitt.gaussian_linear_combination hG h0 c).1
  simp_rw [hVar] at hv ⊢
  exact B.mart_clt hv
    ⟨measurable_id.aemeasurable, Measure.map_id⟩
    (hlim.congr_left fun n => (weightedArray_predVar ω H a t c n).symm)
    (weightedArray_lindeberg ω H a t c h4)

end Weighted
end OrientedLines
