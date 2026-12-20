module

public import OrientedLines.Model.TransversePotential
import OrientedLines.Analysis.IIDHeadTail

/-!
# Occupation moments of nonnegative potentials on the transverse mark chain

The first-moment bound is iterated using the first mark and the iid tail.
This avoids ordering all tuples of observation times explicitly.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Set Filter OrientedLines.Analysis
open scoped ENNReal NNReal Topology
namespace OrientedLines

/-- The potential sampled by the negative transverse displacement. -/
noncomputable def markOccupation (V : TorusIndex 0 → ℝ) (x : TorusIndex 0)
    (N : ℕ) (m : ℕ → TransverseMark) : ℝ :=
  ∑ k ∈ Finset.range N, V (x - markPlaneState m k)

private theorem markPlaneState_prepend (b : TransverseMark × (ℕ → TransverseMark)) (n : ℕ) :
    markPlaneState (prependIID b) (n + 1) =
      transversePart 0 (transverseMarkJump b.1) + markPlaneState b.2 n := by
  rw [markPlaneState, Finset.sum_range_succ', markPlaneState]
  simp only [prependIID_zero, prependIID_succ, add_comm]

private theorem markOccupation_prepend (V : TorusIndex 0 → ℝ) (x : TorusIndex 0)
    (N : ℕ) (b : TransverseMark × (ℕ → TransverseMark)) :
    markOccupation V x (N+1) (prependIID b) =
      V x + markOccupation V (x - transversePart 0 (transverseMarkJump b.1)) N b.2 := by
  rw [markOccupation, Finset.sum_range_succ', markOccupation]
  have h0 : markPlaneState (prependIID b) 0 = 0 := by simp [markPlaneState]
  simp only [markPlaneState_prepend, h0, sub_zero, sub_add_eq_sub_sub, add_comm (V x)]

theorem measurable_markOccupation (V : TorusIndex 0 → ℝ) (x : TorusIndex 0) (N : ℕ) :
    Measurable (markOccupation V x N) :=
  Finset.measurable_sum _ fun n _ => (measurable_of_countable V).comp
    (measurable_const.sub (measurable_markPlaneState n))

private theorem markOccupation_bounds (V : TorusIndex 0 → ℝ) {B : ℝ}
    (hV : ∀ x, 0 ≤ V x) (hB : ∀ x, V x ≤ B) (x : TorusIndex 0) (N : ℕ) (m : ℕ → TransverseMark) :
    0 ≤ markOccupation V x N m ∧ markOccupation V x N m ≤ N * B := by
  unfold markOccupation
  constructor
  · exact Finset.sum_nonneg fun k _ => hV _
  · refine (Finset.sum_le_sum (g := fun _ => B) fun _ _ => hB _).trans_eq ?_
    simp [nsmul_eq_mul]

private theorem integral_markOccupation_pow_ite (V : TorusIndex 0 → ℝ) {B : ℝ}
    (hV : ∀ x, 0 ≤ V x) (hB : ∀ x, V x ≤ B) (x : TorusIndex 0) (N p : ℕ) :
    Integrable (fun m => (markOccupation V x N m)^p) markLaw := by
  refine Integrable.of_bound ((measurable_markOccupation V x N).pow_const _).aestronglyMeasurable
    ((N * B)^p) (Eventually.of_forall fun m => ?_)
  have hh := markOccupation_bounds V hV hB x N m
  rw [norm_pow, Real.norm_of_nonneg hh.1]
  exact pow_le_pow_left₀ hh.1 hh.2 _

private noncomputable def markOccupationMoment (V : TorusIndex 0 → ℝ)
    (x : TorusIndex 0) (N p : ℕ) : ℝ :=
  ∫ m, (markOccupation V x N m) ^ p ∂markLaw

private theorem markOccupationMoment_succ (V : TorusIndex 0 → ℝ) {B : ℝ}
    (hV : ∀ x, 0 ≤ V x) (hB : ∀ x, V x ≤ B) (x : TorusIndex 0) (N p : ℕ) :
    markOccupationMoment V x (N+1) p =
      ∫ b, ∫ m,
        (V x + markOccupation V (x - transversePart 0 (transverseMarkJump b)) N m) ^ p
        ∂markLaw ∂transverseMarkPMF.toMeasure := by
  let S := fun m => (markOccupation V x (N+1) m) ^ p
  let ν := transverseMarkPMF.toMeasure
  have h := (integral_markOccupation_pow_ite V hV hB x (N+1) p)
  have hmap : (ν.prod markLaw).map prependIID = markLaw := map_prod_prependIID ν
  have hm : MeasurePreserving prependIID (ν.prod markLaw) markLaw :=
    ⟨measurable_prependIID, hmap⟩
  have hi : Integrable (S ∘ prependIID) (ν.prod markLaw) :=
    hm.integrable_comp_of_integrable h
  calc
    _ = ∫ m, S m ∂(ν.prod markLaw).map prependIID := by rw [hmap]; rfl
    _ = ∫ p, (S ∘ prependIID) p ∂ν.prod markLaw :=
      integral_map measurable_prependIID.aemeasurable (hmap.symm ▸ h.aestronglyMeasurable)
    _ = _ := by rw [integral_prod _ hi]; simp only [Function.comp_apply, S, markOccupation_prepend, ν]

private theorem markOccupationMoment_mean_succ (V : TorusIndex 0 → ℝ) {B : ℝ}
    (hV : ∀ x, 0 ≤ V x) (hB : ∀ x, V x ≤ B) (x : TorusIndex 0) (N : ℕ) :
    markOccupationMoment V x (N+1) 1 =
      V x + ∫ b, markOccupationMoment V (x - transversePart 0 (transverseMarkJump b)) N 1
        ∂transverseMarkPMF.toMeasure := by
  rw [markOccupationMoment_succ V hV hB]
  have hi (b : TransverseMark) :
      Integrable (markOccupation V (x - transversePart 0 (transverseMarkJump b)) N) markLaw := by
    simpa only [pow_one] using
      integral_markOccupation_pow_ite V hV hB (x - transversePart 0 (transverseMarkJump b)) N 1
  simp_rw [pow_one, integral_add (integrable_const _) (hi _), integral_const]
  have hJ : Integrable (fun b => markOccupationMoment V (x - transversePart 0 (transverseMarkJump b)) N 1)
      transverseMarkPMF.toMeasure := by
    refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (N * B)
      (Eventually.of_forall fun b => ?_)
    rw [markOccupationMoment]
    refine (norm_integral_le_of_norm_le_const (C := (N : ℝ) * B) ?_).trans_eq (by simp)
    exact Eventually.of_forall fun m => by
      simp only [pow_one, Real.norm_of_nonneg (markOccupation_bounds V hV hB _ _ _).1]
      exact (markOccupation_bounds V hV hB _ _ _).2
  simp only [probReal_univ, one_smul]
  have he (b : TransverseMark) : (∫ m, markOccupation V (x - transversePart 0 (transverseMarkJump b)) N m
      ∂markLaw) = markOccupationMoment V (x - transversePart 0 (transverseMarkJump b)) N 1 := by
    simp [markOccupationMoment]
  simp_rw [he]
  rw [integral_add (integrable_const _) hJ, integral_const, probReal_univ, one_smul]

private theorem pow_succ_sub_pow_succ_le (p : ℕ) {a b : ℝ} (hb : 0 ≤ b) (hba : b ≤ a) :
    a ^ (p+1) - b ^ (p+1) ≤ ((p : ℝ)+1) * (a-b) * a ^ p := by
  induction p with
  | zero => simp
  | succ p ih =>
    have ha : 0 ≤ a := hb.trans hba
    have hab : 0 ≤ a-b := sub_nonneg.mpr hba
    calc
      _ = a * (a ^ (p+1) - b ^ (p+1)) + (a-b) * b ^ (p+1) := by
        rw [pow_succ a (p+1), pow_succ b (p+1)]; ring
      _ ≤ a * (((p : ℝ)+1) * (a-b) * a ^ p) + (a-b) * b ^ (p+1) :=
        add_le_add_left (mul_le_mul_of_nonneg_left ih ha) _
      _ ≤ a * (((p : ℝ)+1) * (a-b) * a ^ p) + (a-b) * a ^ (p+1) :=
        add_le_add_right (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb hba _) hab) _
      _ = _ := by rw [Nat.cast_succ, pow_succ a p]; ring

private theorem integrable_finite_mark (F : TransverseMark → ℝ) :
    Integrable F transverseMarkPMF.toMeasure := by
  obtain ⟨C, hC⟩ := (Set.finite_range fun b => ‖F b‖).bddAbove
  exact Integrable.of_bound (measurable_of_countable F).aestronglyMeasurable C
    (Eventually.of_forall fun b => hC (Set.mem_range_self b))

private theorem markOccupationMoment_succ_le (V : TorusIndex 0 → ℝ) {B : ℝ}
    (hV : ∀ x, 0 ≤ V x) (hB : ∀ x, V x ≤ B) (x : TorusIndex 0) (N p : ℕ) :
    markOccupationMoment V x (N+1) (p+1) ≤
      (∫ b, markOccupationMoment V (x - transversePart 0 (transverseMarkJump b)) N (p+1)
        ∂transverseMarkPMF.toMeasure) +
      ((p : ℝ)+1) * V x * markOccupationMoment V x (N+1) p := by
  let y (b : TransverseMark) := x - transversePart 0 (transverseMarkJump b)
  let Z (b : TransverseMark) (m : ℕ → TransverseMark) := markOccupation V (y b) N m
  let W (b : TransverseMark) (m : ℕ → TransverseMark) := V x + Z b m
  have hIW (b : TransverseMark) (r : ℕ) :
      Integrable (fun m => W b m ^ r) markLaw := by
    have hMa : Measurable (W b) := measurable_const.add (measurable_markOccupation V _ N)
    refine Integrable.of_bound (hMa.pow_const _).aestronglyMeasurable ((V x + N * B)^r)
      (Eventually.of_forall fun m => ?_)
    have ha := markOccupation_bounds V hV hB (y b) N m
    have hz : 0 ≤ W b m := add_nonneg (hV _) ha.1
    rw [norm_pow, Real.norm_of_nonneg hz]
    exact pow_le_pow_left₀ hz (add_le_add_right ha.2 _) _
  have hUZ (b : TransverseMark) : Integrable (fun m => Z b m ^ (p+1)) markLaw :=
    integral_markOccupation_pow_ite V hV hB (y b) N (p+1)
  let C : ℝ := ((p : ℝ)+1) * V x
  have hi (b : TransverseMark) :
      (∫ m, W b m ^ (p+1) ∂markLaw) ≤
        (∫ m, Z b m ^ (p+1) ∂markLaw) + C * ∫ m, W b m ^ p ∂markLaw := by
    rw [← integral_const_mul, ← integral_add (hUZ b) ((hIW b p).const_mul C)]
    apply integral_mono (hIW b (p+1)) ((hUZ b).add ((hIW b p).const_mul C))
    intro m
    have hz := (markOccupation_bounds V hV hB (y b) N m).1
    have hw : Z b m ≤ W b m := le_add_of_nonneg_left (hV x)
    have h := pow_succ_sub_pow_succ_le p hz hw
    have hδ : W b m - Z b m = V x := by dsimp [W]; ring
    rw [hδ] at h
    change W b m ^ (p+1) ≤ markOccupation V (y b) N m ^ (p+1) + C * W b m ^ p
    dsimp only [C]
    linarith only [h]
  rw [markOccupationMoment_succ V hV hB x N (p+1), markOccupationMoment_succ V hV hB x N p]
  change (∫ b, ∫ m, W b m ^ (p+1) ∂markLaw ∂transverseMarkPMF.toMeasure) ≤
    (∫ b, ∫ m, Z b m ^ (p+1) ∂markLaw ∂transverseMarkPMF.toMeasure) +
      C * ∫ b, ∫ m, W b m ^ p ∂markLaw ∂transverseMarkPMF.toMeasure
  rw [← integral_const_mul, ← integral_add (integrable_finite_mark _)
    ((integrable_finite_mark _).const_mul C)]
  exact integral_mono (integrable_finite_mark _) (integrable_finite_mark _) hi

private theorem markOccupationMoment_one_mono (V : TorusIndex 0 → ℝ) {B : ℝ}
    (hV : ∀ x, 0 ≤ V x) (hB : ∀ x, V x ≤ B) (x : TorusIndex 0) {n N : ℕ} (hn : n ≤ N) :
    markOccupationMoment V x n 1 ≤ markOccupationMoment V x N 1 := by
  refine integral_mono (integral_markOccupation_pow_ite V hV hB x n 1)
    (integral_markOccupation_pow_ite V hV hB x N 1) fun m => ?_
  simp only [pow_one, markOccupation]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr hn)
    (fun _ _ _ => hV _)

/-- Kac-type moment bound for occupation sums of a nonnegative bounded
transverse potential, using a uniform first-moment bound up to the horizon. -/
theorem markOccupation_pow_le_of_uniform_mean (V : TorusIndex 0 → ℝ) {B H : ℝ}
    (hV : ∀ x, 0 ≤ V x) (hB : ∀ x, V x ≤ B) (hH : 0 ≤ H)
    (N : ℕ) (hMean : ∀ x, (∫ m, markOccupation V x N m ∂markLaw) ≤ H)
    (p : ℕ) (x : TorusIndex 0) :
    (∫ m, (markOccupation V x N m) ^ (p+1) ∂markLaw) ≤
      ((p+1).factorial : ℝ) * H ^ (p+1) := by
  have hMeanAll (x : TorusIndex 0) (n : ℕ) (hn : n ≤ N) :
      markOccupationMoment V x n 1 ≤ H :=
    (markOccupationMoment_one_mono V hV hB x hn).trans (by
      change (∫ m, markOccupation V x N m ^ 1 ∂markLaw) ≤ H
      simpa only [pow_one] using hMean x)
  have hBound (p : ℕ) (n : ℕ) (hn : n ≤ N) (x : TorusIndex 0) :
      markOccupationMoment V x n (p+1) ≤
        ((p+1).factorial : ℝ) * H ^ p * markOccupationMoment V x n 1 := by
    induction p generalizing n x with
    | zero => simp
    | succ p ih =>
      induction n generalizing x with
      | zero => simp [markOccupationMoment, markOccupation]
      | succ n inext =>
        let C : ℝ := ((p+2).factorial : ℝ) * H ^ (p+1)
        have hC : 0 ≤ C := by dsimp [C]; positivity
        have hpart (b : TransverseMark) :
            markOccupationMoment V (x - transversePart 0 (transverseMarkJump b)) n (p+2) ≤
              C * markOccupationMoment V (x - transversePart 0 (transverseMarkJump b)) n 1 :=
          inext (by omega) _
        have hp0 : 0 ≤ ((p+1).factorial : ℝ) * H ^ p := by positivity
        have hPrev : markOccupationMoment V x (n+1) (p+1) ≤ ((p+1).factorial : ℝ) * H ^ (p+1) := by
          exact (ih (n+1) hn x).trans ((mul_le_mul_of_nonneg_left (hMeanAll x (n+1) hn) hp0).trans_eq
            (by rw [pow_succ, mul_assoc]))
        have hF : ((p+1 : ℕ) : ℝ) + 1 = (p : ℝ) + 2 := by push_cast; ring
        have heq : ((p : ℝ) + 2) * ((p+1).factorial : ℝ) =
            ((p+2).factorial : ℝ) := by
          have h := congrArg (fun m : ℕ => (m : ℝ)) (Nat.factorial_succ (p+1))
          simpa only [Nat.cast_mul, Nat.cast_succ, Nat.cast_add, Nat.cast_one, add_assoc,
            one_add_one_eq_two, Nat.cast_ofNat] using h.symm
        have hIntro := markOccupationMoment_succ_le V hV hB x n (p+1)
        change markOccupationMoment V x (n+1) (p+2) ≤ C * markOccupationMoment V x (n+1) 1
        refine hIntro.trans ?_
        rw [hF, markOccupationMoment_mean_succ V hV hB, mul_add, add_comm (C * V x), ← integral_const_mul]
        apply add_le_add
        · exact integral_mono (integrable_finite_mark _) (integrable_finite_mark _) hpart
        · have hV' : 0 ≤ ((p : ℝ)+2) * V x := mul_nonneg (by positivity) (hV x)
          refine (mul_le_mul_of_nonneg_left hPrev hV').trans_eq ?_
          dsimp only [C]
          rw [← heq]
          ring
  refine (hBound p N le_rfl x).trans ?_
  exact (mul_le_mul_of_nonneg_left (hMeanAll x N le_rfl) (by positivity)).trans_eq
    (by rw [pow_succ, mul_assoc])

end OrientedLines
