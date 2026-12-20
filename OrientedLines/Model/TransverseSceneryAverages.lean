module

public import OrientedLines.Model.TransverseReturnFourier
public import OrientedLines.Model.MultiplierField
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.NumberTheory.Harmonic.Bounds

/-!
# Sampling scenery along the actual transverse mark chain

The walk's transverse displacement is independent of the entire scenery.
Consequently a spatial upper correlation profile yields a temporal upper
bound by the uniform transverse heat estimate.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Set Filter
open scoped ENNReal NNReal
namespace OrientedLines

/-- Position in the transverse plane after the first (n) original marks. -/
def markPlaneState (m : ℕ → TransverseMark) (n : ℕ) : TorusIndex 0 :=
  ∑ k ∈ Finset.range n, transversePart 0 (transverseMarkJump (m k))

/-- This embedding fills in the omitted axial entry with zero. -/
def liftMarkPlane (x : TorusIndex 0) : Lattice := ((transverseEquiv 0).symm x).1

theorem transversePart_liftMarkPlane (x : TorusIndex 0) : transversePart 0 (liftMarkPlane x) = x :=
  (transverseEquiv 0).apply_symm_apply x

theorem liftMarkPlane_add (x y : TorusIndex 0) :
    liftMarkPlane (x + y) = liftMarkPlane x + liftMarkPlane y := by
  funext j
  by_cases h : j = 0 <;> simp [liftMarkPlane, transverseEquiv, h]

theorem markPlaneState_add (m : ℕ → TransverseMark) (k n : ℕ) :
    markPlaneState m (k + n) =
      markPlaneState m k + markPlaneState (fun j => m (k + j)) n := by
  rw [markPlaneState, Finset.sum_range_add]
  rfl

theorem measurable_markPlaneState (n : ℕ) :
    Measurable (fun m => markPlaneState m n) :=
  Finset.measurable_sum _ fun k _ =>
    (measurable_of_countable (transversePart 0 ∘ transverseMarkJump)).comp (measurable_pi_apply k)

noncomputable abbrev markLaw : Measure (ℕ → TransverseMark) :=
  Measure.infinitePi fun _ : ℕ => transverseMarkPMF.toMeasure

private theorem markPlaneState_map_mass (n : ℕ) (x : TorusIndex 0) :
    (markLaw.map (fun m => markPlaneState m n)).real {x} = transverseMarkMass n x := by
  rw [measureReal_def, Measure.map_apply (measurable_markPlaneState n) (measurableSet_singleton _)]
  congr 2
  ext m
  simp only [Set.mem_preimage, Set.mem_singleton_iff, mem_ofPred_eq]
  have h : markPlaneState m n = fun j : {j : Axis // j ≠ 0} =>
      ∑ k ∈ Finset.range n, transverseMarkJump (m k) j.1 := by
    funext j
    simp only [markPlaneState, Finset.sum_apply, transversePart]
  rw [h]

/-- The scenery sampled by the transverse mark path under the independent
product of the environment and mark laws. -/
noncomputable def markScenery (f : EnvL2 1) (n : ℕ)
    (p : Environment 1 × (ℕ → TransverseMark)) : ℝ :=
  f (translate (liftMarkPlane (markPlaneState p.2 n)) p.1)

private theorem measurable_markTranslate (n : ℕ) :
    Measurable (fun p : Environment 1 × (ℕ → TransverseMark) =>
      translate (liftMarkPlane (markPlaneState p.2 n)) p.1) := by
  have h : Measurable (fun p : Environment 1 × Lattice => translate p.2 p.1) :=
    measurable_from_prod_countable_left measurable_translate
  exact h.comp (measurable_fst.prodMk
    (((measurable_of_countable liftMarkPlane).comp (measurable_markPlaneState n)).comp
      measurable_snd))

private theorem map_markTranslate (n : ℕ) :
    ((environmentLaw 1).prod markLaw).map (fun p =>
      translate (liftMarkPlane (markPlaneState p.2 n)) p.1) = environmentLaw 1 := by
  ext A hA
  rw [Measure.map_apply (measurable_markTranslate n) hA, Measure.prod_apply_symm]
  · have h (m : ℕ → TransverseMark) :
        environmentLaw 1 ((fun ω : Environment 1 => (ω, m)) ⁻¹'
          ((fun p : Environment 1 × (ℕ → TransverseMark) =>
            translate (liftMarkPlane (markPlaneState p.2 n)) p.1) ⁻¹' A)) =
          environmentLaw 1 A := by
      let x := liftMarkPlane (markPlaneState m n)
      change environmentLaw 1 (translate x ⁻¹' A) = _
      rw [← Measure.map_apply (measurable_translate x) hA,
        (measurePreserving_translate x).map_eq]
    simp_rw [h]
    simp
  · exact hA.preimage (measurable_markTranslate n)

theorem memLp_markScenery_of_memLp (f : EnvL2 1) {p : ℝ≥0∞}
    (hf : MemLp f p (environmentLaw 1)) (n : ℕ) :
    MemLp (markScenery f n) p ((environmentLaw 1).prod markLaw) := by
  have h : MeasurePreserving (fun p => translate (liftMarkPlane (markPlaneState p.2 n)) p.1)
      ((environmentLaw 1).prod markLaw) (environmentLaw 1) :=
    ⟨measurable_markTranslate n, map_markTranslate n⟩
  exact hf.comp_measurePreserving h

theorem memLp_markScenery (f : EnvL2 1) (n : ℕ) :
    MemLp (markScenery f n) 2 ((environmentLaw 1).prod markLaw) :=
  memLp_markScenery_of_memLp f (Lp.memLp f) n

private theorem integral_translated_mul (f : EnvL2 1) (x y : Lattice) :
    (∫ ω, f (translate x ω) * f (translate (x + y) ω) ∂environmentLaw 1) =
      inner ℝ (transLp y f) f := by
  let F : Environment 1 → ℝ := fun ω => f ω * f (translate y ω)
  have hy := measurePreserving_translate (dfix := 1) y
  have hF : AEStronglyMeasurable F (environmentLaw 1) :=
    (Lp.aestronglyMeasurable f).mul ((Lp.aestronglyMeasurable f).comp_measurePreserving hy)
  have hx := measurePreserving_translate (dfix := 1) x
  have heq (ω : Environment 1) :
      f (translate x ω) * f (translate (x+y) ω) = F (translate x ω) := by
    dsimp only [F]
    rw [translate_translate, add_comm x y]
  simp_rw [heq]
  rw [← integral_map hx.measurable.aemeasurable (hx.map_eq.symm ▸ hF), hx.map_eq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_transLp y f] with ω hω
  simp [F, hω]

private theorem measurable_corr (f : EnvL2 1) :
    Measurable (fun k : TorusIndex 0 => inner ℝ (transLp (liftMarkPlane k) f) f) :=
  measurable_of_countable _

/-- The two-time scenery product is the spatial correlation averaged
against the transverse displacement law for the time difference. -/
theorem integral_markScenery_mul (f : EnvL2 1) (k n : ℕ) :
    (∫ p, markScenery f k p * markScenery f (k+n) p ∂(environmentLaw 1).prod markLaw) =
      ∫ m, inner ℝ (transLp (liftMarkPlane (markPlaneState m n)) f) f ∂markLaw := by
  have hi := (memLp_markScenery f k).integrable_mul (memLp_markScenery f (k+n))
  let C : TorusIndex 0 → ℝ := fun x => inner ℝ (transLp (liftMarkPlane x) f) f
  let G : (ℕ → TransverseMark) → ℝ := fun m => C (markPlaneState m n)
  have hG : Measurable G := (measurable_corr f).comp (measurable_markPlaneState n)
  change (∫ p, (markScenery f k * markScenery f (k + n)) p ∂(environmentLaw 1).prod markLaw) = _
  rw [integral_prod_symm _ hi]
  have heq (m : ℕ → TransverseMark) :
      (∫ ω, markScenery f k (ω,m) * markScenery f (k+n) (ω,m) ∂environmentLaw 1) =
        G (fun j => m (k + j)) := by
    simp only [markScenery, markPlaneState_add m k n, liftMarkPlane_add]
    exact integral_translated_mul f _ _
  simp only [Pi.mul_apply]
  simp_rw [heq]
  rw [← integral_map (measurable_pi_lambda _ fun j => measurable_pi_apply (k + j)).aemeasurable
    hG.aestronglyMeasurable, map_mark_shift]

/-- The upper bound for a two-time scenery product from a nonnegative
summable spatial correlation majorant. -/
theorem integral_markScenery_mul_upper (f : EnvL2 1)
    (H : TorusIndex 0 → ℝ) (hs : Summable H) (h0 : ∀ x, 0 ≤ H x)
    (hH : ∀ x, inner ℝ (transLp (liftMarkPlane x) f) f ≤ H x)
    (k n : ℕ) (hn : 0 < n) :
    (∫ p, markScenery f k p * markScenery f (k+n) p ∂(environmentLaw 1).prod markLaw) ≤
      ((3 * Real.pi) / (8 * n) + (1 / 3 : ℝ) ^ n) * ∑' x, H x := by
  let P := markLaw.map (fun m => markPlaneState m n)
  have : IsProbabilityMeasure P :=
    Measure.isProbabilityMeasure_map (measurable_markPlaneState n).aemeasurable
  let C : TorusIndex 0 → ℝ := fun x => inner ℝ (transLp (liftMarkPlane x) f) f
  have hCi : Integrable C P := by
    refine Integrable.of_bound (measurable_corr f).aestronglyMeasurable (‖f‖ ^ 2)
      (Filter.Eventually.of_forall fun x => ?_)
    change ‖inner ℝ (transLp (liftMarkPlane x) f) f‖ ≤ _
    exact (norm_inner_le_norm _ _).trans_eq (by rw [LinearIsometry.norm_map, pow_two])
  have hHi : Integrable H P := by
    refine Integrable.of_bound (measurable_of_countable H).aestronglyMeasurable (∑' x, H x)
      (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.norm_of_nonneg (h0 x)]
    exact hs.le_tsum x fun y _ => h0 y
  rw [integral_markScenery_mul, ← integral_map (measurable_markPlaneState n).aemeasurable
    (measurable_corr f).aestronglyMeasurable]
  change (∫ x, C x ∂P) ≤ _
  refine (integral_mono hCi hHi hH).trans ?_
  rw [integral_countable hHi]
  let B : ℝ := (3 * Real.pi) / (8 * n) + (1 / 3 : ℝ) ^ n
  have hS : Summable (fun x => B * H x) := hs.mul_left _
  have hp (x : TorusIndex 0) : 0 ≤ P.real {x} • H x :=
    smul_nonneg ENNReal.toReal_nonneg (h0 x)
  have hb (x : TorusIndex 0) : P.real {x} • H x ≤ B * H x := by
    rw [smul_eq_mul]
    exact mul_le_mul_of_nonneg_right
      ((markPlaneState_map_mass n x).trans_le (transverseMarkMass_le n hn x)) (h0 x)
  rw [← tsum_mul_left]
  exact (hS.of_nonneg_of_le hp hb).tsum_le_tsum hb hS

private theorem geometric_third_le_inv (n : ℕ) (hn : 0 < n) :
    (1 / 3 : ℝ) ^ n ≤ (n : ℝ)⁻¹ := by
  have hn3 : n ≤ 3 ^ n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      have h : 0 < (3 : ℕ) ^ n := by positivity
      omega
  have h : (n : ℝ) ≤ 3 ^ n := by exact_mod_cast hn3
  rw [one_div, inv_pow]
  exact inv_anti₀ (by exact_mod_cast hn) h

private theorem rangeInvSum_le (n : ℕ) (_hn : 0 < n) :
    (∑ k ∈ Finset.range n, ((k : ℝ) + 1)⁻¹) ≤ 1 + Real.log n := by
  have h : (∑ k ∈ Finset.range n, ((k : ℝ) + 1)⁻¹) = (harmonic n : ℝ) := by
    clear _hn
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, harmonic_succ, Rat.cast_add, Rat.cast_inv, ih]
      push_cast
      rfl
  rw [h]
  exact harmonic_le_one_add_log n

theorem sum_lag (n : ℕ) (A : ℝ) (B : ℕ → ℝ) :
    (∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
      if k = l then A else B (max k l - min k l)) =
      (n : ℝ) * A + 2 * ∑ l ∈ Finset.range n, ∑ j ∈ Finset.range l, B (j + 1) := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have heq : (∑ k ∈ Finset.range n, ∑ l ∈ Finset.range (n+1),
        if k = l then A else B (max k l - min k l)) =
        (∑ k ∈ Finset.range n, ∑ l ∈ Finset.range n,
          if k = l then A else B (max k l - min k l)) +
        ∑ k ∈ Finset.range n, B (n-k) := by
      simp_rw [Finset.sum_range_succ, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.1 hk
      rw [if_neg hk'.ne, max_eq_right hk'.le, min_eq_left hk'.le]
    have hlast :
        (∑ l ∈ Finset.range (n+1), if n = l then A else B (max n l - min n l)) =
          (∑ k ∈ Finset.range n, B (n-k)) + A := by
      rw [Finset.sum_range_succ, if_pos rfl]
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      have hk' := Finset.mem_range.1 hk
      rw [if_neg hk'.ne', max_eq_left hk'.le, min_eq_right hk'.le]
    have hreflect : (∑ k ∈ Finset.range n, B (n-k)) = ∑ j ∈ Finset.range n, B (j+1) := by
      rw [← Finset.sum_range_reflect (fun j => B (j + 1))]
      apply Finset.sum_congr rfl
      intro k hk
      congr 1
      have := Finset.mem_range.1 hk
      omega
    rw [heq, hlast, hreflect, ih, Finset.sum_range_succ, Nat.cast_succ]
    ring

/-- Upper spatial correlations and the planar heat bound imply an upper
bound for the second moment of a sum of scenery observations. -/
theorem integral_markScenery_sum_sq_le (f : EnvL2 1)
    (H : TorusIndex 0 → ℝ) (hs : Summable H) (h0 : ∀ x, 0 ≤ H x)
    (hH : ∀ x, inner ℝ (transLp (liftMarkPlane x) f) f ≤ H x) (N : ℕ) (hN : 0 < N) :
    (∫ p, (∑ k ∈ Finset.range N, markScenery f k p) ^ 2 ∂(environmentLaw 1).prod markLaw) ≤
      (N : ℝ) * ‖f‖ ^ 2 + 2 * N * (3 * Real.pi / 8 + 1) *
        (1 + Real.log N) * ∑' x, H x := by
  classical
  let C : ℝ := (3 * Real.pi / 8 + 1) * ∑' x, H x
  have hC : 0 ≤ C := mul_nonneg (by positivity) (show 0 ≤ ∑' x, H x from tsum_nonneg h0)
  let B (n : ℕ) : ℝ := C / n
  have hI (k l : ℕ) : Integrable (fun p => markScenery f k p * markScenery f l p)
      ((environmentLaw 1).prod markLaw) := (memLp_markScenery f k).integrable_mul (memLp_markScenery f l)
  have hl (k n : ℕ) (hn : 0 < n) :
      (∫ p, markScenery f k p * markScenery f (k+n) p ∂(environmentLaw 1).prod markLaw) ≤ B n := by
    refine (integral_markScenery_mul_upper f H hs h0 hH k n hn).trans ?_
    have h : (3 * Real.pi) / (8 * n) + (1 / 3 : ℝ) ^ n ≤ (3 * Real.pi / 8 + 1) / n := by
      have hg := geometric_third_le_inv n hn
      rw [add_div]
      refine add_le_add ?_ ?_
      · apply le_of_eq
        ring
      · simpa [one_div] using hg
    have hh := mul_le_mul_of_nonneg_right h (show 0 ≤ ∑' x, H x from tsum_nonneg h0)
    exact hh.trans_eq (by dsimp only [B, C]; ring)
  have hterm (k l : ℕ) :
      (∫ p, markScenery f k p * markScenery f l p ∂(environmentLaw 1).prod markLaw) ≤
        if k = l then ‖f‖ ^ 2 else B (max k l - min k l) := by
    rcases lt_trichotomy k l with h | rfl | h
    · rw [if_neg h.ne, max_eq_right h.le, min_eq_left h.le]
      simpa only [Nat.add_sub_of_le h.le] using hl k (l-k) (by omega)
    · rw [if_pos rfl]
      apply le_of_eq
      have he := integral_markScenery_mul f k 0
      simp only [add_zero, markPlaneState, Finset.range_zero, Finset.sum_empty] at he
      rw [he, show liftMarkPlane 0 = 0 by ext j; simp [liftMarkPlane, transverseEquiv],
        transLp_zero, real_inner_self_eq_norm_sq, integral_const]
      simp
    · rw [if_neg h.ne', max_eq_left h.le, min_eq_right h.le]
      simp_rw [mul_comm (markScenery f k _)]
      simpa only [Nat.add_sub_of_le h.le] using hl l (k-l) (by omega)
  simp_rw [pow_two, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => hI k l]
  simp_rw [integral_finsetSum _ fun l _ => hI _ l]
  have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) =>
    Finset.sum_le_sum fun l (_ : l ∈ Finset.range N) => hterm k l
  refine hsum.trans ?_
  rw [sum_lag]
  have hpartial (l : ℕ) (hl : l ∈ Finset.range N) :
      (∑ j ∈ Finset.range l, B (j+1)) ≤ C * (1 + Real.log N) := by
    simp only [B, Nat.cast_succ, div_eq_mul_inv, ← Finset.mul_sum]
    apply mul_le_mul_of_nonneg_left _ hC
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr
      (Finset.mem_range.1 hl).le) (fun _ _ _ => by positivity)).trans (rangeInvSum_le N hN)
  have hh := Finset.sum_le_sum hpartial
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hh
  calc
    _ ≤ (N : ℝ) * ‖f‖ ^ 2 + 2 * (N * (C * (1 + Real.log N))) := by gcongr
    _ = _ := by dsimp [C]; ring

private def markEnvShift (n : ℕ) (p : Environment 1 × (ℕ → TransverseMark)) :
    Environment 1 × (ℕ → TransverseMark) :=
  (translate (liftMarkPlane (markPlaneState p.2 n)) p.1, fun k => p.2 (n+k))

private theorem measurable_markEnvShift (n : ℕ) : Measurable (markEnvShift n) :=
  (measurable_markTranslate n).prodMk (measurable_pi_lambda _ fun k =>
    (measurable_pi_apply (n+k)).comp measurable_snd)

private theorem map_markEnvShift (n : ℕ) :
    ((environmentLaw 1).prod markLaw).map (markEnvShift n) = (environmentLaw 1).prod markLaw := by
  apply Measure.ext_prod
  intro A D hA hD
  rw [Measure.map_apply (measurable_markEnvShift n) (hA.prod hD), Measure.prod_prod,
    Measure.prod_apply_symm ((measurable_markEnvShift n) (hA.prod hD))]
  let K : Set (ℕ → TransverseMark) := (fun m => fun k => m (n+k)) ⁻¹' D
  have hKm : MeasurableSet K :=
    (measurable_pi_lambda _ fun k => measurable_pi_apply (n+k)) hD
  have hcurve (m : ℕ → TransverseMark) :
      environmentLaw 1 ((fun ω : Environment 1 => (ω,m)) ⁻¹' (markEnvShift n ⁻¹' (A ×ˢ D))) =
        K.indicator (fun _ => environmentLaw 1 A) m := by
    by_cases hm : m ∈ K
    · rw [indicator_of_mem hm]
      let c := liftMarkPlane (markPlaneState m n)
      have he : ((fun ω : Environment 1 => (ω,m)) ⁻¹' (markEnvShift n ⁻¹' (A ×ˢ D))) =
          translate c ⁻¹' A := by ext ω; change (_ ∈ A ∧ m ∈ K) ↔ _ ∈ A; simp [hm,c,markEnvShift]
      rw [he, ← Measure.map_apply (measurable_translate c) hA,
        (measurePreserving_translate c).map_eq]
    · rw [indicator_of_notMem hm]
      have he : ((fun ω : Environment 1 => (ω,m)) ⁻¹' (markEnvShift n ⁻¹' (A ×ˢ D))) = ∅ := by
        ext ω
        change (_ ∈ A ∧ m ∈ K) ↔ ω ∈ ∅
        simp [hm]
      rw [he, measure_empty]
  simp_rw [hcurve]
  rw [lintegral_indicator_const hKm _, ← Measure.map_apply (measurable_pi_lambda _ fun k =>
    measurable_pi_apply (n+k)) hD, map_mark_shift]

private theorem markScenery_add (f : EnvL2 1) (a b : ℕ)
    (p : Environment 1 × (ℕ → TransverseMark)) :
    markScenery f (a+b) p = markScenery f b (markEnvShift a p) := by
  simp only [markScenery, markEnvShift, markPlaneState_add p.2 a b, liftMarkPlane_add]
  rw [translate_translate, add_comm]

/-- Scenery sum moments on a fixed window agree with those at the origin
of the transverse jump chain. -/
theorem integral_markScenery_block_pow (f : EnvL2 1) (a N d : ℕ) :
    (∫ p, (∑ k ∈ Finset.range N, markScenery f (a+k) p) ^ d ∂(environmentLaw 1).prod markLaw) =
    ∫ p, (∑ k ∈ Finset.range N, markScenery f k p) ^ d ∂(environmentLaw 1).prod markLaw := by
  let H (p : Environment 1 × (ℕ → TransverseMark)) :=
    (∑ k ∈ Finset.range N, markScenery f k p) ^ d
  have hH : AEStronglyMeasurable H ((environmentLaw 1).prod markLaw) := by
    have h : AEStronglyMeasurable (fun p => ∑ k ∈ Finset.range N, markScenery f k p)
        ((environmentLaw 1).prod markLaw) :=
      Finset.aestronglyMeasurable_fun_sum _ fun k _ => (memLp_markScenery f k).aestronglyMeasurable
    exact (h.aemeasurable.pow_const d).aestronglyMeasurable
  simp_rw [markScenery_add f a]
  change (∫ p, H (markEnvShift a p) ∂_) = ∫ p, H p ∂_
  rw [← integral_map (measurable_markEnvShift a).aemeasurable ((map_markEnvShift a).symm ▸ hH),
    map_markEnvShift]

end OrientedLines
