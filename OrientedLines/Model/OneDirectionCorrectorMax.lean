module

public import OrientedLines.Model.OneDirectionMoments
public import OrientedLines.Model.Walk
import OrientedLines.Model.EnvironmentChain
import OrientedLines.Model.ExponentialClock
import OrientedLines.Model.PathMoments
import OrientedLines.Model.WalkLaw
import OrientedLines.Analysis.PoissonPairPolynomial
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# A maximal bound for the corrector along the actual walk

Stationarity at each jump and a deterministic cap on the number of jumps
give the bound without a spatial stopping argument.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Set Filter OrientedLines.Analysis
open scoped ENNReal NNReal
namespace OrientedLines

variable {dfix : ℕ}

theorem map_annealedSkeleton (z : Lattice) :
    (annealedLaw dfix z).map (Prod.map id Prod.snd) = annealedSkeletonLaw dfix z := by
  rw [annealedLaw, ← Measure.compProd_map measurable_snd, annealedSkeletonLaw]
  congr 1
  ext ω S hS
  rw [Kernel.map_apply _ measurable_snd, quenchedKernel_apply, quenched_snd,
    skeletonKernel_apply]

/-- The environment seen at the (k)-th jump under the full annealed law. -/
def annealedEnvAtJump (k : ℕ) (p : Environment dfix × WalkSpace) : Environment dfix :=
  translate (walkState 0 p.2.2 k) p.1

theorem measurable_annealedEnvAtJump (k : ℕ) :
    Measurable (annealedEnvAtJump (dfix := dfix) k) := by
  have h : Measurable (fun p : Environment dfix × Lattice => translate p.2 p.1) :=
    measurable_from_prod_countable_left measurable_translate
  exact h.comp (measurable_fst.prodMk ((measurable_walkState 0 k).comp
    (measurable_snd.comp measurable_snd)))

theorem map_annealedEnvAtJump (k : ℕ) :
    (annealedLaw dfix 0).map (annealedEnvAtJump k) = environmentLaw dfix := by
  let f : Environment dfix × (ℕ → Choice) → Environment dfix :=
    fun p => translate (walkState 0 p.2 k) p.1
  have h : Measurable (fun p : Environment dfix × Lattice => translate p.2 p.1) :=
    measurable_from_prod_countable_left measurable_translate
  have hf : Measurable f :=
    h.comp (measurable_fst.prodMk ((measurable_walkState 0 k).comp measurable_snd))
  change (annealedLaw dfix 0).map (f ∘ Prod.map id Prod.snd) = _
  rw [← Measure.map_map hf (measurable_id.prodMap measurable_snd), map_annealedSkeleton]
  ext S hS
  rw [Measure.map_apply hf hS]
  have leftFinite : annealedSkeletonLaw dfix 0 (f ⁻¹' S) ≠ ∞ := measure_ne_top _ _
  have rightFinite : environmentLaw dfix S ≠ ∞ := measure_ne_top _ _
  apply (ENNReal.toReal_eq_toReal_iff' leftFinite rightFinite).mp
  let g : Environment dfix → ℝ := S.indicator (fun _ => 1)
  have hg : Measurable g := measurable_const.indicator hS
  have hgb (ω : Environment dfix) : |g ω| ≤ 1 := by
    by_cases hw : ω ∈ S <;> simp [g, hw]
  have hs := integral_envSeen hg hgb k
  have hcomp : (fun p => g (f p)) = (f ⁻¹' S).indicator (fun _ => (1 : ℝ)) := by
    funext p
    rfl
  change (∫ p, g (f p) ∂annealedSkeletonLaw dfix 0) =
    ∫ ω, S.indicator (fun _ => (1 : ℝ)) ω ∂environmentLaw dfix at hs
  rw [hcomp] at hs
  change integral (annealedSkeletonLaw dfix 0) ((f ⁻¹' S).indicator 1) =
    integral (environmentLaw dfix) (S.indicator 1) at hs
  rw [integral_indicator_one (hS.preimage hf), integral_indicator_one hS] at hs
  exact hs

private theorem ae_jump_observable_congr {f g : Environment dfix → ℝ}
    (hfg : f =ᵐ[environmentLaw dfix] g) :
    ∀ᵐ p : Environment dfix × WalkSpace ∂annealedLaw dfix 0,
      ∀ k, f (annealedEnvAtJump k p) = g (annealedEnvAtJump k p) := by
  apply ae_all_iff.2
  intro k
  have hmp : MeasurePreserving (annealedEnvAtJump k) (annealedLaw dfix 0)
      (environmentLaw dfix) := ⟨measurable_annealedEnvAtJump k, map_annealedEnvAtJump k⟩
  exact hmp.quasiMeasurePreserving.ae hfg

private theorem subgaussian_absolute_tail {f : Environment dfix → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF f c (environmentLaw dfix))
    {z : ℝ} (hz : 0 ≤ z) :
    environmentLaw dfix {ω | z ≤ |f ω|} ≤
      2 * ENNReal.ofReal (Real.exp (-z ^ 2 / (2 * c))) := by
  have hh : HasSubgaussianMGF (fun ω => -f ω) c (environmentLaw dfix) := h.neg
  have e₁ := h.measure_ge_le hz
  have e₂ := hh.measure_ge_le hz
  have H₁ : environmentLaw dfix {ω | z ≤ f ω} ≤
      ENNReal.ofReal (Real.exp (-z ^ 2 / (2 * c))) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal e₁
  have H₂ : environmentLaw dfix {ω | z ≤ -f ω} ≤
      ENNReal.ofReal (Real.exp (-z ^ 2 / (2 * c))) := by
    rw [← ENNReal.ofReal_toReal (measure_ne_top _ _)]
    exact ENNReal.ofReal_le_ofReal e₂
  have hset : {ω | z ≤ |f ω|} = {ω | z ≤ f ω} ∪ {ω | z ≤ -f ω} := by
    ext ω
    simp [abs_eq_max_neg]
  rw [hset, two_mul]
  exact (measure_union_le _ _).trans (add_le_add H₁ H₂)

private theorem map_annealed_clock :
    (annealedLaw dfix 0).map (fun p => p.2.1) = gapLaw := by
  ext S hS
  have hG : Measurable (S.indicator (1 : ClockSpace → ℝ≥0∞)) :=
    measurable_const.indicator hS
  have hm : Measurable (fun p : Environment dfix × WalkSpace => p.2.1) :=
    measurable_fst.comp measurable_snd
  rw [← lintegral_indicator_one hS, ← lintegral_indicator_one hS, lintegral_map hG hm]
  exact lintegral_clock_annealed 0 hG

private theorem integral_annealed_count {t : ℝ} (ht : 0 ≤ t) :
    (∫ p : Environment dfix × WalkSpace, ((realizedJumpClock p.2.1).count t : ℝ)
      ∂annealedLaw dfix 0) = 3 * t := by
  let N : ClockSpace → ℕ := fun g => (realizedJumpClock g).count t
  let r : ℝ≥0 := ⟨3 * t, by positivity⟩
  have hN : Measurable N := measurable_count t
  have hR : Measurable (fun n : ℕ => (n : ℝ)) := measurable_of_countable _
  calc
    _ = ∫ g : ClockSpace, (N g : ℝ) ∂(annealedLaw dfix 0).map (fun p => p.2.1) := by
      have hm : Measurable (fun p : Environment dfix × WalkSpace => p.2.1) :=
        measurable_fst.comp measurable_snd
      exact (integral_map hm.aemeasurable (hR.comp hN).aestronglyMeasurable).symm
    _ = ∫ g : ClockSpace, (N g : ℝ) ∂gapLaw := by rw [map_annealed_clock]
    _ = ∫ n : ℕ, (n : ℝ) ∂gapLaw.map N :=
      (integral_map hN.aemeasurable hR.aestronglyMeasurable).symm
    _ = 3 * t := by
      have hmap : gapLaw.map N = poissonMeasure r := map_count_eq_poisson ht
      rw [hmap, poisson_integral_count]
      rfl

private theorem measure_count_exceeds {t : ℝ} (ht : 0 ≤ t) {n : ℕ} (hn : 0 < n) :
    annealedLaw dfix 0 {p | n < (realizedJumpClock p.2.1).count t} ≤
      ENNReal.ofReal (3 * t / n) := by
  let f : Environment dfix × WalkSpace → ℝ :=
    fun p => ((realizedJumpClock p.2.1).count t : ℝ) / n
  have hf : Integrable f (annealedLaw dfix 0) :=
    ((memLp_two_count_annealed 0 ht).integrable (by norm_num)).div_const _
  have h₀ : 0 ≤ᵐ[annealedLaw dfix 0] f := Filter.Eventually.of_forall fun p => by
    dsimp [f]
    positivity
  have h₁ (p : Environment dfix × WalkSpace)
      (hp : n < (realizedJumpClock p.2.1).count t) : 1 ≤ f p := by
    dsimp [f]
    rw [le_div_iff₀ (by exact_mod_cast hn), one_mul]
    exact_mod_cast hp.le
  calc
    _ ≤ ENNReal.ofReal (∫ p, f p ∂annealedLaw dfix 0) := hf.measure_le_integral h₀ h₁
    _ = _ := by
      dsimp only [f]
      rw [integral_div, integral_annealed_count ht]

/-- If the holding-time count is at most (n), the walk before (t) only visits
its first (n+1) jump states. This yields a sub-Gaussian maximal bound for a
stationary observable under the annealed law, without independence assumptions
on its successive values. -/
theorem annealed_measure_max_observable_le {f : Environment dfix → ℝ} {c : ℝ≥0}
    (hf : AEMeasurable f (environmentLaw dfix))
    (hSub : HasSubgaussianMGF f c (environmentLaw dfix)) {t z : ℝ}
    (ht : 0 ≤ t) (hz : 0 ≤ z) {n : ℕ} (hn : 0 < n) :
    annealedLaw dfix 0
        {p | ∃ s ∈ Icc (0 : ℝ) t, z ≤ |f (translate (continuousPath 0 p.2 s) p.1)|} ≤
      ENNReal.ofReal (3 * t / n) +
        ((n + 1 : ℕ) : ℝ≥0∞) * (2 * ENNReal.ofReal (Real.exp (-z ^ 2 / (2 * c)))) := by
  let μ := annealedLaw dfix 0
  let A : Set (Environment dfix × WalkSpace) :=
    {p | n < (realizedJumpClock p.2.1).count t}
  let B (k : ℕ) : Set (Environment dfix × WalkSpace) :=
    {p | z ≤ |f (annealedEnvAtJump k p)|}
  have hpull (k : ℕ) : μ (B k) = environmentLaw dfix {ω | z ≤ |f ω|} := by
    let g := hf.mk f
    have hfg := hf.ae_eq_mk
    have hcomp := ae_jump_observable_congr hfg
    calc
      _ = μ {p | z ≤ |g (annealedEnvAtJump k p)|} := by
        apply measure_congr
        filter_upwards [hcomp] with p hp
        change (z ≤ |f (annealedEnvAtJump k p)|) = (z ≤ |g (annealedEnvAtJump k p)|)
        rw [hp k]
      _ = environmentLaw dfix {ω | z ≤ |g ω|} := by
        rw [← map_annealedEnvAtJump k, Measure.map_apply (measurable_annealedEnvAtJump k)
          (measurableSet_le measurable_const hf.measurable_mk.abs)]
        rfl
      _ = _ := by
        apply measure_congr
        filter_upwards [hfg] with ω hω
        change (z ≤ |g ω|) = (z ≤ |f ω|)
        rw [hω]
  have hsubset :
      {p : Environment dfix × WalkSpace |
        ∃ s ∈ Icc (0 : ℝ) t, z ≤ |f (translate (continuousPath 0 p.2 s) p.1)|} ⊆
        A ∪ ⋃ k ∈ Finset.range (n + 1), B k := by
    intro p hp
    by_cases hA : p ∈ A
    · exact Or.inl hA
    · right
      obtain ⟨s, hs, H⟩ := hp
      let C := realizedJumpClock p.2.1
      have hC : C.count t ≤ n := not_lt.mp hA
      have hm : C.count s ≤ n := (count_le_iff C s n).2
        (hs.2.trans_lt ((count_le_iff C t n).1 hC))
      exact Set.mem_iUnion.2 ⟨C.count s, Set.mem_iUnion.2
        ⟨Finset.mem_range.2 (by omega), H⟩⟩
  calc
    _ ≤ μ (A ∪ ⋃ k ∈ Finset.range (n + 1), B k) := measure_mono hsubset
    _ ≤ μ A + μ (⋃ k ∈ Finset.range (n + 1), B k) := measure_union_le _ _
    _ ≤ ENNReal.ofReal (3 * t / n) +
        ∑ k ∈ Finset.range (n + 1), μ (B k) :=
      add_le_add (measure_count_exceeds ht hn) (measure_biUnion_finset_le _ _)
    _ ≤ _ := by
      simp_rw [hpull]
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      gcongr
      exact subgaussian_absolute_tail hSub hz

local instance correctorMaxPositivePeriod : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Quantitative replacement for the spatial stopping argument in Section 6.3.
The estimate is for the increment of the sharp-cutoff corrector along the
original path, with its original clock. -/
theorem annealed_measure_max_corrector_increment_le (i : OrientedAxis dfix)
    {R t z : ℝ} (hR : 1 ≤ R) (ht : 0 ≤ t) (hz : 0 ≤ z) {n : ℕ} (hn : 0 < n) :
    let K := ballComplCutoff (T := 2 * Real.pi)
      (fun _ : {j : Axis // j ≠ i.1} => by norm_num :
        ∀ _ : {j : Axis // j ≠ i.1}, 0 < (1 / 2 : ℝ))
      (inv_pos.mpr (zero_lt_one.trans_le hR))
    let u := realFourierCorrector i K
    annealedLaw dfix 0 {p | ∃ s ∈ Icc (0 : ℝ) t,
      z ≤ |u (translate (continuousPath 0 p.2 s) p.1) -
        u (translate (continuousPath 0 p.2 0) p.1)|} ≤
      ENNReal.ofReal (3 * t / n) +
        ((n + 1 : ℕ) : ℝ≥0∞) *
          (2 * ENNReal.ofReal (Real.exp (- (z / 2) ^ 2 / (2 * (Real.pi ^ 3 / 16 * R ^ 2))))) := by
  dsimp only
  let K := ballComplCutoff (T := 2 * Real.pi)
    (fun _ : {j : Axis // j ≠ i.1} => by norm_num :
      ∀ _ : {j : Axis // j ≠ i.1}, 0 < (1 / 2 : ℝ))
    (inv_pos.mpr (zero_lt_one.trans_le hR))
  let u := realFourierCorrector i K
  let c : ℝ≥0 := ⟨Real.pi ^ 3 / 16 * R ^ 2, by positivity⟩
  have hU : HasSubgaussianMGF u (‖u‖₊ ^ 2) (environmentLaw dfix) :=
    hasSubgaussianMGF_realPartLp_multiplierField (inverseCutLp K)
  have hu_le : ‖u‖ ^ 2 ≤ (c : ℝ) := (realFourierCorrector_onevar i hR).1
  have hc : HasSubgaussianMGF u c (environmentLaw dfix) := by
    refine ⟨hU.integrable_exp_mul, fun a => (hU.mgf_le a).trans (Real.exp_le_exp.mpr ?_)⟩
    change ‖u‖ ^ 2 * a ^ 2 / 2 ≤ (c : ℝ) * a ^ 2 / 2
    gcongr
  have hsub : {p : Environment dfix × WalkSpace | ∃ s ∈ Icc (0 : ℝ) t,
      z ≤ |u (translate (continuousPath 0 p.2 s) p.1) -
        u (translate (continuousPath 0 p.2 0) p.1)|} ⊆
      {p | ∃ s ∈ Icc (0 : ℝ) t, z / 2 ≤ |u (translate (continuousPath 0 p.2 s) p.1)|} := by
    intro p hp
    obtain ⟨s, hs, hp⟩ := hp
    by_cases hy : z / 2 ≤ |u (translate (continuousPath 0 p.2 s) p.1)|
    · exact ⟨s, hs, hy⟩
    · have hh := abs_sub_le (u (translate (continuousPath 0 p.2 s) p.1)) 0
          (u (translate (continuousPath 0 p.2 0) p.1))
      rw [sub_zero, zero_sub, abs_neg] at hh
      exact ⟨0, ⟨le_rfl, ht⟩, by linarith only [hp, hh, lt_of_not_ge hy]⟩
  exact (measure_mono hsub).trans
    (annealed_measure_max_observable_le hc.aemeasurable hc ht (by positivity) hn)

/-- Dyadic corrector removal for the one-direction scaling. It suffices that
(R_n^2 \le 2^n/(n+1)); the sharper logarithmic loss used in the manuscript
is needed for other estimates, not for removal of the corrector itself. -/
theorem ae_dyadic_corrector_increment_small (i : OrientedAxis dfix)
    (R : ℕ → ℝ) (hR : ∀ k, 1 ≤ R k) (hRb : ∀ k, R k ^ 2 ≤ (2 : ℝ) ^ k / (k + 1))
    {m ε : ℝ} (hm : 0 ≤ m) (hε : 0 < ε) :
    let K (k : ℕ) := ballComplCutoff (T := 2 * Real.pi)
      (fun _ : {j : Axis // j ≠ i.1} => by norm_num :
        ∀ _ : {j : Axis // j ≠ i.1}, 0 < (1 / 2 : ℝ))
      (inv_pos.mpr (zero_lt_one.trans_le (hR k)))
    let u (k : ℕ) := realFourierCorrector i (K k)
    ∀ᵐ p : Environment dfix × WalkSpace ∂annealedLaw dfix 0,
      ∀ᶠ k : ℕ in atTop, ∀ s ∈ Icc (0 : ℝ) (m * (2 : ℝ) ^ k),
        |u k (translate (continuousPath 0 p.2 s) p.1) -
          u k (translate (continuousPath 0 p.2 0) p.1)| <
          ε * Real.sqrt ((2 : ℝ) ^ k * Real.log ((2 : ℝ) ^ k)) := by
  dsimp only
  let K (k : ℕ) := ballComplCutoff (T := 2 * Real.pi)
    (fun _ : {j : Axis // j ≠ i.1} => by norm_num :
      ∀ _ : {j : Axis // j ≠ i.1}, 0 < (1 / 2 : ℝ))
    (inv_pos.mpr (zero_lt_one.trans_le (hR k)))
  let u (k : ℕ) := realFourierCorrector i (K k)
  let T (k : ℕ) : ℝ := (2 : ℝ) ^ k
  let z (k : ℕ) : ℝ := ε * Real.sqrt (T k * Real.log (T k))
  let C : ℝ := Real.pi ^ 3 / 16
  let D : ℝ := ε ^ 2 * Real.log 2 / (8 * C)
  have hC : 0 < C := by dsimp [C]; positivity
  have hD : 0 < D := by dsimp [D]; positivity
  let E (k : ℕ) : Set (Environment dfix × WalkSpace) :=
    {p | ∃ s ∈ Icc (0 : ℝ) (m * T k), z k ≤
      |u k (translate (continuousPath 0 p.2 s) p.1) -
        u k (translate (continuousPath 0 p.2 0) p.1)|}
  have hterm (k : ℕ) :
      annealedLaw dfix 0 (E k) ≤ ENNReal.ofReal (3 * m * (1 / 2 : ℝ) ^ k) +
        ((4 ^ k + 1 : ℕ) : ℝ≥0∞) * 2 *
          ENNReal.ofReal (Real.exp (-(D * k * (k + 1)))) := by
    have hT : 0 < T k := by dsimp [T]; positivity
    have hn : (0 : ℕ) < 4 ^ k := by positivity
    have hlog : Real.log (T k) = (k : ℝ) * Real.log 2 := Real.log_pow ..
    have hlog0 : 0 ≤ Real.log (T k) := by rw [hlog]; positivity
    have hz : 0 ≤ z k := by dsimp [z]; positivity
    have hh := annealed_measure_max_corrector_increment_le i (hR k)
      (mul_nonneg hm hT.le) hz hn
    dsimp only at hh
    have hclock : 3 * (m * T k) / (↑(4 ^ k : ℕ) : ℝ) = 3 * m * (1 / 2 : ℝ) ^ k := by
      push_cast
      rw [div_pow]
      dsimp [T]
      rw [show (4 : ℝ) = 2 * 2 by norm_num, mul_pow, one_pow]
      have hb : (2 : ℝ) ^ k ≠ 0 := hT.ne'
      field_simp [hb]
    have hrad : 0 < R k ^ 2 := pow_pos (zero_lt_one.trans_le (hR k)) _
    have hratio : (k : ℝ) + 1 ≤ T k / R k ^ 2 := by
      rw [le_div_iff₀ hrad, mul_comm, ← le_div_iff₀ (by positivity : 0 < (k : ℝ) + 1)]
      exact hRb k
    have hz' : (z k / 2) ^ 2 / (2 * (C * R k ^ 2)) =
        D * k * (T k / R k ^ 2) := by
      dsimp only [z, D]
      rw [div_pow, mul_pow, Real.sq_sqrt (mul_nonneg hT.le hlog0), hlog]
      ring
    have hrate : -(z k / 2) ^ 2 / (2 * (C * R k ^ 2)) ≤ -(D * k * (k + 1)) := by
      rw [neg_div, hz']
      exact neg_le_neg (mul_le_mul_of_nonneg_left hratio (by positivity))
    rw [hclock] at hh
    refine hh.trans ?_
    simp only [mul_assoc]
    gcongr
    simpa only [mul_assoc] using hrate
  have hfast : ∀ᶠ k : ℕ in atTop,
      ((4 ^ k + 1 : ℕ) : ℝ≥0∞) * 2 *
        ENNReal.ofReal (Real.exp (-(D * k * (k + 1)))) ≤
        ENNReal.ofReal (4 * Real.exp (-(k : ℝ))) := by
    have hT : Tendsto (fun k : ℕ => (k : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [hT.eventually_ge_atTop ((Real.log 4 + 1) / D)] with k hk
    have hk' : Real.log 4 + 1 ≤ D * (k + 1) := by
      rw [div_le_iff₀ hD] at hk
      nlinarith only [hk, hD]
    have hk0 : 0 ≤ (k : ℝ) := by positivity
    have hpow : (4 : ℝ) ^ k + 1 ≤ 2 * 4 ^ k := by
      nlinarith only [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4) (n := k)]
    have hexp : (4 : ℝ) ^ k = Real.exp ((k : ℝ) * Real.log 4) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 4)]
    have hreal : ((4 : ℝ) ^ k + 1) * 2 * Real.exp (-(D * k * (k + 1))) ≤
        4 * Real.exp (-(k : ℝ)) := by
      calc
        _ ≤ ((2 * (4 : ℝ) ^ k) * 2) * Real.exp (-(D * k * (k + 1))) := by gcongr
        _ = 4 * Real.exp ((k : ℝ) * Real.log 4 - D * k * (k + 1)) := by
          rw [hexp, Real.exp_sub, div_eq_mul_inv, Real.exp_neg]
          ring
        _ ≤ _ := by
          gcongr
          nlinarith only [mul_le_mul_of_nonneg_left hk' hk0]
    have hco : ((4 ^ k + 1 : ℕ) : ℝ≥0∞) =
        ENNReal.ofReal ((4 : ℝ) ^ k + 1) := by
      have h : ((4 ^ k + 1 : ℕ) : ℝ) = (4 : ℝ) ^ k + 1 := by push_cast; rfl
      rw [← h, ENNReal.ofReal_natCast]
    rw [hco, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal hreal
  have hmain : Summable (fun k : ℕ => (3 * m * (1 / 2 : ℝ) ^ k) +
      4 * Real.exp (-(k : ℝ))) :=
    ((summable_geometric_of_norm_lt_one (by norm_num : ‖(1 / 2 : ℝ)‖ < 1)).mul_left _).add
      (Real.summable_exp_neg_nat.mul_left _)
  have hsum : (∑' k, annealedLaw dfix 0 (E k)) ≠ ∞ := by
    have hsumReal : Summable (fun k => (annealedLaw dfix 0 (E k)).toReal) := by
      apply hmain.of_norm_bounded_eventually_nat
      filter_upwards [hfast] with k hk
      rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
      have h' : annealedLaw dfix 0 (E k) ≤
          ENNReal.ofReal (3 * m * (1 / 2 : ℝ) ^ k) + ENNReal.ofReal (4 * Real.exp (-(k : ℝ))) :=
        (hterm k).trans (add_le_add_right hk _)
      have h := h'.trans_eq (ENNReal.ofReal_add (by positivity) (by positivity)).symm
      exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top h).trans_eq
        (ENNReal.toReal_ofReal (by positivity))
    have h := hsumReal.tsum_ofReal_lt_top
    simp_rw [ENNReal.ofReal_toReal (measure_ne_top _ _)] at h
    exact h.ne
  filter_upwards [ae_eventually_notMem hsum] with p hp
  filter_upwards [hp] with k hk s hs
  exact lt_of_not_ge fun h => hk ⟨s, hs, h⟩

/-- For almost every environment the corrector increment vanishes under
the quenched law, almost surely and uniformly on compact time intervals
along the prescribed dyadic cutoffs. -/
theorem ae_quenched_dyadic_corrector_increment_small (i : OrientedAxis dfix)
    (R : ℕ → ℝ) (hR : ∀ k, 1 ≤ R k) (hRb : ∀ k, R k ^ 2 ≤ (2 : ℝ) ^ k / (k + 1)) :
    let K (k : ℕ) := ballComplCutoff (T := 2 * Real.pi)
      (fun _ : {j : Axis // j ≠ i.1} => by norm_num :
        ∀ _ : {j : Axis // j ≠ i.1}, 0 < (1 / 2 : ℝ))
      (inv_pos.mpr (zero_lt_one.trans_le (hR k)))
    let u (k : ℕ) := realFourierCorrector i (K k)
    ∀ᵐ ω : Environment dfix ∂environmentLaw dfix,
      ∀ᵐ p : WalkSpace ∂quenchedLaw ω 0,
        ∀ m ≥ (0 : ℝ), ∀ ε > (0 : ℝ),
          ∀ᶠ k : ℕ in atTop, ∀ s ∈ Icc (0 : ℝ) (m * (2 : ℝ) ^ k),
            |u k (translate (continuousPath 0 p s) ω) -
              u k (translate (continuousPath 0 p 0) ω)| <
                ε * Real.sqrt ((2 : ℝ) ^ k * Real.log ((2 : ℝ) ^ k)) := by
  dsimp only
  let K (k : ℕ) := ballComplCutoff (T := 2 * Real.pi)
    (fun _ : {j : Axis // j ≠ i.1} => by norm_num :
      ∀ _ : {j : Axis // j ≠ i.1}, 0 < (1 / 2 : ℝ))
    (inv_pos.mpr (zero_lt_one.trans_le (hR k)))
  let u (k : ℕ) := realFourierCorrector i (K k)
  have h (m j : ℕ) :
      ∀ᵐ p : Environment dfix × WalkSpace ∂annealedLaw dfix 0,
        ∀ᶠ k : ℕ in atTop, ∀ s ∈ Icc (0 : ℝ) ((m : ℝ) * (2 : ℝ) ^ k),
          |u k (translate (continuousPath 0 p.2 s) p.1) -
            u k (translate (continuousPath 0 p.2 0) p.1)| <
              (1 / ((j : ℝ) + 1)) * Real.sqrt ((2 : ℝ) ^ k * Real.log ((2 : ℝ) ^ k)) :=
    ae_dyadic_corrector_increment_small i R hR hRb (by positivity) (by positivity)
  have h' := ae_all_iff.2 (fun m : ℕ => ae_all_iff.2 (h m))
  have hAll : ∀ᵐ p : Environment dfix × WalkSpace ∂annealedLaw dfix 0,
      ∀ m ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∀ᶠ k : ℕ in atTop, ∀ s ∈ Icc 0 (m * (2 : ℝ) ^ k),
          |u k (translate (continuousPath 0 p.2 s) p.1) -
            u k (translate (continuousPath 0 p.2 0) p.1)| <
              ε * Real.sqrt ((2 : ℝ) ^ k * Real.log ((2 : ℝ) ^ k)) := by
    filter_upwards [h'] with p hp m _ ε hε
    obtain ⟨M, hM⟩ := exists_nat_gt m
    obtain ⟨j, hj⟩ := exists_nat_gt ε⁻¹
    have hle : 1 / ((j : ℝ) + 1) ≤ ε := by
      rw [div_le_iff₀ (by positivity)]
      have hi := mul_le_mul_of_nonneg_left hj.le hε.le
      rw [mul_inv_cancel₀ hε.ne'] at hi
      linarith only [hi, hε.le]
    filter_upwards [hp M j] with k hpk s hs
    have hs' : s ∈ Icc 0 ((M : ℝ) * (2 : ℝ) ^ k) :=
      ⟨hs.1, hs.2.trans (mul_le_mul_of_nonneg_right hM.le (by positivity))⟩
    exact (hpk s hs').trans_le (mul_le_mul_of_nonneg_right hle (Real.sqrt_nonneg _))
  simpa only [annealedLaw, quenchedKernel_apply] using Measure.ae_ae_of_ae_compProd hAll

end OrientedLines
