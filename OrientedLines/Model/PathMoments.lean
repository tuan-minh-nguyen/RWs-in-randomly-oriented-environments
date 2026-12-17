module

public import Mathlib.MeasureTheory.Function.L2Space
public import OrientedLines.Model.PathMeasurability
public import OrientedLines.Model.LineModel
public import OrientedLines.Model.WalkLaw

/-!
# The number of jumps and the square integrability of the position

More than `n` jumps by time `t` forces the first `n + 1` holding times to be at most `t`.
The holding times are independent with distribution function `1 - e^{-3t}`, so the number
of jumps by time `t` has a geometric tail and therefore a finite second moment. Since the
walk moves by one unit per jump, each coordinate of its position at a fixed time is square
integrable under the annealed law. This is the square-integrability clause in the statement
of Theorem 1.1.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

namespace OrientedLines

variable {dfix : ℕ}

/-- more than `n` jumps by time `t` forces the first `n+1` holding times to be at most `t` -/
theorem subset_of_lt_count {t : ℝ} (n : ℕ) :
    {g : ClockSpace | GoodGaps g ∧ n < (realizedJumpClock g).count t} ⊆
      ⋂ k ∈ Finset.range (n + 1), {g : ClockSpace | g k ≤ t} := by
  rintro g ⟨hg, hn⟩
  simp only [Set.mem_iInter, Set.mem_ofPred_eq, Finset.mem_range]
  intro k hk
  have hjt : (realizedJumpClock g).jumpTime n ≤ t := by
    by_contra h
    exact absurd ((realizedJumpClock g).count_le_of_lt (lt_of_not_ge h)) (by omega)
  rw [realizedJumpClock_of_good g hg, goodJumpClock_jumpTime] at hjt
  have harr : arrivalTime g n = ∑ i ∈ Finset.range (n + 1), g i := rfl
  rw [harr] at hjt
  calc g k ≤ ∑ i ∈ Finset.range (n + 1), g i :=
        Finset.single_le_sum (f := g) (fun i _ => (hg.positive i).le) (Finset.mem_range.2 hk)
    _ ≤ t := hjt

theorem meas_lt_count_le {t : ℝ} (ht : 0 ≤ t) (n : ℕ) :
    gapLaw {g : ClockSpace | n < (realizedJumpClock g).count t} ≤
      ENNReal.ofReal (1 - Real.exp (-(3 * t))) ^ (n + 1) := by
  have hmeas : ∀ k : ℕ, MeasurableSet {g : ClockSpace | g k ≤ t} :=
    fun k => measurableSet_Iic.preimage (measurable_pi_apply k)
  have hprod : gapLaw (⋂ k ∈ Finset.range (n + 1), {g : ClockSpace | g k ≤ t})
      = ∏ _k ∈ Finset.range (n + 1), ENNReal.ofReal (1 - Real.exp (-(3 * t))) := by
    rw [iIndep_gaps.meas_biInter (s := fun k => {g : ClockSpace | g k ≤ t})
      (fun k _ => ⟨Set.Iic t, measurableSet_Iic, rfl⟩)]
    exact Finset.prod_congr rfl fun k _ => gap_cdf k t ht
  have hsub : gapLaw {g : ClockSpace | n < (realizedJumpClock g).count t}
      ≤ gapLaw (⋂ k ∈ Finset.range (n + 1), {g : ClockSpace | g k ≤ t}) := by
    have hgood : ∀ᵐ g ∂gapLaw, GoodGaps g := ae_goodGaps
    refine measure_mono_ae ?_
    filter_upwards [hgood] with g hg hmem
    exact subset_of_lt_count n ⟨hg, hmem⟩
  rw [hprod, Finset.prod_const, Finset.card_range] at hsub
  exact hsub

theorem tsum_sq_geometric_ne_top {q : ℝ≥0} (hq : q < 1) :
    (∑' n : ℕ, (n : ℝ≥0∞) ^ 2 * (q : ℝ≥0∞) ^ n) ≠ ⊤ := by
  have hcoe : ∀ n : ℕ, (n : ℝ≥0∞) ^ 2 * (q : ℝ≥0∞) ^ n = (((n : ℝ≥0) ^ 2 * q ^ n : ℝ≥0) : ℝ≥0∞) := by
    intro n; push_cast; ring
  simp_rw [hcoe]
  rw [ENNReal.tsum_coe_ne_top_iff_summable]
  rw [← NNReal.summable_coe]
  push_cast
  exact summable_pow_mul_geometric_of_norm_lt_one 2 (by
    rw [Real.norm_eq_abs, abs_of_nonneg q.coe_nonneg]
    exact_mod_cast hq)

/-- The number of jumps by a fixed time has a finite second moment. -/
theorem lintegral_count_sq_lt_top {t : ℝ} (ht : 0 ≤ t) :
    ∫⁻ g, ((realizedJumpClock g).count t : ℝ≥0∞) ^ 2 ∂gapLaw < ⊤ := by
  set N : ClockSpace → ℕ := fun g => (realizedJumpClock g).count t with hN
  have hNm : Measurable N := measurable_count t
  set q : ℝ≥0 := ⟨1 - Real.exp (-(3 * t)), by
    have := Real.exp_le_one_iff.2 (by linarith : -(3 * t) ≤ 0); linarith⟩ with hq
  have hq1 : q < 1 := by
    rw [← NNReal.coe_lt_coe, NNReal.coe_one]
    show 1 - Real.exp (-(3 * t)) < 1
    have := Real.exp_pos (-(3 * t))
    linarith
  have hqcoe : ENNReal.ofReal (1 - Real.exp (-(3 * t))) = (q : ℝ≥0∞) := by
    rw [hq, ENNReal.ofReal]
    congr 1
    exact Real.toNNReal_of_nonneg (by
      have := Real.exp_le_one_iff.2 (by linarith : -(3 * t) ≤ 0); linarith)
  have hsingle : ∀ n : ℕ, (gapLaw.map N) {n} ≤ (q : ℝ≥0∞) ^ n := by
    intro n
    rw [Measure.map_apply hNm (measurableSet_singleton n)]
    cases n with
    | zero => simpa using prob_le_one
    | succ m =>
        refine le_trans (measure_mono ?_) (le_of_le_of_eq (meas_lt_count_le ht m) ?_)
        · intro g hg
          have hgm : N g = m + 1 := hg
          show m < N g
          omega
        · rw [hqcoe]
  calc ∫⁻ g, (N g : ℝ≥0∞) ^ 2 ∂gapLaw
      = ∫⁻ n, (n : ℝ≥0∞) ^ 2 ∂(gapLaw.map N) := by
        rw [lintegral_map (by fun_prop) hNm]
    _ = ∑' n : ℕ, (n : ℝ≥0∞) ^ 2 * (gapLaw.map N) {n} := lintegral_countable' _
    _ ≤ ∑' n : ℕ, (n : ℝ≥0∞) ^ 2 * (q : ℝ≥0∞) ^ n :=
        ENNReal.tsum_le_tsum fun n => mul_le_mul' le_rfl (hsingle n)
    _ < ⊤ := lt_top_iff_ne_top.2 (tsum_sq_geometric_ne_top hq1)

/-! ## Square integrability of the position -/

/-- A function with countably many values and a finite second moment is in `L²`. -/
theorem memLp_two_of_lintegral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (N : α → ℕ) (hN : Measurable N) (hfin : ∫⁻ a, (N a : ℝ≥0∞) ^ 2 ∂μ < ⊤) :
    MemLp (fun a => (N a : ℝ)) 2 μ := by
  refine ⟨((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp hN).aestronglyMeasurable, ?_⟩
  rw [eLpNorm_lt_top_iff_lintegral_rpow_enorm_lt_top (by norm_num) (by norm_num)]
  have h : ∀ a, ‖((N a : ℝ))‖ₑ ^ (2 : ℝ≥0∞).toReal = (N a : ℝ≥0∞) ^ 2 := by
    intro a
    rw [show (2 : ℝ≥0∞).toReal = 2 by norm_num, ← ENNReal.rpow_natCast _ 2]
    congr 1
    simp
  simpa [h] using hfin

/-- The holding times have law `gapLaw` under the quenched law. -/
theorem map_fst_quenchedLaw (ω : Environment dfix) (start : Lattice) :
    (quenchedLaw ω start).map Prod.fst = gapLaw := by
  rw [quenchedLaw, Measure.map_fst_prod]
  simp

theorem lintegral_clock_quenched (ω : Environment dfix) (start : Lattice)
    {G : ClockSpace → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ z, G z.1 ∂quenchedLaw ω start = ∫⁻ g, G g ∂gapLaw := by
  rw [← map_fst_quenchedLaw ω start, lintegral_map hG measurable_fst]

theorem lintegral_clock_annealed (start : Lattice) {G : ClockSpace → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ q, G q.2.1 ∂annealedLaw dfix start = ∫⁻ g, G g ∂gapLaw := by
  rw [lintegral_annealedLaw start (fun q => G q.2.1) (hG.comp (measurable_fst.comp measurable_snd))]
  simp only [lintegral_clock_quenched _ start hG]
  simp

/-- The number of jumps by a fixed time is square integrable under the annealed law. -/
theorem memLp_two_count_annealed (start : Lattice) {t : ℝ} (ht : 0 ≤ t) :
    MemLp (fun q : Environment dfix × WalkSpace => ((realizedJumpClock q.2.1).count t : ℝ)) 2
      (annealedLaw dfix start) := by
  refine memLp_two_of_lintegral_sq _
    ((measurable_count t).comp (measurable_fst.comp measurable_snd)) ?_
  have hm : Measurable (fun g : ClockSpace => ((realizedJumpClock g).count t : ℝ≥0∞) ^ 2) :=
    ((measurable_of_countable (fun n : ℕ => (n : ℝ≥0∞))).comp (measurable_count t)).pow_const 2
  have heq := lintegral_clock_annealed (dfix := dfix) start
    (G := fun g => ((realizedJumpClock g).count t : ℝ≥0∞) ^ 2) hm
  rw [heq]
  exact lintegral_count_sq_lt_top ht

/-- **Each coordinate of the walk at a fixed time is square integrable under the annealed
law.** With the normalisation of Theorem 1.1 this is the square-integrability clause of the
statement. -/
theorem memLp_two_continuousPath (start : Lattice) {t : ℝ} (ht : 0 ≤ t) (i : Axis) :
    MemLp (fun q : Environment dfix × WalkSpace => (continuousPath 0 q.2 t i : ℝ)) 2
      (annealedLaw dfix start) := by
  refine (memLp_two_count_annealed start ht).mono' ?_ ?_
  · exact (((measurable_of_countable (fun x : Lattice => (x i : ℝ))).comp
      (measurable_continuousPath 0 t)).comp measurable_snd).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun q => ?_
    have h := abs_continuousPath_le q.2 t i
    have : |(continuousPath 0 q.2 t i : ℝ)| ≤ (((realizedJumpClock q.2.1).count t : ℤ) : ℝ) := by
      rw [← Int.cast_abs]
      exact_mod_cast h
    simpa [Real.norm_eq_abs] using this

/-- The rescaled walk at a fixed time is square integrable under the annealed law. -/
theorem memLp_two_scaledPath (a : Axis → ℝ) (T s : ℝ≥0) (i : Axis) :
    MemLp (fun q : Environment dfix × WalkSpace => scaledPath a T q.2 s i) 2
      (annealedLaw dfix 0) := by
  have h := (memLp_two_continuousPath (dfix := dfix) 0
    (t := (T : ℝ) * (s : ℝ)) (by positivity) i).const_mul (a i)⁻¹
  exact h

/-- **The square-integrability clause of Theorem 1.1.** For each of the three models and
every time scale `T`, every coordinate of the rescaled position at time one is square
integrable under the annealed law. -/
theorem memLp_two_scaledPath_statement (m : LineModel) (T : ℝ≥0) (i : Axis) :
    MemLp
      (fun q : Environment m.dfix × WalkSpace =>
        scaledPath (spatialScale m.dfix m.logExponent T) T q.2 1 i)
      2 (annealedLaw m.dfix 0) :=
  memLp_two_scaledPath _ T 1 i

end OrientedLines
