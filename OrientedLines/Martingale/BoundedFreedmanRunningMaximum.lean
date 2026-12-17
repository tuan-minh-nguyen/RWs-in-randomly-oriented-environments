-- Ported to the Lean module system from RWs-in-square-ice, SquareIce/Probability/Martingale/BoundedFreedmanRunningMaximum.lean.
/-
Copyright 2026 the SquareIce formalisation contributors.

Finite-horizon optional sampling and a running-maximum Freedman inequality.
This remains a discrete-time result.  It does not supply bounded square-ice
current jumps, a continuous-time estimate, tightness, or an invariance principle.
-/
module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
public import Mathlib.Probability.Martingale.OptionalStopping
public import OrientedLines.Martingale.BoundedFreedmanExponential

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped BigOperators ENNReal Nat

namespace OrientedLines.BoundedFreedman

variable {Ω : Type*} {m0 : MeasurableSpace Ω} {P : Measure Ω}

/-- Optional sampling at two bounded, ordered discrete stopping times preserves
the integral of a real martingale. -/
theorem integral_stoppedValue_eq_of_le [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hmart : Martingale M ℱ P)
    {σ τ : Ω → WithTop ℕ} (hσ : IsStoppingTime ℱ σ) (hτ : IsStoppingTime ℱ τ)
    (hle : σ ≤ τ) {n : ℕ} (hbdd : ∀ ω, τ ω ≤ n) :
    (∫ ω, stoppedValue M σ ω ∂P) = ∫ ω, stoppedValue M τ ω ∂P := by
  apply le_antisymm
  · exact hmart.submartingale.expected_stoppedValue_mono hσ hτ hle hbdd
  · have hneg := hmart.neg.submartingale.expected_stoppedValue_mono hσ hτ hle hbdd
    simp only [stoppedValue_neg, Pi.neg_apply, integral_neg] at hneg
    linarith

private theorem martingale_stoppedProcess_real_aux [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hmart : Martingale M ℱ P)
    {τ : Ω → WithTop ℕ} (hτ : IsStoppingTime ℱ τ) :
    Martingale (stoppedProcess M τ) ℱ P := by
  rw [martingale_iff]
  refine ⟨?_, hmart.submartingale.stoppedProcess hτ⟩
  have hneg := hmart.neg.submartingale.stoppedProcess hτ
  rw [stoppedProcess_neg] at hneg
  simpa only [neg_neg] using hneg.neg

private theorem stoppedProcess_const_eq_of_le {M : ℕ → Ω → ℝ} {n k : ℕ}
    (hk : k ≤ n) (ω : Ω) :
    stoppedProcess M (fun _ => (n : WithTop ℕ)) k ω = M k ω := by
  exact stoppedProcess_eq_of_le ((WithTop.coe_le_coe).2 hk)

private theorem stoppedProcess_const_eq_of_ge {M : ℕ → Ω → ℝ} {n k : ℕ}
    (hk : n ≤ k) (ω : Ω) :
    stoppedProcess M (fun _ => (n : WithTop ℕ)) k ω = M n ω := by
  have hn : (n : WithTop ℕ).untopA = n := rfl
  simpa only [hn] using (stoppedProcess_eq_of_ge (u := M) (τ := fun _ => (n : WithTop ℕ))
    (i := k) (ω := ω) ((WithTop.coe_le_coe).2 hk))

private theorem abs_stoppedProcess_const_succ_sub_le {M : ℕ → Ω → ℝ}
    {b : ℝ} (hb : 0 < b) {n : ℕ}
    (hinc : ∀ i, i < n → ∀ ω, |M (i + 1) ω - M i ω| ≤ b) (i : ℕ) (ω : Ω) :
    |stoppedProcess M (fun _ => (n : WithTop ℕ)) (i + 1) ω
      - stoppedProcess M (fun _ => (n : WithTop ℕ)) i ω| ≤ b := by
  rcases lt_or_ge i n with hi | hi
  · rw [stoppedProcess_const_eq_of_le (Nat.succ_le_of_lt hi),
      stoppedProcess_const_eq_of_le (Nat.le_of_lt hi)]
    exact hinc i hi ω
  · rw [stoppedProcess_const_eq_of_ge (le_trans hi (Nat.le_succ i)),
      stoppedProcess_const_eq_of_ge hi, sub_self, abs_zero]
    exact hb.le

private theorem range_sup'_stoppedProcess_const {M : ℕ → Ω → ℝ} (n : ℕ) (ω : Ω) :
    (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k => stoppedProcess M (fun _ => (n : WithTop ℕ)) k ω) =
    (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k => M k ω) := by
  apply Finset.sup'_congr Finset.nonempty_range_add_one rfl
  intro k hk
  exact stoppedProcess_const_eq_of_le
    (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) ω

private theorem integrable_exp_of_increments [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hmart : Martingale M ℱ P)
    (hM0 : ∀ ω, M 0 ω = 0) {b lam : ℝ} (hlam : 0 < lam)
    (hinc : ∀ i ω, |M (i + 1) ω - M i ω| ≤ b) (k : ℕ) :
    Integrable (fun ω => Real.exp (lam * M k ω)) P := by
  have hmeas : Measurable[m0] (M k) :=
    ((hmart.stronglyMeasurable k).mono (ℱ.le k)).measurable
  have hMb : ∀ ω, |M k ω| ≤ (k : ℝ) * b :=
    abs_le_of_increments hM0 (fun i _ => hinc i) k le_rfl
  refine Integrable.mono' (integrable_const (Real.exp (lam * ((k : ℝ) * b))))
    (Real.measurable_exp.comp (hmeas.const_mul lam)).aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω => ?_)
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp (hMb ω)).2, hlam])

private theorem submartingale_exp [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hmart : Martingale M ℱ P)
    {lam : ℝ} (hexp : ∀ k, Integrable (fun ω => Real.exp (lam * M k ω)) P) :
    Submartingale (fun k ω => Real.exp (lam * M k ω)) ℱ P := by
  refine ⟨fun k => ?_, ?_, hexp⟩
  · exact Real.measurable_exp.comp
      ((hmart.stronglyMeasurable k).measurable.const_mul lam) |>.stronglyMeasurable
  · intro i j hij
    have hpull : P[fun ω => lam * M j ω | ℱ i] =ᵐ[P] fun ω => lam * M i ω := by
      have hsmul := condExp_smul (μ := P) (𝕜 := ℝ) lam (M j) (ℱ i)
      filter_upwards [hsmul, hmart.condExp_ae_eq hij] with ω e1 e2
      simp only [Pi.smul_apply, smul_eq_mul] at e1
      change P[lam • M j | ℱ i] ω = lam * M i ω
      rw [e1, e2]
    have hjensen := convexOn_exp.map_condExp_le_univ (μ := P) (m := ℱ i)
      (f := fun ω => lam * M j ω) (ℱ.le i) Real.continuous_exp.lowerSemicontinuous
      ((hmart.integrable j).const_mul lam) (by
        simpa only [Function.comp_def] using hexp j)
    filter_upwards [hjensen, hpull] with ω hj he
    simp only [Function.comp_apply] at hj
    rw [he] at hj
    exact hj

/-- Exponential Doob maximal inequality, written with the finite running
maximum of the martingale itself and its terminal mgf. -/
private theorem measureReal_runningMax_le_exp_neg_mul_mgf [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hmart : Martingale M ℱ P)
    (hM0 : ∀ ω, M 0 ω = 0) {b lam r : ℝ} (hlam : 0 < lam)
    (hinc : ∀ i ω, |M (i + 1) ω - M i ω| ≤ b) (n : ℕ) :
    (P {ω | r ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k => M k ω)}).toReal ≤ Real.exp (-lam * r) * mgf (M n) P lam := by
  let A : Set Ω := {ω | Real.exp (lam * r) ≤
    (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k => Real.exp (lam * M k ω))}
  let B : Set Ω := {ω | r ≤
    (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one (fun k => M k ω)}
  have hexp := integrable_exp_of_increments hmart hM0 hlam hinc
  have hsub := submartingale_exp hmart hexp
  let ε : NNReal := ⟨Real.exp (lam * r), (Real.exp_pos _).le⟩
  have hmax := maximal_ineq hsub (fun k ω => (Real.exp_pos _).le) (ε := ε) n
  have hBA : B ⊆ A := by
    intro ω hω
    change r ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k => M k ω) at hω
    rw [Finset.le_sup'_iff] at hω
    obtain ⟨k, hk, hrk⟩ := hω
    change Real.exp (lam * r) ≤
      (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k => Real.exp (lam * M k ω))
    refine Finset.le_sup'_of_le (fun k => Real.exp (lam * M k ω)) hk ?_
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hrk hlam.le)
  have hset : (∫ ω in A, Real.exp (lam * M n ω) ∂P) ≤
      ∫ ω, Real.exp (lam * M n ω) ∂P :=
    setIntegral_le_integral (hexp n) (ae_of_all _ fun ω => (Real.exp_pos _).le)
  change (ε : ℝ≥0∞) * P A ≤ ENNReal.ofReal
    (∫ ω in A, Real.exp (lam * M n ω) ∂P) at hmax
  have hbound : (ε : ℝ≥0∞) * P B ≤ ENNReal.ofReal (mgf (M n) P lam) := by
    calc (ε : ℝ≥0∞) * P B ≤ (ε : ℝ≥0∞) * P A :=
          mul_le_mul_of_nonneg_left (measure_mono hBA) (by positivity)
      _ ≤ ENNReal.ofReal (∫ ω in A, Real.exp (lam * M n ω) ∂P) := hmax
      _ ≤ ENNReal.ofReal (∫ ω, Real.exp (lam * M n ω) ∂P) :=
          ENNReal.ofReal_le_ofReal hset
      _ = ENNReal.ofReal (mgf (M n) P lam) := rfl
  have htop : (ε : ℝ≥0∞) * P B ≠ ∞ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top P B)
  have hreal := (ENNReal.toReal_le_toReal htop ENNReal.ofReal_ne_top).2 hbound
  have hmgf0 : 0 ≤ mgf (M n) P lam := integral_nonneg fun ω => (Real.exp_pos _).le
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ENNReal.toReal_ofReal hmgf0,
    ← measureReal_def] at hreal
  change (Real.exp (lam * r)) * (P B).toReal ≤ mgf (M n) P lam at hreal
  change (P B).toReal ≤ Real.exp (-lam * r) * mgf (M n) P lam
  calc (P B).toReal = Real.exp (-lam * r) * (Real.exp (lam * r) * (P B).toReal) := by
        rw [← mul_assoc, ← Real.exp_add]
        simp
    _ ≤ Real.exp (-lam * r) * mgf (M n) P lam :=
        mul_le_mul_of_nonneg_left hreal (Real.exp_pos _).le


private theorem mgf_le_exp_of_condQvar_le [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hmart : Martingale M ℱ P)
    (hM0 : ∀ ω, M 0 ω = 0) {b v lam : ℝ} {n : ℕ}
    (hinc : ∀ i, i < n → ∀ ω, |M (i + 1) ω - M i ω| ≤ b)
    (hlam : 0 < lam) (hlb : lam * b < 3)
    (hqv : ∀ᵐ ω ∂P, condQvar P ℱ M n ω ≤ v) :
    mgf (M n) P lam ≤ Real.exp
      (lam ^ 2 / (2 * (1 - lam * b / 3)) * v) := by
  have hθpos : (0 : ℝ) < 1 - lam * b / 3 := by linarith
  set c : ℝ := lam ^ 2 / (2 * (1 - lam * b / 3)) with hcdef
  have hcnn : (0 : ℝ) ≤ c := by rw [hcdef]; positivity
  have hMmeas : ∀ j, Measurable[m0] (M j) := fun j =>
    ((hmart.stronglyMeasurable j).mono (ℱ.le j)).measurable
  have hMb := abs_le_of_increments hM0 hinc n le_rfl
  have hexpint : Integrable (fun ω => Real.exp (lam * M n ω)) P := by
    refine Integrable.mono' (integrable_const (Real.exp (lam * ((n : ℝ) * b))))
      (Real.measurable_exp.comp ((hMmeas n).const_mul lam)).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω => ?_)
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (by nlinarith [(abs_le.mp (hMb ω)).2, hlam])
  have hZmeas : Measurable[m0] fun ω =>
      Real.exp (lam * M n ω - c * condQvar P ℱ M n ω) :=
    Real.measurable_exp.comp (((hMmeas n).const_mul lam).sub
      ((measurable_condQvar P ℱ M n).const_mul c))
  have hZint : Integrable (fun ω =>
      Real.exp (lam * M n ω - c * condQvar P ℱ M n ω)) P := by
    refine Integrable.mono' (integrable_const (Real.exp (lam * ((n : ℝ) * b))))
      hZmeas.aestronglyMeasurable ?_
    filter_upwards [condQvar_nonneg P ℱ M n] with ω hω
    simp only [Pi.zero_apply] at hω
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    refine Real.exp_le_exp.mpr ?_
    have h1 : M n ω ≤ (n : ℝ) * b := (abs_le.mp (hMb ω)).2
    have h2 : 0 ≤ c * condQvar P ℱ M n ω := mul_nonneg hcnn hω
    nlinarith [hlam]
  have hI := integral_exp_sub_condQvar_le_one hmart hM0 hinc hlam hlb n le_rfl
  rw [← hcdef] at hI
  have h1 : ∀ᵐ ω ∂P, Real.exp (lam * M n ω)
      ≤ Real.exp (c * v) * Real.exp (lam * M n ω - c * condQvar P ℱ M n ω) := by
    filter_upwards [hqv] with ω hω
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith [hcnn])
  calc mgf (M n) P lam = ∫ ω, Real.exp (lam * M n ω) ∂P := rfl
    _ ≤ ∫ ω, Real.exp (c * v) *
          Real.exp (lam * M n ω - c * condQvar P ℱ M n ω) ∂P :=
        integral_mono_ae hexpint (hZint.const_mul _) h1
    _ = Real.exp (c * v) *
          ∫ ω, Real.exp (lam * M n ω - c * condQvar P ℱ M n ω) ∂P :=
        integral_const_mul _ _
    _ ≤ Real.exp (c * v) * 1 := by nlinarith [hI, Real.exp_pos (c * v)]
    _ = Real.exp (c * v) := mul_one _

private theorem freedman_running_upper_of_pos [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hmart : Martingale M ℱ P)
    (hM0 : ∀ ω, M 0 ω = 0) {b v : ℝ} {n : ℕ} (hb : 0 < b) (hv : 0 < v)
    (hinc : ∀ i, i < n → ∀ ω, |M (i + 1) ω - M i ω| ≤ b)
    (hqv : ∀ᵐ ω ∂P, condQvar P ℱ M n ω ≤ v)
    {r : ℝ} (hr : 0 ≤ r) :
    (P {ω | r ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k => M k ω)}).toReal ≤
      Real.exp (-(r ^ 2 / (2 * (v + b * r / 3)))) := by
  rcases eq_or_lt_of_le hr with hr0 | hrpos
  · have h1 : (P {ω | r ≤ (Finset.range (n + 1)).sup'
        Finset.nonempty_range_add_one (fun k => M k ω)}).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    have h2 : -(r ^ 2 / (2 * (v + b * r / 3))) = 0 := by rw [← hr0]; simp
    rw [h2, Real.exp_zero]
    exact h1
  set D : ℝ := v + b * r / 3 with hDdef
  have hD : 0 < D := by rw [hDdef]; positivity
  set lam : ℝ := r / D with hlamdef
  have hlam : 0 < lam := by rw [hlamdef]; positivity
  have hlb : lam * b < 3 := by
    rw [hlamdef, div_mul_eq_mul_div, div_lt_iff₀ hD, hDdef]
    nlinarith
  set c : ℝ := lam ^ 2 / (2 * (1 - lam * b / 3)) with hcdef
  have hmgf := mgf_le_exp_of_condQvar_le hmart hM0 hinc hlam hlb hqv
  rw [← hcdef] at hmgf
  let W : ℕ → Ω → ℝ := stoppedProcess M (fun _ => (n : WithTop ℕ))
  have hWmart : Martingale W ℱ P :=
    martingale_stoppedProcess_real_aux hmart (isStoppingTime_const ℱ n)
  have hW0 : ∀ ω, W 0 ω = 0 := by
    intro ω
    rw [show W 0 ω = M 0 ω from stoppedProcess_const_eq_of_le (Nat.zero_le n) ω]
    exact hM0 ω
  have hWinc : ∀ i ω, |W (i + 1) ω - W i ω| ≤ b := by
    intro i ω
    exact abs_stoppedProcess_const_succ_sub_le hb hinc i ω
  have hrun := measureReal_runningMax_le_exp_neg_mul_mgf
    hWmart hW0 hlam hWinc n (r := r)
  have hsup : ∀ ω, (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k => W k ω) = (Finset.range (n + 1)).sup'
        Finset.nonempty_range_add_one (fun k => M k ω) := by
    intro ω
    exact range_sup'_stoppedProcess_const n ω
  simp_rw [hsup] at hrun
  have hWn : W n = M n := funext (stoppedProcess_const_eq_of_le le_rfl)
  rw [hWn] at hrun
  have hbound := hrun.trans
    (mul_le_mul_of_nonneg_left hmgf (Real.exp_pos (-lam * r)).le)
  have hone : 1 - lam * b / 3 = v / D := by
    rw [hlamdef, hDdef]
    field_simp
    ring
  have hcv : c * v = r ^ 2 / (2 * D) := by
    rw [hcdef, hone, hlamdef]
    field_simp
  have hfin : Real.exp (-lam * r) * Real.exp (c * v) =
      Real.exp (-(r ^ 2 / (2 * D))) := by
    rw [← Real.exp_add, hcv, hlamdef]
    congr 1
    field_simp
    ring
  exact hbound.trans_eq hfin

/-- **Running-maximum Freedman upper-tail inequality.**  The horizon is the
literal finite prefix `0, …, n`; bounded increments are required only before
`n`.  Freezing the process at `n` inside the proof adds no global-jump premise. -/
theorem freedman_running_upper [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {M : ℕ → Ω → ℝ} (hmart : Martingale M ℱ P)
    (hM0 : ∀ ω, M 0 ω = 0) {b v : ℝ} {n : ℕ} (hb : 0 < b) (hv : 0 ≤ v)
    (hinc : ∀ i, i < n → ∀ ω, |M (i + 1) ω - M i ω| ≤ b)
    (hqv : ∀ᵐ ω ∂P, condQvar P ℱ M n ω ≤ v)
    {r : ℝ} (hr : 0 ≤ r) :
    (P {ω | r ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
      (fun k => M k ω)}).toReal ≤
      Real.exp (-(r ^ 2 / (2 * (v + b * r / 3)))) := by
  rcases eq_or_lt_of_le hr with hr0 | hrpos
  · have h1 : (P {ω | r ≤ (Finset.range (n + 1)).sup'
        Finset.nonempty_range_add_one (fun k => M k ω)}).toReal ≤ 1 :=
      ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using prob_le_one)
    have h2 : -(r ^ 2 / (2 * (v + b * r / 3))) = 0 := by rw [← hr0]; simp
    rw [h2, Real.exp_zero]
    exact h1
  have key : ∀ ε : ℝ, 0 < ε →
      (P {ω | r ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k => M k ω)}).toReal ≤
        Real.exp (-(r ^ 2 / (2 * (v + ε + b * r / 3)))) := by
    intro ε hε
    refine freedman_running_upper_of_pos hmart hM0 hb (by linarith) hinc ?_ hr
    filter_upwards [hqv] with ω hω
    linarith
  have hne : (2 : ℝ) * (v + 0 + b * r / 3) ≠ 0 := by nlinarith
  have hcont : ContinuousAt
      (fun ε : ℝ => Real.exp (-(r ^ 2 / (2 * (v + ε + b * r / 3))))) 0 := by
    have h1 : ContinuousAt (fun ε : ℝ => (2 : ℝ) * (v + ε + b * r / 3)) 0 := by
      fun_prop
    exact Real.continuous_exp.continuousAt.comp (continuousAt_const.div h1 hne).neg
  have htend : Tendsto
      (fun ε : ℝ => Real.exp (-(r ^ 2 / (2 * (v + ε + b * r / 3))))) (𝓝[>] 0)
      (𝓝 (Real.exp (-(r ^ 2 / (2 * (v + b * r / 3)))))) := by
    have h0 : Real.exp (-(r ^ 2 / (2 * (v + (0 : ℝ) + b * r / 3)))) =
        Real.exp (-(r ^ 2 / (2 * (v + b * r / 3)))) := by norm_num
    rw [← h0]
    exact hcont.tendsto.mono_left nhdsWithin_le_nhds
  refine ge_of_tendsto htend ?_
  filter_upwards [self_mem_nhdsWithin] with ε hε
  exact key ε hε

/-- **Two-sided running-maximum Freedman inequality on the bracket event.**
The event ranges over every time in `0, …, n`, while the bracket gate is the
original terminal gate `V n ≤ v`.  No `n + 1` union-bound factor is lost. -/
theorem measure_le_runningMax_abs_and_le [IsProbabilityMeasure P]
    {ℱ : Filtration ℕ m0} {M V : ℕ → Ω → ℝ}
    (hmart : Martingale M ℱ P) (hM0 : ∀ ω, M 0 ω = 0)
    (hVpred : ∀ k, StronglyMeasurable[ℱ k] (V (k + 1)))
    (hV0 : ∀ ω, V 0 ω = 0) (hVmono : ∀ k ω, V k ω ≤ V (k + 1) ω)
    (hVdom : ∀ k, P[fun ω => (M (k + 1) ω - M k ω) ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω => V (k + 1) ω - V k ω)
    {b : ℝ} (hb : 0 < b) (n : ℕ)
    (hinc : ∀ i < n, ∀ ω, |M (i + 1) ω - M i ω| ≤ b)
    {v t : ℝ} (hv : 0 ≤ v) (ht : 0 ≤ t) :
    P {ω | t ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k => |M k ω|) ∧ V n ω ≤ v} ≤
      ENNReal.ofReal (2 * Real.exp (-(t ^ 2 / (2 * (v + b * t / 3))))) := by
  let N : ℕ → Ω → ℝ := predictableStop M V v
  have hmart' : Martingale N ℱ P := martingale_predictableStop hmart hVpred
  have hM0' : ∀ ω, N 0 ω = 0 := predictableStop_zero M V v
  have hinc' := abs_predictableStop_succ_sub_le (V := V) (v := v) hinc
  have hqv := condQvar_predictableStop_le hmart hVpred hV0 hVmono hVdom hinc hv
  have hup := freedman_running_upper hmart' hM0' hb hv hinc' hqv ht
  have hM0neg : ∀ ω, (-N) 0 ω = 0 := by intro ω; simp [hM0' ω]
  have hincneg : ∀ i, i < n → ∀ ω, |(-N) (i + 1) ω - (-N) i ω| ≤ b := by
    intro i hi ω
    have h := hinc' i hi ω
    simp only [Pi.neg_apply]
    rw [show (-N (i + 1) ω) - (-N i ω) = -(N (i + 1) ω - N i ω) by ring,
      abs_neg]
    exact h
  have hfun : ∀ i : ℕ, (fun ω => ((-N) (i + 1) ω - (-N) i ω) ^ 2) =
      fun ω => (N (i + 1) ω - N i ω) ^ 2 := by
    intro i
    funext ω
    simp only [Pi.neg_apply]
    ring
  have hqvneg : ∀ᵐ ω ∂P, condQvar P ℱ (-N) n ω ≤ v := by
    filter_upwards [hqv] with ω hω
    show ∑ i ∈ Finset.range n,
      (P[fun ω' => ((-N) (i + 1) ω' - (-N) i ω') ^ 2 | ℱ i]) ω ≤ v
    simpa only [hfun, condQvar, N] using hω
  have hlow := freedman_running_upper hmart'.neg hM0neg hb hv hincneg hqvneg ht
  set e : ℝ := Real.exp (-(t ^ 2 / (2 * (v + b * t / 3)))) with hedef
  have he : 0 ≤ e := (Real.exp_pos _).le
  have hsub : {ω | t ≤ (Finset.range (n + 1)).sup'
        Finset.nonempty_range_add_one (fun k => |M k ω|) ∧ V n ω ≤ v} ⊆
      {ω | t ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k => N k ω)} ∪
      {ω | t ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k => (-N) k ω)} := by
    rintro ω ⟨hmax, hVn⟩
    change t ≤ (Finset.range (n + 1)).sup'
      Finset.nonempty_range_add_one (fun k => |M k ω|) at hmax
    rw [Finset.le_sup'_iff] at hmax
    obtain ⟨k, hk, htk⟩ := hmax
    have hkn : k ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
    have hmono : Monotone fun j => V j ω :=
      monotone_nat_of_le_succ fun j => hVmono j ω
    have hNk : N k ω = M k ω :=
      predictableStop_eq_of_le hM0 hVmono ((hmono hkn).trans hVn)
    rcases le_abs'.mp htk with hneg | hpos
    · right
      refine Finset.le_sup'_of_le (fun k => (-N) k ω) hk ?_
      simp only [Pi.neg_apply]
      change -(N k ω) ≥ t
      rw [hNk]
      linarith
    · left
      refine Finset.le_sup'_of_le (fun k => N k ω) hk ?_
      change t ≤ N k ω
      rw [hNk]
      exact hpos
  have hPup : P {ω | t ≤ (Finset.range (n + 1)).sup'
      Finset.nonempty_range_add_one (fun k => N k ω)} ≤ ENNReal.ofReal e :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) he).mpr hup
  have hPlow : P {ω | t ≤ (Finset.range (n + 1)).sup'
      Finset.nonempty_range_add_one (fun k => (-N) k ω)} ≤ ENNReal.ofReal e :=
    (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) he).mpr hlow
  calc P {ω | t ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
        (fun k => |M k ω|) ∧ V n ω ≤ v}
      ≤ P ({ω | t ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun k => N k ω)} ∪
        {ω | t ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun k => (-N) k ω)}) := measure_mono hsub
    _ ≤ P {ω | t ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun k => N k ω)} +
        P {ω | t ≤ (Finset.range (n + 1)).sup' Finset.nonempty_range_add_one
          (fun k => (-N) k ω)} := measure_union_le _ _
    _ ≤ ENNReal.ofReal e + ENNReal.ofReal e := add_le_add hPup hPlow
    _ = ENNReal.ofReal (2 * e) := by rw [two_mul, ENNReal.ofReal_add he he]

end OrientedLines.BoundedFreedman
