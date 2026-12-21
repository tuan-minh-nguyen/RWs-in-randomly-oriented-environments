module

public import OrientedLines.Discrete.CellRateSeries
public import OrientedLines.Discrete.Measurability
public import Mathlib.Analysis.Complex.LocallyUniformLimit
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Holomorphic continuation of the expected normalized cell energy -/

@[expose] public section
open MeasureTheory Metric Set
open scoped Topology
namespace OrientedLines.Analysis

/-- A power series with uniformly bounded real coefficients on the complex unit disk. -/
noncomputable def ratePowerSeries (a : ℕ → ℝ) (z : ℂ) : ℂ := ∑' n, (a n : ℂ)*z^n

theorem norm_ratePowerSeries_le {a : ℕ → ℝ} {C r : ℝ} (hC : 0≤C)
    (ha : ∀ n, |a n|≤C) (hr : r<1) {z : ℂ} (hz : ‖z‖≤r) :
    ‖ratePowerSeries a z‖≤C/(1-r) := by
  have hr₀ := (norm_nonneg z).trans hz
  have hs := (summable_geometric_of_lt_one hr₀ hr).mul_left C
  have hb (n : ℕ) : ‖(a n : ℂ)*z^n‖≤C*r^n := by
    rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    exact mul_le_mul (ha n) (pow_le_pow_left₀ (norm_nonneg _) hz _) (by positivity) hC
  have h := norm_tsum_le_tsum_norm (hs.of_nonneg_of_le (fun _=>norm_nonneg _) hb)
  exact h.trans (((hs.of_nonneg_of_le (fun _=>norm_nonneg _) hb).tsum_le_tsum hb hs).trans_eq
    (by rw [tsum_mul_left,tsum_geometric_of_lt_one hr₀ hr,div_eq_mul_inv]))

theorem differentiableOn_ratePowerSeries {a : ℕ → ℝ} {C : ℝ} (hC : 0≤C)
    (ha : ∀ n, |a n|≤C) : DifferentiableOn ℂ (ratePowerSeries a) (ball 0 1) := by
  intro z hz
  have hz' : ‖z‖<1 := by simpa [mem_ball,dist_zero_right] using hz
  let r := (‖z‖+1)/2
  have hr₀ : 0≤r := by dsimp [r]; positivity
  have hr : r<1 := by dsimp [r]; linarith
  have hzr : z∈ball (0:ℂ) r := by
    rw [mem_ball,dist_zero_right]
    dsimp [r]; linarith
  have hs := (summable_geometric_of_lt_one hr₀ hr).mul_left C
  have hd : DifferentiableOn ℂ (ratePowerSeries a) (ball 0 r) := by
    apply Complex.differentiableOn_tsum_of_summable_norm hs
    · intro n; fun_prop
    · exact isOpen_ball
    · intro n w hw
      rw [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
      rw [mem_ball,dist_zero_right] at hw
      exact mul_le_mul (ha n) (pow_le_pow_left₀ (norm_nonneg _) hw.le _) (by positivity) hC
  exact (hd.differentiableAt (isOpen_ball.mem_nhds hzr)).differentiableWithinAt

end OrientedLines.Analysis

namespace OrientedLines.Discrete.Box
open Analysis
variable {d : ℕ} (U : Box d)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem aestronglyMeasurable_cellRateCoeff (hU : 0<U.volume) (ρ : ℝ)
    (P : Datum d) {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hm : ∀ x i j, Measurable (fun ω => κ ω x i j)) (n : ℕ) :
    AEStronglyMeasurable (fun ω => U.cellRateCoeff ρ (κ ω) P n) μ := by
  let E := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ↥U.plaquettes => ℝ)
  have hv : Measurable (fun ω (p : ↥U.plaquettes) => κ ω p.val.1 p.val.2.1 p.val.2.2) :=
    measurable_pi_lambda _ (fun p => hm _ _ _)
  have h : AEStronglyMeasurable (fun ω => U.plaquetteRestrict (κ ω)) μ :=
    E.symm.continuous.comp_aestronglyMeasurable hv.aestronglyMeasurable
  have hh := (U.continuous_cellRateCoeff ρ P n).comp_aestronglyMeasurable h
  refine hh.congr (Filter.Eventually.of_forall fun ω => ?_)
  dsimp only [cellRateCoeff]
  have he := U.responseCoefficientCLM_apply hU ρ (κ ω)
  change U.responseCoefficient ρ (U.plaquetteExtend (U.plaquetteRestrict (κ ω))) = U.responseCoefficient ρ (κ ω) at he
  rw [he]

/-- The expected coefficients are bounded by the expected energy at the reference rate. -/
theorem integrable_cellRateCoeff (hU : 0<U.volume) {ρ : ℝ} (hρ : 0<ρ)
    (P : Datum d) {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hm : ∀ x i j, Measurable (fun ω => κ ω x i j))
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) 2 μ) (n : ℕ) :
    Integrable (fun ω => U.cellRateCoeff ρ (κ ω) P n) μ :=
  (U.integrable_coarseForm (fun _ _=>hρ.le) hm hκ P).mono'
    (U.aestronglyMeasurable_cellRateCoeff hU ρ P hm n)
    (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      exact U.abs_cellRateCoeff_le hU hρ (κ ω) P n)

/-- Expected energy divided by the scalar rate average, continued to the unit disk. -/
theorem exists_meanRate_extension (hU : 0<U.volume) {ρ : ℝ} (hρ : 0<ρ)
    (P : Datum d) {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hm : ∀ x i j, Measurable (fun ω => κ ω x i j))
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) 2 μ) :
    let C := ∫ ω, U.coarseForm (fun _ _ => ρ) (κ ω) P.1 P.2 ∂μ
    ∃ g : ℂ → ℂ, DifferentiableOn ℂ g (ball 0 1) ∧
      (∀ r : ℝ, r<1 → ∀ z : ℂ, ‖z‖≤r → ‖g z‖≤C/(1-r)) ∧
      (∀ v : ℝ, 0<v →
        g (rateRatio ρ v : ℝ) =
          (((∫ ω, U.coarseForm (fun _ _ => v) (κ ω) P.1 P.2 ∂μ)/rateAverage ρ v : ℝ) : ℂ)) := by
  intro C
  let b := fun n ω => U.cellRateCoeff ρ (κ ω) P n
  let a := fun n => ∫ ω, b n ω ∂μ
  have hI := U.integrable_coarseForm (fun _ _=>hρ.le) hm hκ P
  have hC : 0≤C := integral_nonneg (fun ω => U.coarseForm_nonneg (fun _ _=>hρ.le) _ _ _)
  have hb (n : ℕ) := U.integrable_cellRateCoeff hU hρ P hm hκ n
  have hbound (n : ℕ) : (∫ ω, ‖b n ω‖ ∂μ)≤C :=
    integral_mono (hb n).norm hI (fun ω => by rw [Real.norm_eq_abs]; exact U.abs_cellRateCoeff_le hU hρ _ _ _)
  have ha (n : ℕ) : |a n|≤C := (norm_integral_le_integral_norm _).trans (hbound n)
  refine ⟨ratePowerSeries a,differentiableOn_ratePowerSeries hC ha,
    fun r hr z hz => norm_ratePowerSeries_le hC ha hr hz,?_⟩
  intro v hv
  let q := rateRatio ρ v
  have hq : |q|<1 := abs_rateRatio_lt_one hρ hv
  have hs := (summable_geometric_of_lt_one (abs_nonneg q) hq).mul_left C
  let f := fun n ω => b n ω*q^n
  have hf (n : ℕ) : Integrable (f n) μ := (hb n).mul_const _
  have hf' (n : ℕ) : (∫ ω, ‖f n ω‖ ∂μ)≤C*|q|^n := by
    change (∫ ω, |b n ω*q^n| ∂μ)≤_
    simp_rw [abs_mul,abs_pow,integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hbound n) (by positivity)
  have hint := integral_tsum_of_summable_integral_norm hf
    (hs.of_nonneg_of_le (fun _=>integral_nonneg (fun _=>norm_nonneg _)) hf')
  have he : ratePowerSeries a (q:ℂ)=(↑(∑' n, a n*q^n):ℂ) := by
    rw [ratePowerSeries,Complex.ofReal_tsum]
    push_cast
    rfl
  change ratePowerSeries a (q:ℂ)=_
  rw [he]
  congr 1
  apply (eq_div_iff (ne_of_gt (rateAverage_pos hρ hv))).2
  simp_rw [U.coarseForm_eq_rateSeries hU hρ hv]
  change _=(∫ ω, rateAverage ρ v*(∑' n, f n ω) ∂μ)
  rw [integral_const_mul,← hint,mul_comm]
  congr 1
  apply tsum_congr
  intro n
  exact (integral_mul_const _ _).symm

end OrientedLines.Discrete.Box
