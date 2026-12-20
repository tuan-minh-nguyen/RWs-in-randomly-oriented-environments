module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import OrientedLines.Analysis.TorusFourier
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# The Taylor coefficients of `(profiles)`

The spatial comparison in Section 4 compares the coarse coefficients with the fine response at each spatial point by
expanding a coarse multiplier on a cell `Q` of side `R`,

`e^{iξ·(x - x_Q)} = ∑_α ((iRξ)^α/α!)((x - x_Q)/R)^α`,

and then observes: *for `x ∈ Q`, the sum of the absolute Taylor coefficients is at most
`exp(∑_j R|ξ_j|) ≤ e³`.* This file proves that observation. Each coordinate contributes a
one-dimensional series whose partial sums are bounded by `exp(R|ξ_j|)`, because the point lies
in the cell and so `|x_j - x_{Q,j}|/R ≤ 1`; the three multiply to `exp(∑_j R|ξ_j|)`, and on the
range of frequencies the multiplier is cut off to, each `R|ξ_j| ≤ 1`.

## Main results

* `OrientedLines.Analysis.sum_abs_taylor_le`: the one-dimensional bound.
* `OrientedLines.Analysis.prod_exp_le_exp_three`: the three-dimensional bound by `e³`.
* The exact multivariate Taylor series and its absolute factorial bound.
-/

@[expose] public section

namespace OrientedLines.Analysis

open Finset

/-- **the absolute Taylor coefficients of one coordinate** sum to at most `exp a`, for a point
of the cell. -/
theorem sum_abs_taylor_le {a t : ℝ} (ha : 0 ≤ a) (ht : |t| ≤ 1) (n : ℕ) :
    ∑ k ∈ range n, a ^ k / (Nat.factorial k) * |t| ^ k ≤ Real.exp a := by
  refine le_trans (Finset.sum_le_sum fun k _ => ?_) (Real.sum_le_exp_of_nonneg ha n)
  have hpow : |t| ^ k ≤ 1 := pow_le_one₀ (abs_nonneg t) ht
  have hnn : (0:ℝ) ≤ a ^ k / (Nat.factorial k) := by positivity
  calc a ^ k / (Nat.factorial k) * |t| ^ k
      ≤ a ^ k / (Nat.factorial k) * 1 := mul_le_mul_of_nonneg_left hpow hnn
    _ = a ^ k / (Nat.factorial k) := mul_one _

/-- **the three coordinates multiply**: on the range of frequencies the multiplier is cut off
to, with `R|ξ_j| ≤ 1`, the product of the three bounds is at most `e³`. -/
theorem prod_exp_le_exp_three {a₁ a₂ a₃ : ℝ} (h₁ : a₁ ≤ 1) (h₂ : a₂ ≤ 1) (h₃ : a₃ ≤ 1) :
    Real.exp a₁ * Real.exp a₂ * Real.exp a₃ ≤ Real.exp 3 := by
  rw [← Real.exp_add, ← Real.exp_add]
  exact Real.exp_le_exp.2 (by linarith)

end OrientedLines.Analysis

open scoped Topology
open Finset Filter
namespace OrientedLines.Analysis
set_option maxHeartbeats 500000

theorem tendsto_exp_profile_rect (w₁ w₂ w₃ : ℂ) (t₁ t₂ t₃ : ℝ) :
    Tendsto (fun N : ℕ => ∑ a ∈ (range N) ×ˢ ((range N) ×ˢ (range N)),
      ((w₁^a.1 / a.1.factorial)*(w₂^a.2.1 / a.2.1.factorial)*(w₃^a.2.2 / a.2.2.factorial)) *
        ((t₁:ℂ)^a.1*(t₂:ℂ)^a.2.1*(t₃:ℂ)^a.2.2)) atTop
      (𝓝 (Complex.exp (w₁*t₁+w₂*t₂+w₃*t₃))) := by
  let f := fun (w : ℂ) (t : ℝ) (j : ℕ) => (w*t)^j / (j.factorial:ℂ)
  have ht (w : ℂ) (t : ℝ) : Tendsto (fun N : ℕ => ∑ j ∈ range N, f w t j) atTop (𝓝 (Complex.exp (w*t))) := by
    rw [Complex.exp_eq_exp_ℂ]
    exact (NormedSpace.expSeries_div_hasSum_exp (w*(t:ℂ))).tendsto_sum_nat
  have h := (ht w₁ t₁).mul ((ht w₂ t₂).mul (ht w₃ t₃))
  rw [Complex.exp_add,Complex.exp_add]
  simp only [mul_assoc] at *
  apply h.congr
  intro N
  rw [Finset.sum_mul,Finset.sum_product]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h₁ : f w₁ t₁ a * (∑ j ∈ range N, f w₂ t₂ j) = ∑ j ∈ range N, f w₁ t₁ a * f w₂ t₂ j := Finset.mul_sum _ _ _
  rw [← mul_assoc,h₁,Finset.sum_mul,Finset.sum_product]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [f,mul_pow,div_eq_mul_inv]
  ring
theorem hasSum_profile_factorial :
    HasSum (fun a : ℕ × ℕ × ℕ => (1:ℝ)/a.1.factorial/a.2.1.factorial/a.2.2.factorial)
      (Real.exp 3) := by
  have h : HasSum (fun j : ℕ => (1:ℝ)/j.factorial) (Real.exp 1) := by
    rw [Real.exp_eq_exp_ℝ]
    simpa only [one_pow] using NormedSpace.expSeries_div_hasSum_exp (1:ℝ)
  have hnorm : Summable fun j : ℕ => ‖(1:ℝ)/j.factorial‖ := by
    simpa only [one_pow] using NormedSpace.norm_expSeries_div_summable (1:ℝ)
  have hh : HasSum (fun a : ℕ × ℕ => (1:ℝ)/a.1.factorial * (1/a.2.factorial)) (Real.exp 1 * Real.exp 1) :=
    h.mul h (summable_mul_of_summable_norm hnorm hnorm)
  have hp : HasSum (fun a : ℕ × ℕ × ℕ => (1:ℝ)/a.1.factorial * ((1/a.2.1.factorial)*(1/a.2.2.factorial)))
    (Real.exp 1 * (Real.exp 1 * Real.exp 1)) :=
    h.mul hh (summable_mul_of_summable_norm hnorm (hnorm.mul_norm hnorm))
  have he : Real.exp 3 = Real.exp 1 * (Real.exp 1 * Real.exp 1) := by
    rw [← Real.exp_add,← Real.exp_add]; norm_num
  rw [he]
  exact hp.congr_fun fun a => by
    simp only [div_eq_mul_inv,one_mul]
    ring

theorem norm_profile_term_le (w₁ w₂ w₃ : ℂ) (h₁ : ‖w₁‖≤1) (h₂ : ‖w₂‖≤1) (h₃ : ‖w₃‖≤1)
    (a : ℕ × ℕ × ℕ) :
    ‖(w₁^a.1 / a.1.factorial)*(w₂^a.2.1 / a.2.1.factorial)*(w₃^a.2.2 / a.2.2.factorial)‖≤
      (1:ℝ)/a.1.factorial/a.2.1.factorial/a.2.2.factorial := by
  simp only [norm_mul,norm_div,norm_pow,Complex.norm_natCast]
  have ha : ‖w₁‖^a.1≤1 := pow_le_one₀ (norm_nonneg _) h₁
  have hb : ‖w₂‖^a.2.1≤1 := pow_le_one₀ (norm_nonneg _) h₂
  have hc : ‖w₃‖^a.2.2≤1 := pow_le_one₀ (norm_nonneg _) h₃
  calc
    _ ≤ (1/(a.1.factorial:ℝ))*(1/(a.2.1.factorial:ℝ))*(1/(a.2.2.factorial:ℝ)) := by gcongr
    _ = _ := by ring


theorem hasSum_spatial_profile (w₁ w₂ w₃ : ℂ) (t₁ t₂ t₃ : ℝ)
    (h₁ : ‖w₁‖≤1) (h₂ : ‖w₂‖≤1) (h₃ : ‖w₃‖≤1)
    (ht₁ : |t₁|≤1) (ht₂ : |t₂|≤1) (ht₃ : |t₃|≤1) :
    HasSum (fun a : ℕ × ℕ × ℕ =>
      ((w₁^a.1 / a.1.factorial)*(w₂^a.2.1 / a.2.1.factorial)*(w₃^a.2.2 / a.2.2.factorial)) *
        ((t₁:ℂ)^a.1*(t₂:ℂ)^a.2.1*(t₃:ℂ)^a.2.2))
      (Complex.exp (w₁*t₁+w₂*t₂+w₃*t₃)) := by
  apply hasSum_of_subseq_of_summable _ _ (tendsto_exp_profile_rect w₁ w₂ w₃ t₁ t₂ t₃)
  · apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ hasSum_profile_factorial.summable
    intro a
    rw [norm_mul]
    have hta : ‖(t₁:ℂ)^a.1*(t₂:ℂ)^a.2.1*(t₃:ℂ)^a.2.2‖ ≤ 1 := by
      simp only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
      have ha := pow_le_one₀ (abs_nonneg t₁) ht₁ (n:=a.1)
      have hb := pow_le_one₀ (abs_nonneg t₂) ht₂ (n:=a.2.1)
      have hc := pow_le_one₀ (abs_nonneg t₃) ht₃ (n:=a.2.2)
      calc
        _ ≤ (1:ℝ)*1*1 := by gcongr
        _ = 1 := by ring
    exact (mul_le_of_le_one_right (norm_nonneg _) hta).trans (norm_profile_term_le w₁ w₂ w₃ h₁ h₂ h₃ a)
  · have hpair : Tendsto (fun N : ℕ => (range N,range N)) atTop (atTop : Filter (Finset ℕ × Finset ℕ)) := by
      rw [← prod_atTop_atTop_eq]
      exact tendsto_finset_range.prodMk tendsto_finset_range
    have hprod : Tendsto (fun N : ℕ => (range N) ×ˢ (range N)) atTop atTop :=
      tendsto_finsetProd_atTop.comp hpair
    have hpair' : Tendsto (fun N : ℕ => (range N,range N ×ˢ range N)) atTop
      (atTop : Filter (Finset ℕ × Finset (ℕ × ℕ))) := by
      rw [← prod_atTop_atTop_eq]
      exact tendsto_finset_range.prodMk hprod
    exact tendsto_finsetProd_atTop.comp hpair'
end OrientedLines.Analysis

open MeasureTheory Filter
open scoped ENNReal Topology
namespace OrientedLines.Analysis
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem exists_bounded_multiplier (m : Lp ℂ 2 μ) (f : Ω → ℂ)
    (hf : AEStronglyMeasurable f μ) {C : ℝ} (hC : 0≤C)
    (hb : ∀ᵐ ω ∂μ, m ω ≠ 0 → ‖f ω‖ ≤ C) :
    ∃ g : Lp ℂ 2 μ, (⇑g =ᵐ[μ] fun ω => f ω * m ω) ∧ ‖g‖≤C*‖m‖ := by
  have h : ∀ᵐ ω ∂μ, ‖f ω*m ω‖ ≤ C*‖m ω‖ := by
    filter_upwards [hb] with ω hω
    by_cases hm : m ω=0
    · simp [hm]
    · rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hω hm) (norm_nonneg _)
  have hm : MemLp (fun ω => f ω*m ω) 2 μ :=
    ((Lp.memLp m).norm.const_mul C).mono' (hf.mul (Lp.aestronglyMeasurable m)) h
  refine ⟨hm.toLp _,hm.coeFn_toLp,?_⟩
  have hnorm : ‖hm.toLp _‖ ≤ ‖((C:ℂ) • m)‖ := by
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hm.coeFn_toLp,Lp.coeFn_smul (C:ℂ) m,h] with ω he hg hω
    rw [he,hg]
    change ‖f ω * m ω‖ ≤ ‖(C:ℂ) * m ω‖
    simpa only [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC] using hω
  simpa only [norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hC] using hnorm

theorem exists_profile_terms (m : Lp ℂ 2 μ) (w₁ w₂ w₃ : Ω → ℂ)
    (hw₁ : AEStronglyMeasurable w₁ μ) (hw₂ : AEStronglyMeasurable w₂ μ)
    (hw₃ : AEStronglyMeasurable w₃ μ)
    (hb : ∀ᵐ ω ∂μ, m ω ≠ 0 → ‖w₁ ω‖≤1 ∧ ‖w₂ ω‖≤1 ∧ ‖w₃ ω‖≤1) :
    ∃ g : (ℕ × ℕ × ℕ) → Lp ℂ 2 μ,
      (∀ a, ⇑(g a) =ᵐ[μ] fun ω =>
        ((w₁ ω^a.1 / a.1.factorial)*(w₂ ω^a.2.1 / a.2.1.factorial)*(w₃ ω^a.2.2 / a.2.2.factorial))*m ω) ∧
      (∀ a, ‖g a‖≤((1:ℝ)/a.1.factorial/a.2.1.factorial/a.2.2.factorial)*‖m‖) := by
  classical
  have h (a : ℕ × ℕ × ℕ) := exists_bounded_multiplier m
    (fun ω => (w₁ ω^a.1 / a.1.factorial)*(w₂ ω^a.2.1 / a.2.1.factorial)*(w₃ ω^a.2.2 / a.2.2.factorial))
    (by simp only [div_eq_mul_inv]; exact (((hw₁.pow a.1).mul aestronglyMeasurable_const).mul ((hw₂.pow a.2.1).mul aestronglyMeasurable_const) |>.mul ((hw₃.pow a.2.2).mul aestronglyMeasurable_const)))
    (by positivity : (0:ℝ) ≤ 1/a.1.factorial/a.2.1.factorial/a.2.2.factorial)
    (by filter_upwards [hb] with ω hω hm
        exact norm_profile_term_le _ _ _ (hω hm).1 (hω hm).2.1 (hω hm).2.2 a)
  choose g hg hgn using h
  exact ⟨g,hg,hgn⟩


theorem exists_profile_expansion (m : Lp ℂ 2 μ) (w₁ w₂ w₃ : Ω → ℂ)
    (hw₁ : AEStronglyMeasurable w₁ μ) (hw₂ : AEStronglyMeasurable w₂ μ)
    (hw₃ : AEStronglyMeasurable w₃ μ)
    (hb : ∀ᵐ ω ∂μ, m ω ≠ 0 → ‖w₁ ω‖≤1 ∧ ‖w₂ ω‖≤1 ∧ ‖w₃ ω‖≤1) :
    ∃ g : (ℕ × ℕ × ℕ) → Lp ℂ 2 μ,
      (∀ a, ⇑(g a) =ᵐ[μ] fun ω =>
        ((w₁ ω^a.1 / a.1.factorial)*(w₂ ω^a.2.1 / a.2.1.factorial)*(w₃ ω^a.2.2 / a.2.2.factorial))*m ω) ∧
      (∀ a, ‖g a‖≤((1:ℝ)/a.1.factorial/a.2.1.factorial/a.2.2.factorial)*‖m‖) ∧
      (∀ (t₁ t₂ t₃ : ℝ), |t₁|≤1 → |t₂|≤1 → |t₃|≤1 →
        ∃ h : Lp ℂ 2 μ,
        HasSum (fun a => ((t₁:ℂ)^a.1*(t₂:ℂ)^a.2.1*(t₃:ℂ)^a.2.2) • g a) h ∧
          (⇑h =ᵐ[μ] fun ω => Complex.exp (w₁ ω*t₁+w₂ ω*t₂+w₃ ω*t₃)*m ω)) := by
  obtain ⟨g,hg,hgn⟩ := exists_profile_terms m w₁ w₂ w₃ hw₁ hw₂ hw₃ hb
  refine ⟨g,hg,hgn,?_⟩
  intro t₁ t₂ t₃ ht₁ ht₂ ht₃
  let c := fun a : ℕ × ℕ × ℕ => (t₁:ℂ)^a.1*(t₂:ℂ)^a.2.1*(t₃:ℂ)^a.2.2
  have hc (a : ℕ × ℕ × ℕ) : ‖c a‖≤1 := by
    simp only [c,norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs]
    have ha := pow_le_one₀ (abs_nonneg t₁) ht₁ (n:=a.1)
    have hb' := pow_le_one₀ (abs_nonneg t₂) ht₂ (n:=a.2.1)
    have hc' := pow_le_one₀ (abs_nonneg t₃) ht₃ (n:=a.2.2)
    calc
      _ ≤ (1:ℝ)*1*1 := by gcongr
      _ = 1 := by ring
  have hs : Summable (fun a => ‖c a • g a‖) := by
    apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _) _ (hasSum_profile_factorial.summable.mul_right ‖m‖)
    intro a
    rw [norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc a)).trans (hgn a)
  let h := ∑' a, c a • g a
  refine ⟨h,hs.of_norm.hasSum,?_⟩
  have hsum := Lp.hasSum_coeFn_tsum (f := fun a => c a • g a)
    (tsum_enorm_ne_top_iff_summable_norm.mpr hs)
  have hsmul : ∀ᵐ ω ∂μ, ∀ a, (c a • g a) ω = c a • g a ω :=
    ae_all_iff.mpr (fun a => Lp.coeFn_smul (c a) (g a))
  filter_upwards [hsum,hsmul,ae_all_iff.mpr hg,hb] with ω hω hsm hg' hw
  have hp : HasSum (fun a => (c a • g a) ω)
    (Complex.exp (w₁ ω*t₁+w₂ ω*t₂+w₃ ω*t₃)*m ω) := by
    by_cases hm : m ω = 0
    · simp only [hm,mul_zero]
      apply hasSum_zero.congr_fun
      intro a
      rw [hsm a,hg' a,hm,mul_zero,smul_zero]
    · have hb' := hw hm
      apply ((hasSum_spatial_profile (w₁ ω) (w₂ ω) (w₃ ω) t₁ t₂ t₃
        hb'.1 hb'.2.1 hb'.2.2 ht₁ ht₂ ht₃).mul_right (m ω)).congr_fun
      intro a
      rw [hsm a,hg' a,smul_eq_mul]
      dsimp [c]
      ring
  exact hω.unique hp

end OrientedLines.Analysis

open MeasureTheory Filter Finset Set AddCircle
open scoped ENNReal Topology
namespace OrientedLines.Analysis
local instance positiveProfilePeriod : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

noncomputable def profileRepresentative (θ : AddCircle (2*Real.pi)) : ℝ :=
  (AddCircle.measurableEquivIoc (2*Real.pi) (-Real.pi) θ : ℝ)

theorem measurable_profileRepresentative : Measurable profileRepresentative :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIoc (2*Real.pi) (-Real.pi)).measurable

@[simp] theorem coe_profileRepresentative (θ : AddCircle (2*Real.pi)) :
    (profileRepresentative θ : AddCircle (2*Real.pi))=θ :=
  AddCircle.coe_equivIoc

theorem abs_profileRepresentative_eq_norm (θ : AddCircle (2*Real.pi)) :
    |profileRepresentative θ|=‖θ‖ := by
  have h := (AddCircle.measurableEquivIoc (2*Real.pi) (-Real.pi) θ).property
  have hh : |profileRepresentative θ| ≤ (2*Real.pi)/2 := by
    apply abs_le.mpr
    constructor
    · change -(2*Real.pi/2)≤profileRepresentative θ
      have h' : -Real.pi < profileRepresentative θ := h.1
      linarith
    · have h' : profileRepresentative θ ≤ -Real.pi+2*Real.pi := h.2
      linarith
  have hn := (AddCircle.norm_coe_eq_abs_iff (2*Real.pi) (by positivity : (2*Real.pi) ≠ 0)).mpr
    (by simpa only [abs_of_pos (by positivity : 0<2*Real.pi)] using hh)
  rw [coe_profileRepresentative] at hn
  exact hn.symm

theorem fourier_profileRepresentative (k : ℤ) (θ : AddCircle (2*Real.pi)) :
    fourier k θ = Complex.exp (Complex.I*(profileRepresentative θ:ℂ)*(k:ℂ)) := by
  conv_lhs => rw [← coe_profileRepresentative θ]
  rw [fourier_coe_apply]
  congr 1
  push_cast
  have hpi : (Real.pi:ℂ) ≠ 0 := by exact_mod_cast Real.pi_pos.ne'
  field_simp

theorem torusChar_profileRepresentative {ι : Type*} [Fintype ι] (e : Fin 2 ≃ ι)
    (z : ι → ℤ) (θ : ι → AddCircle (2*Real.pi)) :
    torusChar z θ = Complex.exp
      (Complex.I*(profileRepresentative (θ (e 0)):ℂ)*(z (e 0):ℂ)+
       Complex.I*(profileRepresentative (θ (e 1)):ℂ)*(z (e 1):ℂ)) := by
  unfold torusChar
  rw [← e.prod_comp]
  rw [Fin.prod_univ_two]
  rw [fourier_profileRepresentative,fourier_profileRepresentative,Complex.exp_add]


theorem exists_torus_profile_expansion {ι : Type*} [Fintype ι] (e : Fin 2 ≃ ι)
    (m : Lp ℂ 2 (torusMeasure ι (2*Real.pi))) {R : ℝ} (hR : 0<R)
    (hm : ∀ᵐ θ ∂torusMeasure ι (2*Real.pi),
      m θ≠0 → ∑ j, ‖θ j‖^2≤(R⁻¹)^2) :
    ∃ g : (ℕ × ℕ × ℕ) → Lp ℂ 2 (torusMeasure ι (2*Real.pi)),
      (∀ a, ∀ᵐ θ ∂torusMeasure ι (2*Real.pi), m θ=0 → g a θ=0) ∧
      (∀ a, ‖g a‖≤((1:ℝ)/a.1.factorial/a.2.1.factorial/a.2.2.factorial)*‖m‖) ∧
      (∀ z : ι → ℤ, (∀ j, |(z j:ℝ)|≤R) →
        HasSum (fun a => ((((z (e 0):ℝ)/R:ℝ):ℂ)^a.1 *
          (((z (e 1):ℝ)/R:ℝ):ℂ)^a.2.1 * (0:ℂ)^a.2.2) • g a) (charMul z m)) := by
  classical
  let w := fun i : Fin 2 => fun θ : ι → AddCircle (2*Real.pi) =>
    Complex.I*(R:ℂ)*(profileRepresentative (θ (e i)):ℂ)
  have hw (i : Fin 2) : AEStronglyMeasurable (w i) (torusMeasure ι (2*Real.pi)) := by
    apply Measurable.aestronglyMeasurable
    exact measurable_const.mul (Complex.measurable_ofReal.comp (measurable_profileRepresentative.comp (measurable_pi_apply _)))
  have hb : ∀ᵐ θ ∂torusMeasure ι (2*Real.pi), m θ≠0 → ‖w 0 θ‖≤1 ∧ ‖w 1 θ‖≤1 ∧ ‖(0:ℂ)‖≤1 := by
    filter_upwards [hm] with θ hθ hne
    have hb' (i : Fin 2) : ‖θ (e i)‖≤R⁻¹ := by
      apply (sq_le_sq₀ (norm_nonneg _) (inv_nonneg.mpr hR.le)).mp
      exact (Finset.single_le_sum (f := fun j => ‖θ j‖^2) (fun _ _ => sq_nonneg _) (mem_univ (e i))).trans (hθ hne)
    have hc (i : Fin 2) : ‖w i θ‖≤1 := by
      simp only [w,norm_mul,Complex.norm_I,one_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hR,abs_profileRepresentative_eq_norm]
      exact (mul_le_mul_of_nonneg_left (hb' i) hR.le).trans_eq (mul_inv_cancel₀ hR.ne')
    exact ⟨hc 0,hc 1,by simp⟩
  obtain ⟨g,hg,hgn,hs⟩ := exists_profile_expansion m (w 0) (w 1) (fun _ => 0) (hw 0) (hw 1)
    aestronglyMeasurable_const hb
  refine ⟨g,?_,hgn,?_⟩
  · intro a
    filter_upwards [hg a] with θ he hzero
    rw [he,hzero,mul_zero]
  · intro z hz
    have ht (i : Fin 2) : |(z (e i):ℝ)/R|≤1 := by
      rw [abs_div,abs_of_pos hR]
      exact (div_le_one hR).mpr (hz (e i))
    obtain ⟨h,hh,he⟩ := hs ((z (e 0):ℝ)/R) ((z (e 1):ℝ)/R) 0 (ht 0) (ht 1) (by norm_num)
    have hEq : h=charMul z m := by
      apply Lp.ext
      filter_upwards [he,coeFn_charMul z m] with θ hθ hmul
      rw [hθ,hmul,torusChar_profileRepresentative e]
      congr 2
      dsimp [w]
      push_cast
      have hR' : (R:ℂ)≠0 := by exact_mod_cast hR.ne'
      field_simp
      ring
    rw [← hEq]
    simpa only [Complex.ofReal_zero] using hh

end OrientedLines.Analysis
