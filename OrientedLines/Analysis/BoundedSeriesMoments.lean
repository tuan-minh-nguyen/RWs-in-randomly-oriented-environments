module

public import OrientedLines.Analysis.CountableSeries

/-! # Moment estimates for bounded independent-variable series -/

@[expose] public section
namespace OrientedLines
open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A uniform sub-Gaussian moment-generating-function bound passes to a
limit in measure. -/
theorem hasSubgaussianMGF_of_tendstoInMeasure_uniform
    {X : Ω → ℝ} {Xn : ℕ → Ω → ℝ} {c : ℝ≥0}
    (hX : AEStronglyMeasurable X μ)
    (hsub : ∀ n, HasSubgaussianMGF (Xn n) c μ)
    (ht : TendstoInMeasure μ Xn atTop X) :
    HasSubgaussianMGF X c μ := by
  obtain ⟨ns,hns,hae⟩ := ht.exists_seq_tendsto_ae
  let Y := fun n => Xn (ns n)
  have hmeas (t : ℝ) (n : ℕ) :
      AEMeasurable (fun ω => ENNReal.ofReal (Real.exp (t*Y n ω))) μ :=
    ENNReal.measurable_ofReal.comp_aemeasurable (Real.measurable_exp.comp_aemeasurable
      (aemeasurable_const.mul ((hsub (ns n)).memLp 2).aemeasurable))
  have hfin (t : ℝ) (n : ℕ) :
      ∫⁻ ω, ENNReal.ofReal (Real.exp (t*Y n ω)) ∂μ≤ENNReal.ofReal (Real.exp (c*t^2/2)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal ((hsub (ns n)).integrable_exp_mul t)
      (Eventually.of_forall fun ω => (Real.exp_pos _).le)]
    exact ENNReal.ofReal_le_ofReal ((hsub (ns n)).mgf_le t)
  have hkey (t : ℝ) : ∫⁻ ω, ENNReal.ofReal (Real.exp (t*X ω)) ∂μ≤ENNReal.ofReal (Real.exp (c*t^2/2)) := by
    have hcongr : ∫⁻ ω, ENNReal.ofReal (Real.exp (t*X ω)) ∂μ=
        ∫⁻ ω, liminf (fun n => ENNReal.ofReal (Real.exp (t*Y n ω))) atTop ∂μ := by
      apply lintegral_congr_ae
      filter_upwards [hae] with ω hω
      have hc : Tendsto (fun n => ENNReal.ofReal (Real.exp (t*Y n ω))) atTop
          (𝓝 (ENNReal.ofReal (Real.exp (t*X ω)))) :=
        ENNReal.continuous_ofReal.continuousAt.tendsto.comp
          ((Real.continuous_exp.continuousAt.tendsto).comp (hω.const_mul t))
      exact hc.liminf_eq.symm
    rw [hcongr]
    exact (lintegral_liminf_le' (hmeas t)).trans
      (liminf_le_of_frequently_le' (Frequently.of_forall (hfin t)))
  have hint (t : ℝ) : Integrable (fun ω => Real.exp (t*X ω)) μ := by
    refine ⟨(Real.continuous_exp.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable hX,?_⟩
    rw [hasFiniteIntegral_iff_enorm]
    refine lt_of_le_of_lt (le_of_eq ?_) (lt_of_le_of_lt (hkey t) ENNReal.ofReal_lt_top)
    apply lintegral_congr_ae
    filter_upwards [] with ω
    rw [← ofReal_norm,Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
  refine ⟨hint,fun t => ?_⟩
  apply (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1
  exact (ofReal_integral_eq_lintegral_ofReal (hint t)
    (Eventually.of_forall fun ω => (Real.exp_pos _).le)).le.trans (hkey t)

/-- The square-summable series of independent centered variables bounded by
one has the moment-generating-function bound in Section 3.1. -/
theorem exists_bounded_line_series_subgaussian [IsProbabilityMeasure μ]
    (ξ : ℕ → Ω → ℝ) (hi : iIndepFun ξ μ)
    (hm : ∀ b,AEMeasurable (ξ b) μ) (hb : ∀ b,∀ᵐ ω ∂μ,|ξ b ω|≤1)
    (hc : ∀ b,∫ ω,ξ b ω ∂μ=0) (a : ℕ → ℝ) (ha : Summable fun b => (a b)^2) :
    ∃ X : Ω → ℝ, MemLp X 2 μ ∧
      TendstoInMeasure μ (fun n ω => ∑ b∈range n,a b*ξ b ω) atTop X ∧
      HasSubgaussianMGF X ⟨∑' b,(a b)^2,tsum_nonneg fun _ => sq_nonneg _⟩ μ := by
  let c : ℕ → ℝ≥0 := fun b => ⟨(a b)^2,sq_nonneg _⟩
  let C : ℝ≥0 := ⟨∑' b,(a b)^2,tsum_nonneg fun _ => sq_nonneg _⟩
  have hξ (b : ℕ) : HasSubgaussianMGF (ξ b) 1 μ := by
    have hh := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero (a:=(-1:ℝ)) (b:=1) (hm b)
      ((hb b).mono fun ω hω => abs_le.mp hω) (hc b)
    norm_num at hh
    exact hh
  have hI : iIndepFun (fun b ω => a b*ξ b ω) μ :=
    hi.comp (fun b x => a b*x) (fun _ => measurable_const.mul measurable_id)
  have hG (b : ℕ) : HasSubgaussianMGF (fun ω => a b*ξ b ω) (c b) μ := by
    have h := (hξ b).const_mul (a b)
    have he : (⟨(a b)^2,sq_nonneg _⟩ : ℝ≥0)*1=c b := mul_one _
    exact he ▸ h
  obtain ⟨X,hX,ht⟩ := exists_tendstoInMeasure_subgaussian_series _ c hI hG ha
  refine ⟨X,hX,ht,?_⟩
  apply hasSubgaussianMGF_of_tendstoInMeasure_uniform hX.aestronglyMeasurable _ ht
  intro n
  have hn := HasSubgaussianMGF.sum_of_iIndepFun (s:=range n) hI (fun b _ => hG b)
  have hh := ha.sum_le_tsum (range n) (fun b _ => sq_nonneg (a b))
  have hle : (∑ b∈range n,(c b:ℝ))≤(C:ℝ) := hh
  refine ⟨hn.integrable_exp_mul,fun t => (hn.mgf_le t).trans (Real.exp_le_exp.mpr ?_)⟩
  push_cast
  change (∑ b∈range n,(c b:ℝ))*t^2/2≤(C:ℝ)*t^2/2
  nlinarith only [mul_le_mul_of_nonneg_right hle (sq_nonneg t)]

end OrientedLines

namespace OrientedLines
open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem lpNorm_subgaussian_nat_le {X : Ω → ℝ} {c : ℝ≥0} (h : HasSubgaussianMGF X c μ)
    {k : ℕ} (hk : 1≤k) :
    lpNorm X (↑k : ℝ≥0∞) μ≤Real.exp 2*Real.sqrt ((c:ℝ)*k) := by
  rcases eq_or_lt_of_le (show 0≤c from zero_le) with hc|hc
  · subst c
    have hm : MemLp X (↑k : ℝ≥0∞) μ := by exact_mod_cast h.memLp (k:ℝ≥0)
    have he := (lpNorm_eq_zero hm (by exact_mod_cast (show k≠0 by omega))).2 h.ae_eq_zero_of_hasSubgaussianMGF_zero
    simp [he]
  · let Z : Unit→Ω→ℝ := fun _ => X
    have hh := lpNorm_finset_sup_abs_le_of_log_le (X:=Z) hc ({()} : Finset Unit) (by simp)
      (fun _ _ => h) hk (by
        simp only [Finset.card_singleton,Nat.cast_one,mul_one]
        have hkR : (1:ℝ)≤k := by exact_mod_cast hk
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
    have hm : AEStronglyMeasurable X μ := (h.memLp (k:ℝ≥0)).aestronglyMeasurable
    simp only [Finset.sup'_singleton,Z] at hh
    rw [show (fun ω => |X ω|)=|X| from rfl,lpNorm_abs hm] at hh
    exact hh

/-- The moment bound for all real orders at least one. -/
theorem lpNorm_subgaussian_real_le [IsProbabilityMeasure μ] {X : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF X c μ) {k : ℝ} (hk : 1≤k) :
    lpNorm X (ENNReal.ofReal k) μ≤Real.exp 2*Real.sqrt (2*(c:ℝ)*k) := by
  let n := ⌈k⌉₊
  have hn : 1≤n := by exact_mod_cast hk.trans (Nat.le_ceil k)
  have hkn : ENNReal.ofReal k≤(n:ℝ≥0∞) := ENNReal.ofReal_le_natCast.2 (Nat.le_ceil k)
  have hh := lpNorm_subgaussian_nat_le h hn
  have hmem : MemLp X (↑n:ℝ≥0∞) μ := by exact_mod_cast h.memLp (n:ℝ≥0)
  rw [← toReal_eLpNorm hmem.aestronglyMeasurable]
  calc
    _ ≤ (eLpNorm X n μ).toReal := ENNReal.toReal_mono hmem.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le hkn hmem.aestronglyMeasurable)
    _ = lpNorm X n μ := toReal_eLpNorm hmem.aestronglyMeasurable
    _ ≤ Real.exp 2*Real.sqrt ((c:ℝ)*n) := hh
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
      apply Real.sqrt_le_sqrt
      have hN := Nat.ceil_lt_add_one (show 0≤k by linarith)
      have hn2 : (n:ℝ)≤2*k := by dsimp [n]; linarith
      calc
        _ ≤ (c:ℝ)*(2*k) := mul_le_mul_of_nonneg_left hn2 (NNReal.coe_nonneg c)
        _ = _ := by ring


/-- The mixed fourth-moment estimate, without any independence assumption
between the two linear forms. -/
theorem integral_subgaussian_sq_mul_sq_le {X Y : Ω → ℝ} {c d : ℝ≥0}
    (hX : HasSubgaussianMGF X c μ) (hY : HasSubgaussianMGF Y d μ) :
    (∫ ω,X ω^2*Y ω^2 ∂μ)≤16*(Real.exp 2)^4*(c:ℝ)*(d:ℝ) := by
  have hXm : MemLp X 4 μ := by exact_mod_cast hX.memLp 4
  have hYm : MemLp Y 4 μ := by exact_mod_cast hY.memLp 4
  have hXS : MemLp (fun ω => X ω^2) 2 μ := by
    have hh := hXm.norm_rpow_div (2:ℝ≥0∞)
    rw [show (4:ℝ≥0∞)/2=2 by rw [show (4:ℝ≥0∞)=2*2 by norm_num,ENNReal.mul_div_cancel_right (by norm_num) (by simp)]] at hh
    simpa [Real.norm_eq_abs,Real.rpow_two,sq_abs] using hh
  have hYS : MemLp (fun ω => Y ω^2) 2 μ := by
    have hh := hYm.norm_rpow_div (2:ℝ≥0∞)
    rw [show (4:ℝ≥0∞)/2=2 by rw [show (4:ℝ≥0∞)=2*2 by norm_num,ENNReal.mul_div_cancel_right (by norm_num) (by simp)]] at hh
    simpa [Real.norm_eq_abs,Real.rpow_two,sq_abs] using hh
  have hholder := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) (p:=2) (q:=2)
    (by norm_num [Real.holderConjugate_iff])
    (Eventually.of_forall fun ω => sq_nonneg (X ω))
    (Eventually.of_forall fun ω => sq_nonneg (Y ω))
    (by simpa using hXS) (by simpa using hYS)
  have hXb := lpNorm_subgaussian_nat_le hX (k:=4) (by norm_num)
  have hYb := lpNorm_subgaussian_nat_le hY (k:=4) (by norm_num)
  have hx := lpNorm_natCast_eq_integral_pow (p:=4) (by norm_num) hXm
  have hy := lpNorm_natCast_eq_integral_pow (p:=4) (by norm_num) hYm
  have hx4 : ∫ ω,X ω^4 ∂μ≤(Real.exp 2*Real.sqrt ((c:ℝ)*4))^4 := by
    have h := pow_le_pow_left₀ lpNorm_nonneg hXb 4
    rw [hx] at h
    have he (z : ℝ) : |z|^4=z^4 := by
      calc
        _ = (|z|^2)^2 := by ring
        _ = (z^2)^2 := by rw [sq_abs]
        _ = _ := by ring
    simpa only [he,Nat.cast_ofNat] using h
  have hy4 : ∫ ω,Y ω^4 ∂μ≤(Real.exp 2*Real.sqrt ((d:ℝ)*4))^4 := by
    have h := pow_le_pow_left₀ lpNorm_nonneg hYb 4
    rw [hy] at h
    have he (z : ℝ) : |z|^4=z^4 := by
      calc
        _ = (|z|^2)^2 := by ring
        _ = (z^2)^2 := by rw [sq_abs]
        _ = _ := by ring
    simpa only [he,Nat.cast_ofNat] using h
  have hXs : Real.sqrt (∫ ω,X ω^4 ∂μ)≤(Real.exp 2)^2*(4*(c:ℝ)) := by
    refine (Real.sqrt_le_sqrt hx4).trans_eq ?_
    rw [show (Real.exp 2*Real.sqrt ((c:ℝ)*4))^4=((Real.exp 2*Real.sqrt ((c:ℝ)*4))^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg _),mul_pow,Real.sq_sqrt (by positivity)]
    ring
  have hYs : Real.sqrt (∫ ω,Y ω^4 ∂μ)≤(Real.exp 2)^2*(4*(d:ℝ)) := by
    refine (Real.sqrt_le_sqrt hy4).trans_eq ?_
    rw [show (Real.exp 2*Real.sqrt ((d:ℝ)*4))^4=((Real.exp 2*Real.sqrt ((d:ℝ)*4))^2)^2 by ring,
      Real.sqrt_sq (sq_nonneg _),mul_pow,Real.sq_sqrt (by positivity)]
    ring
  refine hholder.trans ?_
  simp only [Real.rpow_two,← pow_mul,show (2:ℕ)*2=4 by norm_num]
  rw [← Real.sqrt_eq_rpow,← Real.sqrt_eq_rpow]
  exact (mul_le_mul hXs hYs (Real.sqrt_nonneg _) (by positivity)).trans_eq (by ring)

end OrientedLines
