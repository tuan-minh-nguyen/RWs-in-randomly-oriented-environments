module

public import OrientedLines.Analysis.CountableSeries
public import OrientedLines.Analysis.ReplacementStep
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Independence.Integration
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Gaussian laws and covariance of square-summable coarse series -/

@[expose] public section

namespace OrientedLines
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal
section
variable {X : Type*} [MeasurableSpace X] (ν : Measure X) [IsProbabilityMeasure ν]

theorem hasSubgaussianMGF_infinite_iid_coord (ξ : X → ℝ) (hξ : Measurable ξ)
    (hG : HasSubgaussianMGF ξ 1 ν) (b : ℕ) :
    HasSubgaussianMGF (fun e : ℕ → X => ξ (e b)) 1 (Measure.infinitePi fun _ : ℕ => ν) := by
  have h := measurePreserving_eval_infinitePi (fun _ : ℕ => ν) b
  have hh : HasSubgaussianMGF ξ 1 ((Measure.infinitePi fun _ : ℕ => ν).map (fun e => e b)) :=
    h.map_eq.symm ▸ hG
  exact HasSubgaussianMGF.of_map h.measurable.aemeasurable hh

theorem hasSubgaussianMGF_bounded_centered (ξ : X → ℝ) (hξ : Measurable ξ)
    (hb : ∀ x, |ξ x|≤1) (hmean : ∫ x,ξ x ∂ν=0) : HasSubgaussianMGF ξ 1 ν := by
  have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hξ.aemeasurable
    (Filter.Eventually.of_forall fun x => abs_le.mp (hb x)) hmean
  have he : (‖(1:ℝ)-(-1)‖₊/2)^2=(1:ℝ≥0) := by
    apply NNReal.eq
    norm_num [Real.norm_eq_abs]
  exact he ▸ h

theorem hasSubgaussianMGF_standard_gaussian : HasSubgaussianMGF (id : ℝ → ℝ) 1 (gaussianReal 0 1) := by
  constructor
  · exact fun t => integrable_exp_mul_gaussianReal t
  · intro t
    rw [mgf_id_gaussianReal]
    simp

end

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem hasSubgaussianMGF_weighted_partial (X : ℕ → Ω → ℝ) (hi : iIndepFun X μ)
    (hG : ∀ b,HasSubgaussianMGF (X b) 1 μ) (a : ℕ → ℝ) (N : ℕ) :
    HasSubgaussianMGF (fun ω => ∑ b∈range N,a b*X b ω)
      (∑ b∈range N,(‖a b‖₊)^2) μ := by
  apply HasSubgaussianMGF.sum_of_iIndepFun (hi.comp (fun b x => a b*x) (fun _ => measurable_const.mul measurable_id))
  intro b _
  have h := (hG b).const_mul (a b)
  have he : (⟨(a b)^2,sq_nonneg _⟩ : ℝ≥0)*1=(‖a b‖₊)^2 := by
    rw [mul_one]
    apply NNReal.eq
    change (a b)^2 = ((‖a b‖₊^2 : ℝ≥0):ℝ)
    rw [NNReal.coe_pow,coe_nnnorm,Real.norm_eq_abs,sq_abs]
  exact he ▸ h

omit [IsProbabilityMeasure μ] in
theorem integral_iid_weighted_partial (X : ℕ → Ω → ℝ)
    (hG : ∀ b,HasSubgaussianMGF (X b) 1 μ) (hmean : ∀ b,∫ ω,X b ω ∂μ=0)
    (a : ℕ → ℝ) (N : ℕ) : ∫ ω, ∑ b∈range N,a b*X b ω ∂μ=0 := by
  rw [integral_finsetSum _ (fun b _ => ((hG b).integrable).const_mul _)]
  simp [integral_const_mul,hmean]

omit [IsProbabilityMeasure μ] in
theorem integral_iid_weighted_partial_mul (X : ℕ → Ω → ℝ)
    (hi : iIndepFun X μ) (hG : ∀ b,HasSubgaussianMGF (X b) 1 μ)
    (hmean : ∀ b,∫ ω,X b ω ∂μ=0) (v : ℝ) (hvar : ∀ b,∫ ω,X b ω^2 ∂μ=v)
    (a c : ℕ → ℝ) (N : ℕ) :
    ∫ ω,(∑ b∈range N,a b*X b ω)*(∑ b∈range N,c b*X b ω) ∂μ =
      v*∑ b∈range N,a b*c b := by
  let : ENNReal.HolderTriple 2 2 1 := ⟨by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hprod (b d : ℕ) : Integrable (fun ω => X b ω*X d ω) μ :=
    (show MemLp (X b) 2 μ from (hG b).memLp 2).integrable_mul (show MemLp (X d) 2 μ from (hG d).memLp 2)
  have hI (b d : ℕ) : Integrable (fun ω => a b*X b ω*(c d*X d ω)) μ := by
    convert (hprod b d).const_mul (a b*c d) using 1
    funext ω
    ring
  simp_rw [Finset.sum_mul_sum]
  rw [integral_finsetSum _ (fun b _ => integrable_finsetSum _ (fun d _ => hI b d))]
  simp_rw [integral_finsetSum _ (fun d _ => hI _ d)]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro b hb
  rw [Finset.sum_eq_single b]
  · rw [show (fun ω => a b*X b ω*(c b*X b ω)) = fun ω => (a b*c b)*(X b ω^2) by funext ω; ring,
      integral_const_mul,hvar]
    ring
  · intro d _ hdb
    rw [show (fun ω => a b*X b ω*(c d*X d ω)) = fun ω => (a b*c d)*(X b ω*X d ω) by funext ω; ring,
      integral_const_mul,(hi.indepFun hdb.symm).integral_fun_mul_eq_mul_integral
        (hG b).integrable.aestronglyMeasurable (hG d).integrable.aestronglyMeasurable,hmean,hmean]
    ring
  · exact fun h => (h hb).elim

theorem integral_weighted_partial_pow_le (X : ℕ → Ω → ℝ) (hi : iIndepFun X μ)
    (hG : ∀ b,HasSubgaussianMGF (X b) 1 μ) (a : ℕ → ℝ) (N : ℕ)
    (R : ℝ) (ha : ∑ b∈range N,(a b)^2≤R) (k : ℕ) :
    ∫ ω,|∑ b∈range N,a b*X b ω|^k ∂μ≤2*Real.exp (R/2)*(k.factorial:ℝ) := by
  have h := integral_abs_pow_le (hasSubgaussianMGF_weighted_partial X hi hG a N) k (t:=1) (by norm_num)
  have he : ((∑ b∈range N,‖a b‖₊^2 : ℝ≥0):ℝ) = ∑ b∈range N,(a b)^2 := by
    simp [Real.norm_eq_abs,sq_abs]
  rw [he] at h
  norm_num at h
  refine h.trans ?_
  have hE := Real.exp_le_exp.mpr (show (∑ b∈range N,(a b)^2)/2≤R/2 by linarith)
  calc
    _ ≤ (k.factorial:ℝ)*(2*Real.exp (R/2)) := by gcongr
    _ = _ := by ring

theorem summable_mul_of_sq {a c : ℕ → ℝ} (ha : Summable fun b => (a b)^2)
    (hc : Summable fun b => (c b)^2) : Summable (fun b => a b*c b) := by
  apply Summable.of_norm
  apply Summable.of_nonneg_of_le (fun _ => norm_nonneg _ ) _ ((ha.add hc).div_const 2)
  intro b
  change ‖a b*c b‖≤((a b)^2+(c b)^2)/2
  rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
  nlinarith [sq_abs (a b),sq_abs (c b),sq_nonneg (|a b|-|c b|)]

theorem integral_weighted_limit_mul (X : ℕ → Ω → ℝ)
    (hi : iIndepFun X μ) (hG : ∀ b,HasSubgaussianMGF (X b) 1 μ)
    (hmean : ∀ b,∫ ω,X b ω ∂μ=0) (v : ℝ) (hvar : ∀ b,∫ ω,X b ω^2 ∂μ=v)
    (a c : ℕ → ℝ) (ha : Summable fun b => (a b)^2) (hc : Summable fun b => (c b)^2)
    (f g : Ω → ℝ)
    (hf : TendstoInMeasure μ (fun N ω => ∑ b∈range N,a b*X b ω) atTop f)
    (hg : TendstoInMeasure μ (fun N ω => ∑ b∈range N,c b*X b ω) atTop g) :
    Integrable (fun ω => f ω*g ω) μ ∧
    (∫ ω,f ω*g ω ∂μ)=v*∑' b,a b*c b := by
  let A := fun N ω => ∑ b∈range N,a b*X b ω
  let C := fun N ω => ∑ b∈range N,c b*X b ω
  have hAm (N : ℕ) := hasSubgaussianMGF_weighted_partial X hi hG a N
  have hCm (N : ℕ) := hasSubgaussianMGF_weighted_partial X hi hG c N
  have hA (N : ℕ) : MemLp (A N) 4 μ := (hAm N).memLp 4
  have hC (N : ℕ) : MemLp (C N) 4 μ := (hCm N).memLp 4
  let : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<4), ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hM (N : ℕ) : MemLp (fun ω => A N ω*C N ω) 2 μ :=
    (hC N).mul' (hA N)
  have hlim := tendstoInMeasure_continuous_comp
    (fun N => ((hA N).aestronglyMeasurable.prodMk (hC N).aestronglyMeasurable))
    (tendstoInMeasure_prod (f:=A) (f':=C) hf hg)
    (fun z : ℝ×ℝ => z.1*z.2) (by fun_prop)
  let R := (∑' b,(a b)^2)+(∑' b,(c b)^2)
  have hR₁ (N : ℕ) : ∑ b∈range N,(a b)^2≤R :=
    (ha.sum_le_tsum _ (fun _ _ => sq_nonneg _)).trans (le_add_of_nonneg_right (tsum_nonneg fun _ => sq_nonneg _))
  have hR₂ (N : ℕ) : ∑ b∈range N,(c b)^2≤R :=
    (hc.sum_le_tsum _ (fun _ _ => sq_nonneg _)).trans (le_add_of_nonneg_left (tsum_nonneg fun _ => sq_nonneg _))
  have hfourA (N : ℕ) : Integrable (fun ω => A N ω^4) μ := integrable_pow_of_mem_interior_integrableExpSet (by rw [(hAm N).integrableExpSet_eq_univ]; simp) 4
  have hfourC (N : ℕ) : Integrable (fun ω => C N ω^4) μ := integrable_pow_of_mem_interior_integrableExpSet (by rw [(hCm N).integrableExpSet_eq_univ]; simp) 4
  have hB (N : ℕ) : ∫ ω,(A N ω*C N ω)^2 ∂μ≤2*Real.exp (R/2)*(Nat.factorial 4:ℝ) := by
    calc
      _ ≤ ∫ ω,(A N ω^4+C N ω^4)/2 ∂μ := by
        apply integral_mono ((memLp_two_iff_integrable_sq (hM N).aestronglyMeasurable).mp (hM N))
          ((hfourA N).add (hfourC N) |>.div_const 2)
        intro ω
        change (A N ω*C N ω)^2≤(A N ω^4+C N ω^4)/2
        nlinarith [sq_nonneg (A N ω^2-C N ω^2)]
      _ = ((∫ ω,A N ω^4 ∂μ)+(∫ ω,C N ω^4 ∂μ))/2 := by
        rw [integral_div,integral_add (hfourA N) (hfourC N)]
      _ ≤ _ := by
        have h1 := integral_weighted_partial_pow_le X hi hG a N R (hR₁ N) 4
        have h2 := integral_weighted_partial_pow_le X hi hG c N R (hR₂ N) 4
        have he (z : ℝ) : |z|^4=z^4 := by
          calc
            |z|^4 = (|z|^2)^2 := by ring
            _ = z^4 := by rw [sq_abs]; ring
        simp only [he] at h1 h2
        dsimp [A,C] at *
        linarith
  obtain ⟨hfg,ht⟩ := tendsto_integral_of_sq_moments _ _ hM _ hB hlim
  refine ⟨hfg,tendsto_nhds_unique ht ?_⟩
  simp only [A,C,integral_iid_weighted_partial_mul X hi hG hmean v hvar]
  exact tendsto_const_nhds.mul (summable_mul_of_sq ha hc).hasSum.tendsto_sum_nat

theorem integral_weighted_limit (X : ℕ → Ω → ℝ)
    (hi : iIndepFun X μ) (hG : ∀ b,HasSubgaussianMGF (X b) 1 μ)
    (hmean : ∀ b,∫ ω,X b ω ∂μ=0) (a : ℕ → ℝ) (ha : Summable fun b => (a b)^2)
    (f : Ω → ℝ) (hf : TendstoInMeasure μ (fun N ω => ∑ b∈range N,a b*X b ω) atTop f) :
    Integrable f μ ∧ (∫ ω,f ω ∂μ)=0 := by
  have hM (N : ℕ) : MemLp (fun ω => ∑ b∈range N,a b*X b ω) 2 μ :=
    (hasSubgaussianMGF_weighted_partial X hi hG a N).memLp 2
  let R := ∑' b,(a b)^2
  have hB (N : ℕ) : ∫ ω,(∑ b∈range N,a b*X b ω)^2 ∂μ≤2*Real.exp (R/2)*(Nat.factorial 2:ℝ) := by
    simpa only [sq_abs] using integral_weighted_partial_pow_le X hi hG a N R
      (ha.sum_le_tsum _ (fun _ _ => sq_nonneg _)) 2
  obtain ⟨hfi,ht⟩ := tendsto_integral_of_sq_moments _ _ hM _ hB hf
  exact ⟨hfi,tendsto_nhds_unique ht (by simpa only [integral_iid_weighted_partial X hG hmean] using
    (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:ℝ)) atTop (𝓝 0)))⟩

theorem tendsto_integral_cexp_of_tendstoInMeasure {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ N,AEStronglyMeasurable (f N) μ) (ht : TendstoInMeasure μ f atTop g) (t : ℝ) :
    Tendsto (fun N => ∫ ω,Complex.exp ((f N ω:ℂ)*t*Complex.I) ∂μ) atTop
      (𝓝 (∫ ω,Complex.exp ((g ω:ℂ)*t*Complex.I) ∂μ)) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ms,hms,hae⟩ := (ht.comp hns).exists_seq_tendsto_ae
  refine ⟨ms,?_⟩
  apply tendsto_integral_of_dominated_convergence (fun _ => 1)
  · intro n
    exact (Complex.continuous_exp.comp ((Complex.continuous_ofReal.mul continuous_const).mul continuous_const)).comp_aestronglyMeasurable (hf _)
  · exact integrable_const _
  · intro n
    filter_upwards with ω
    rw [Complex.norm_exp]
    simp
  · filter_upwards [hae] with ω hω
    exact (show Continuous (fun x : ℝ => Complex.exp ((x:ℂ)*t*Complex.I)) by fun_prop).continuousAt.tendsto.comp hω

omit [IsProbabilityMeasure μ] in
theorem hasGaussianLaw_weighted_partial (X : ℕ → Ω → ℝ) (hi : iIndepFun X μ)
    (hG : ∀ b,HasGaussianLaw (X b) μ) (a : ℕ → ℝ) (N : ℕ) :
    HasGaussianLaw (fun ω => ∑ b∈range N,a b*X b ω) μ := by
  classical
  have hI := hi.precomp (show Function.Injective (Subtype.val : ↥(range N) → ℕ) from Subtype.val_injective)
  have hI' := hI.comp (fun b x => a b*x) (fun _ => measurable_const.mul measurable_id)
  have h := iIndepFun.hasGaussianLaw_fun_sum (fun b : ↥(range N) => (hG b).smul (a b)) hI'
  have he : (fun ω => ∑ b : ↥(range N), (a b • X b) ω) = (fun ω => ∑ b∈range N,a b*X b ω) := by
    funext ω
    exact Finset.sum_coe_sort (range N) (fun b => a b*X b ω)
  rw [← he]
  exact h

theorem map_weighted_gaussian_limit (X : ℕ → Ω → ℝ)
    (hi : iIndepFun X μ) (hG : ∀ b,HasSubgaussianMGF (X b) 1 μ)
    (hGauss : ∀ b,HasGaussianLaw (X b) μ)
    (hmean : ∀ b,∫ ω,X b ω ∂μ=0) (hvar : ∀ b,∫ ω,X b ω^2 ∂μ=1)
    (a : ℕ → ℝ) (ha : Summable fun b => (a b)^2)
    (f : Ω → ℝ) (hf : TendstoInMeasure μ (fun N ω => ∑ b∈range N,a b*X b ω) atTop f) :
    μ.map f=gaussianReal 0 (∑' b,(a b)^2).toNNReal := by
  let A := fun N ω => ∑ b∈range N,a b*X b ω
  have hA (N : ℕ) : MemLp (A N) 2 μ := (hasSubgaussianMGF_weighted_partial X hi hG a N).memLp 2
  have hfa : AEMeasurable f μ := (hf.aestronglyMeasurable (fun N => (hA N).aestronglyMeasurable)).aemeasurable
  have : IsProbabilityMeasure (μ.map f) := Measure.isProbabilityMeasure_map hfa
  have hmap (N : ℕ) : μ.map (A N)=gaussianReal 0 (∑ b∈range N,(a b)^2).toNNReal := by
    rw [(hasGaussianLaw_weighted_partial X hi hGauss a N).map_eq_gaussianReal,
      integral_iid_weighted_partial X hG hmean,variance_eq_sub (hA N),
      integral_iid_weighted_partial X hG hmean]
    have h := integral_iid_weighted_partial_mul X hi hG hmean 1 hvar a a N
    simp only [one_mul,← pow_two] at h
    rw [show (∫ ω,(A N ^ 2) ω ∂μ)=∑ b∈range N,(a b)^2 from h]
    simp
  apply Measure.ext_of_charFun
  funext t
  have ht := tendsto_integral_cexp_of_tendstoInMeasure (fun N => (hA N).aestronglyMeasurable) hf t
  have he (N : ℕ) : (∫ ω,Complex.exp ((A N ω:ℂ)*t*Complex.I) ∂μ)=charFun (μ.map (A N)) t := by
    rw [charFun,integral_map (hA N).aemeasurable (by fun_prop)]
    congr 1
    funext ω
    congr 1; rw [Real.inner_apply,Complex.ofReal_mul]
  have hfchar : (∫ ω,Complex.exp ((f ω:ℂ)*t*Complex.I) ∂μ)=charFun (μ.map f) t := by
    rw [charFun,integral_map hfa (by fun_prop)]
    congr 1
    funext ω
    congr 1; rw [Real.inner_apply,Complex.ofReal_mul]
  change Tendsto (fun N => ∫ ω,Complex.exp ((A N ω:ℂ)*t*Complex.I) ∂μ) atTop _ at ht
  simp_rw [he,hfchar,hmap,charFun_gaussianReal] at ht
  rw [charFun_gaussianReal]
  apply tendsto_nhds_unique ht
  have ht' := ha.hasSum.tendsto_sum_nat
  have ht'' : Tendsto (fun N => ((∑ b∈range N,(a b)^2).toNNReal:ℝ)) atTop
      (𝓝 (((∑' b,(a b)^2).toNNReal:ℝ))) := by
    simp only [Real.coe_toNNReal _ (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Real.coe_toNNReal _ (tsum_nonneg fun _ => sq_nonneg _)]
    exact ht'
  exact Complex.continuous_exp.continuousAt.tendsto.comp
    ((tendsto_const_nhds.sub (((Complex.continuous_ofReal.continuousAt.tendsto.comp ht'').mul tendsto_const_nhds).div_const 2)))

variable {K : Type*} [Fintype K]

theorem summable_norm_sq_rows (A : K → ℕ → ℝ) (hA : ∀ k,Summable (fun b => (A k b)^2)) :
    Summable (fun b => ‖fun k => A k b‖^2) := by
  classical
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun b => ?_) (summable_sum (s:=Finset.univ) fun k _ => hA k)
  change ‖fun k => A k b‖^2≤∑ k,(A k b)^2
  have hp : ‖fun k => A k b‖≤Real.sqrt (∑ k,(A k b)^2) := by
    rw [pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)]
    intro k
    have h := Real.sqrt_le_sqrt (Finset.single_le_sum (f:=fun k => (A k b)^2)
      (fun _ _ => sq_nonneg _) (Finset.mem_univ k))
    simpa [Real.sqrt_sq_eq_abs,Real.norm_eq_abs] using h
  calc
    _ ≤ (Real.sqrt (∑ k,(A k b)^2))^2 := pow_le_pow_left₀ (norm_nonneg _) hp 2
    _ = _ := Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

theorem hasGaussianLaw_vector_weighted_limit (X : ℕ → Ω → ℝ)
    (hi : iIndepFun X μ) (hG : ∀ b,HasSubgaussianMGF (X b) 1 μ)
    (hGauss : ∀ b,HasGaussianLaw (X b) μ)
    (hmean : ∀ b,∫ ω,X b ω ∂μ=0) (hvar : ∀ b,∫ ω,X b ω^2 ∂μ=1)
    (A : K → ℕ → ℝ) (hA : ∀ k,Summable (fun b => (A k b)^2))
    (G : Ω → K → ℝ)
    (hGt : TendstoInMeasure μ (fun N ω j => ∑ b∈range N,A j b*X b ω) atTop G) :
    HasGaussianLaw G μ := by
  classical
  let F := fun N ω j => ∑ b∈range N,A j b*X b ω
  have hF (N : ℕ) : AEStronglyMeasurable (F N) μ :=
    (aemeasurable_pi_lambda _ fun k => (hasSubgaussianMGF_weighted_partial X hi hG (A k) N).aemeasurable).aestronglyMeasurable
  have hGm := (hGt.aestronglyMeasurable hF).aemeasurable
  refine ⟨isGaussian_of_map_eq_gaussianReal fun L => ?_⟩
  let a := fun b => L (fun k => A k b)
  have ha : Summable (fun b => (a b)^2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun b => ?_) ((summable_norm_sq_rows A hA).mul_left (‖L‖^2))
    have h := pow_le_pow_left₀ (norm_nonneg (a b)) (L.le_opNorm (fun k => A k b)) 2
    simpa only [Real.norm_eq_abs,sq_abs,mul_pow,a] using h
  have hFt (N : ℕ) (ω : Ω) : L (F N ω)=∑ b∈range N,a b*X b ω := by
    have he : F N ω=∑ b∈range N,X b ω • (fun k => A k b) := by
      funext j
      simp [F,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,mul_comm]
    rw [he,map_sum]
    simp [map_smul,smul_eq_mul,a,mul_comm]
  have ht := tendstoInMeasure_continuous_comp hF hGt L L.continuous
  change TendstoInMeasure μ (fun N ω => L (F N ω)) atTop (fun ω => L (G ω)) at ht
  simp_rw [hFt] at ht
  refine ⟨0,(∑' b,(a b)^2).toNNReal,?_⟩
  rw [AEMeasurable.map_map_of_aemeasurable L.continuous.measurable.aemeasurable hGm]
  exact map_weighted_gaussian_limit X hi hG hGauss hmean hvar a ha _ ht

theorem integral_countable_coord_comp {X : Type*} [MeasurableSpace X]
    (ν : Measure X) [IsProbabilityMeasure ν] (f : X → ℝ) (hf : Measurable f) (b : ℕ) :
    (∫ e : ℕ → X, f (e b) ∂(Measure.infinitePi fun _ : ℕ => ν))=∫ x,f x ∂ν := by
  have h := measurePreserving_eval_infinitePi (fun _ : ℕ => ν) b
  calc
    _ = ∫ x,f x ∂((Measure.infinitePi fun _ : ℕ => ν).map (Function.eval b)) := (integral_map h.measurable.aemeasurable hf.aestronglyMeasurable).symm
    _ = _ := by rw [h.map_eq]

theorem gaussian_countable_coord (b : ℕ) :
    HasGaussianLaw (fun e : ℕ → ℝ => e b) (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) := by
  refine ⟨?_⟩
  rw [(measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) b).map_eq]
  infer_instance

theorem integral_weighted_vector_limit (X : ℕ → Ω → ℝ)
    (hi : iIndepFun X μ) (hG : ∀ b,HasSubgaussianMGF (X b) 1 μ)
    (hmean : ∀ b,∫ ω,X b ω ∂μ=0) (v : ℝ) (hvar : ∀ b,∫ ω,X b ω^2 ∂μ=v)
    (A : K → ℕ → ℝ) (hA : ∀ k,Summable (fun b => (A k b)^2)) (Z : Ω → K → ℝ)
    (hZ : TendstoInMeasure μ (fun N ω j => ∑ b∈range N,A j b*X b ω) atTop Z) :
    (∀ j, Integrable (fun ω => Z ω j) μ ∧ (∫ ω,Z ω j ∂μ)=0) ∧
    (∀ j k, Integrable (fun ω => Z ω j*Z ω k) μ ∧
      (∫ ω,Z ω j*Z ω k ∂μ)=v*∑' b,A j b*A k b) := by
  have hF (N : ℕ) : AEStronglyMeasurable (fun ω j => ∑ b∈range N,A j b*X b ω) μ :=
    (aemeasurable_pi_lambda _ fun k => (hasSubgaussianMGF_weighted_partial X hi hG (A k) N).aemeasurable).aestronglyMeasurable
  have ht (j : K) : TendstoInMeasure μ (fun N ω => ∑ b∈range N,A j b*X b ω) atTop (fun ω => Z ω j) :=
    tendstoInMeasure_continuous_comp hF hZ (fun z => z j) (continuous_apply j)
  exact ⟨fun j => integral_weighted_limit X hi hG hmean (A j) (hA j) _ (ht j),
    fun j k => integral_weighted_limit_mul X hi hG hmean v hvar (A j) (A k) (hA j) (hA k) _ _ (ht j) (ht k)⟩

theorem countable_coarse_gaussian_covariance {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (ξ : X → ℝ) (hξ : Measurable ξ)
    (hb : ∀ x,|ξ x|≤1) (hmean : ∫ x,ξ x ∂μ=0)
    (A : K → ℕ → ℝ) (hA : ∀ k,Summable (fun b => (A k b)^2))
    (Z : (ℕ → X) → K → ℝ) (G : (ℕ → ℝ) → K → ℝ)
    (hZ : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => μ)
      (fun N e j => ∑ b∈range N,A j b*ξ (e b)) atTop Z)
    (hG : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
      (fun N e j => ∑ b∈range N,(Real.sqrt (∫ x,ξ x^2 ∂μ)*A j b)*e b) atTop G) :
    let ν := Measure.infinitePi fun _ : ℕ => μ
    let ρ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
    let v := ∫ x,ξ x^2 ∂μ
    HasGaussianLaw G ρ ∧
    (∀ j, (∫ e,Z e j ∂ν)=0 ∧ (∫ e,G e j ∂ρ)=0) ∧
    (∀ j k, (∫ e,Z e j*Z e k ∂ν)=v*∑' b,A j b*A k b ∧
      (∫ e,G e j*G e k ∂ρ)=v*∑' b,A j b*A k b) := by
  dsimp only
  let ν := Measure.infinitePi fun _ : ℕ => μ
  let ρ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
  let v := ∫ x,ξ x^2 ∂μ
  let Xf := fun b (e : ℕ → X) => ξ (e b)
  let Xg := fun b (e : ℕ → ℝ) => e b
  let B := fun j b => Real.sqrt v*A j b
  have hv : 0≤v := integral_nonneg fun _ => sq_nonneg _
  have hB (j : K) : Summable (fun b => (B j b)^2) := by
    simpa only [B,mul_pow] using (hA j).mul_left ((Real.sqrt v)^2)
  have hif : iIndepFun Xf ν := iIndepFun_infinitePi (X:=fun _ => ξ) fun _ => hξ
  have hig : iIndepFun Xg ρ := iIndepFun_infinitePi (X:=fun _ => id) fun _ => measurable_id
  have hGf (b : ℕ) : HasSubgaussianMGF (Xf b) 1 ν :=
    hasSubgaussianMGF_infinite_iid_coord μ ξ hξ (hasSubgaussianMGF_bounded_centered μ ξ hξ hb hmean) b
  have hGg (b : ℕ) : HasSubgaussianMGF (Xg b) 1 ρ :=
    hasSubgaussianMGF_infinite_iid_coord (gaussianReal 0 1) id measurable_id hasSubgaussianMGF_standard_gaussian b
  have hmf (b : ℕ) : ∫ e,Xf b e ∂ν=0 := (integral_countable_coord_comp μ ξ hξ b).trans hmean
  have hvf (b : ℕ) : ∫ e,Xf b e^2 ∂ν=v := integral_countable_coord_comp μ (fun x => ξ x^2) (hξ.pow_const 2) b
  have hmg (b : ℕ) : ∫ e,Xg b e ∂ρ=0 := by
    rw [show (∫ e,Xg b e ∂ρ)=(∫ x : ℝ,id x ∂gaussianReal 0 1) from integral_countable_coord_comp _ id measurable_id b]
    exact integral_id_gaussianReal
  have hvg (b : ℕ) : ∫ e,Xg b e^2 ∂ρ=1 := by
    rw [show (∫ e,Xg b e^2 ∂ρ)=(∫ x : ℝ,x^2 ∂gaussianReal 0 1) from integral_countable_coord_comp _ (fun x => x^2) (by fun_prop) b]
    simpa using integral_gaussian_pow_succ_succ (1:ℝ≥0) 0
  obtain ⟨hf₁,hf₂⟩ := integral_weighted_vector_limit Xf hif hGf hmf v hvf A hA Z hZ
  obtain ⟨hg₁,hg₂⟩ := integral_weighted_vector_limit Xg hig hGg hmg 1 hvg B hB G hG
  refine ⟨hasGaussianLaw_vector_weighted_limit Xg hig hGg gaussian_countable_coord hmg hvg B hB G hG,
    fun j => ⟨(hf₁ j).2,(hg₁ j).2⟩,fun j k => ⟨(hf₂ j k).2,?_⟩⟩
  rw [(hg₂ j k).2,one_mul]
  simp only [B,show ∀ b,Real.sqrt v*A j b*(Real.sqrt v*A k b)=v*(A j b*A k b) by
    intro b
    rw [show Real.sqrt v*A j b*(Real.sqrt v*A k b)=(Real.sqrt v)^2*(A j b*A k b) by ring,
      Real.sq_sqrt hv],tsum_mul_left]
  rfl

end OrientedLines
