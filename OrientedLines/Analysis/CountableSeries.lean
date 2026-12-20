module

public import OrientedLines.Analysis.SubgaussianMoments
public import OrientedLines.Analysis.OperatorTruncation
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Function.UniformIntegrable
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! # Convergence of square-summable independent sub-Gaussian series -/

@[expose] public section

namespace OrientedLines
open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem integral_sq_le_of_hasSubgaussianMGF {f : Ω → ℝ} {c : ℝ≥0}
    (h : HasSubgaussianMGF f c μ) :
    ∫ ω, (f ω)^2 ∂μ ≤ 4*Real.exp (1/2)*(c:ℝ) := by
  rcases eq_or_lt_of_le (show 0≤c from zero_le) with hc|hc
  · subst c
    have he := h.ae_eq_zero_of_hasSubgaussianMGF_zero
    have he' : (fun ω => f ω^2) =ᵐ[μ] (fun _ => (0:ℝ)) := by
      filter_upwards [he] with ω hω
      simp [hω]
    rw [integral_congr_ae he']
    simp
  · have hh := integral_abs_pow_le_sqrt h hc 2
    rw [Real.sq_sqrt (NNReal.coe_nonneg _)] at hh
    calc
      _ ≤ 2*Real.exp (1/2)*(Nat.factorial 2:ℝ)*(c:ℝ) := by simpa only [sq_abs] using hh
      _ = _ := by norm_num; left; ring

theorem dist_toLp_two_eq_sqrt {f g : Ω → ℝ} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    dist (hf.toLp f) (hg.toLp g) = Real.sqrt (∫ ω, (f ω-g ω)^2 ∂μ) := by
  rw [Lp.dist_edist,Lp.edist_toLp_toLp]
  rw [(hf.sub hg).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
  simp only [ENNReal.toReal_ofNat,invOf_eq_inv, Pi.sub_apply,Real.norm_eq_abs,Real.rpow_two,sq_abs]
  rw [ENNReal.toReal_ofReal (Real.rpow_nonneg (integral_nonneg fun _ => sq_nonneg _) _),Real.sqrt_eq_rpow]
  norm_num

theorem exists_tendstoInMeasure_subgaussian_series
    (f : ℕ → Ω → ℝ) (c : ℕ → ℝ≥0) (hi : iIndepFun f μ)
    (hG : ∀ i, HasSubgaussianMGF (f i) (c i) μ)
    (hs : Summable (fun i => (c i:ℝ))) :
    ∃ g : Ω → ℝ, MemLp g 2 μ ∧
      TendstoInMeasure μ (fun n ω => ∑ i ∈ range n, f i ω) atTop g := by
  let S := fun n (ω : Ω) => ∑ i ∈ range n, f i ω
  have hSG (n : ℕ) : HasSubgaussianMGF (S n) (∑ i ∈ range n,c i) μ :=
    HasSubgaussianMGF.sum_of_iIndepFun hi (fun i _ => hG i)
  have hS (n : ℕ) : MemLp (S n) 2 μ := by simpa using (hSG n).memLp 2
  let u := fun n => (hS n).toLp (S n)
  have hsum : Tendsto (fun n => ∑ i ∈ range n,(c i:ℝ)) atTop (𝓝 (∑' i,(c i:ℝ))) :=
    hs.hasSum.tendsto_sum_nat
  have hC := Metric.cauchySeq_iff'.mp (hsum.cauchySeq)
  have hdist {m n : ℕ} (hmn : m≤n) :
      dist (u n) (u m) ≤ Real.sqrt (4*Real.exp (1/2)*(∑ i ∈ Ico m n,(c i:ℝ))) := by
    rw [dist_toLp_two_eq_sqrt (hS n) (hS m)]
    apply Real.sqrt_le_sqrt
    have he (ω : Ω) : S n ω-S m ω = ∑ i ∈ Ico m n,f i ω := by
      dsimp [S]
      have hh := sum_range_add_sum_Ico (fun i => f i ω) hmn
      linarith
    simp_rw [he]
    have h := integral_sq_le_of_hasSubgaussianMGF
      (HasSubgaussianMGF.sum_of_iIndepFun (s := Ico m n) hi (fun i _ => hG i))
    simpa using h
  have hu : CauchySeq u := Metric.cauchySeq_iff'.mpr (fun ε hε => by
    obtain ⟨N,hN⟩ := hC (ε^2/(4*Real.exp (1/2))) (by positivity)
    refine ⟨N,fun n hn => ?_⟩
    have h := hN n hn
    rw [Real.dist_eq,← sum_Ico_eq_sub _ hn] at h
    have h₀ : 0≤∑ i ∈ Ico N n,(c i:ℝ) := sum_nonneg fun i _ => NNReal.coe_nonneg _
    rw [abs_of_nonneg h₀] at h
    have h' := (lt_div_iff₀ (show 0<4*Real.exp (1/2) by positivity)).mp h
    refine (hdist hn).trans_lt ?_
    rw [← Real.sqrt_sq hε.le]
    exact Real.sqrt_lt_sqrt (by positivity) (by linarith))
  obtain ⟨g,hg⟩ := cauchySeq_tendsto_of_complete hu
  refine ⟨g, Lp.memLp g, ?_⟩
  have hlp : Tendsto (fun n => eLpNorm (S n - (g : Ω → ℝ)) 2 μ) atTop (𝓝 0) := by
    have hd : Tendsto (fun n => edist (u n) g) atTop (𝓝 0) := by
      simpa using hg.edist (tendsto_const_nhds : Tendsto (fun _ : ℕ => g) atTop (𝓝 g))
    exact hd.congr (fun n => by
      rw [Lp.edist_def]
      exact eLpNorm_congr_ae ((hS n).coeFn_toLp.sub (EventuallyEq.rfl : (g : Ω → ℝ) =ᵐ[μ] g)))
  exact tendstoInMeasure_of_tendsto_eLpNorm (by norm_num) (fun n => (hS n).aestronglyMeasurable)
    (Lp.aestronglyMeasurable g) hlp
end OrientedLines

namespace OrientedLines
open MeasureTheory Filter Set Finset
open scoped ENNReal Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
variable {K : Type*} [Fintype K]

theorem tendstoInMeasure_pi {K E : Type*} [Fintype K] [NormedAddCommGroup E]
    {f : ℕ → Ω → K → E} {g : Ω → K → E}
    (h : ∀ j, TendstoInMeasure μ (fun n ω => f n ω j) atTop (fun ω => g ω j)) :
    TendstoInMeasure μ f atTop g := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hh (j : K) := (tendstoInMeasure_iff_norm.mp (h j)) ε hε
  let S := fun n j => {ω : Ω | ε≤‖f n ω j-g ω j‖}
  have hsub (n : ℕ) : {ω : Ω | ε≤‖f n ω-g ω‖} ⊆ ⋃ j, S n j := by
    intro ω hω
    by_contra hn
    have hc (j : K) : ‖(f n ω-g ω) j‖<ε := by
      apply lt_of_not_ge
      intro hj
      exact hn (Set.mem_iUnion.mpr ⟨j,hj⟩)
    exact (not_lt_of_ge hω) ((pi_norm_lt_iff hε).mpr hc)
  have hb (n : ℕ) : μ {ω : Ω | ε≤‖f n ω-g ω‖} ≤ ∑ j, μ (S n j) := by
    refine (measure_mono (hsub n)).trans ?_
    simpa [tsum_fintype] using measure_iUnion_le (μ:=μ) (S n)
  have ht : Tendsto (fun n => ∑ j, μ (S n j)) atTop (𝓝 (∑ _j : K,(0:ℝ≥0∞))) :=
    tendsto_finsetSum _ (fun j _ => hh j)
  simp only [Finset.sum_const_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) hb

theorem tendstoInMeasure_prod {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    {f : ℕ → Ω → E} {g : Ω → E} {f' : ℕ → Ω → F} {g' : Ω → F}
    (h : TendstoInMeasure μ f atTop g) (h' : TendstoInMeasure μ f' atTop g') :
    TendstoInMeasure μ (fun n ω => (f n ω,f' n ω)) atTop (fun ω => (g ω,g' ω)) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hh := (tendstoInMeasure_iff_norm.mp h) ε hε
  have hh' := (tendstoInMeasure_iff_norm.mp h') ε hε
  have hbound (n : ℕ) :
      μ {ω : Ω | ε≤‖(f n ω,f' n ω)-(g ω,g' ω)‖}≤
        μ {ω : Ω | ε≤‖f n ω-g ω‖}+μ {ω : Ω | ε≤‖f' n ω-g' ω‖} := by
    refine (measure_mono (s:= {ω : Ω | ε≤‖(f n ω,f' n ω)-(g ω,g' ω)‖})
      (t:= {ω : Ω | ε≤‖f n ω-g ω‖} ∪ {ω : Ω | ε≤‖f' n ω-g' ω‖}) ?_).trans (measure_union_le _ _)
    intro ω hω
    simpa only [Set.mem_setOf_eq,Prod.sub_def,Prod.norm_def,le_max_iff,Set.mem_union] using hω
  have ht := hh.add hh'
  simp only [add_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => zero_le) hbound

theorem tendstoInMeasure_continuous_comp [IsFiniteMeasure μ]
    {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
    [MeasurableSpace E] [BorelSpace E] [MeasurableSpace F] [BorelSpace F]
    {f : ℕ → Ω → E} {g : Ω → E} (hf : ∀ n, AEStronglyMeasurable (f n) μ)
    (ht : TendstoInMeasure μ f atTop g) (φ : E → F) (hφ : Continuous φ) :
    TendstoInMeasure μ (fun n => φ ∘ f n) atTop (φ ∘ g) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun n => hφ.comp_aestronglyMeasurable (hf n))).mpr
  intro ns hns
  obtain ⟨ms,hms,hae⟩ := (ht.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms,hms,?_⟩
  filter_upwards [hae] with ω hω
  exact hφ.continuousAt.tendsto.comp hω
end OrientedLines

namespace OrientedLines
open MeasureTheory Filter Set
open scoped ENNReal NNReal Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {I : Type*}

theorem uniformIntegrable_one_of_eLpNorm_two_le (f : I → Ω → ℝ)
    (hf : ∀ n, AEStronglyMeasurable (f n) μ) (M : ℝ≥0)
    (hM : ∀ n, eLpNorm (f n) 2 μ≤M) : UniformIntegrable f 1 μ := by
  refine ⟨hf,?_,?_⟩
  · intro ε hε
    let δ := (ε/(M+1:ℝ))^2
    have hδ : 0<δ := by dsimp [δ]; positivity
    refine ⟨δ,hδ,fun n s hs hμs => ?_⟩
    rw [eLpNorm_indicator_eq_eLpNorm_restrict hs]
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ:=μ.restrict s) (p:=1) (q:=2)
      (by norm_num) ((hf n).mono_measure Measure.restrict_le_self)
    rw [Measure.restrict_apply MeasurableSet.univ,Set.univ_inter] at h
    refine h.trans ?_
    have h₁ := (eLpNorm_restrict_le (f n) 2 μ s).trans (hM n)
    have hh : (μ s)^(1/(1:ℝ)-1/(2:ℝ))≤(ENNReal.ofReal δ)^(1/(1:ℝ)-1/(2:ℝ)) :=
      ENNReal.rpow_le_rpow hμs (by norm_num)
    norm_num only [ENNReal.toReal_one,ENNReal.toReal_ofNat] at *
    refine (mul_le_mul' h₁ hh).trans ?_
    rw [ENNReal.ofReal_rpow_of_nonneg hδ.le (by norm_num : 0≤(1/2:ℝ)),
      ← ENNReal.ofReal_coe_nnreal,← ENNReal.ofReal_mul (NNReal.coe_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    rw [← Real.sqrt_eq_rpow,Real.sqrt_sq (by positivity : 0≤ε/(M+1:ℝ))]
    field_simp
    nlinarith
  · refine ⟨M*(μ Set.univ).toNNReal^((1:ℝ)/2),?_⟩
    intro n
    have h := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ:=μ) (p:=1) (q:=2) (by norm_num) (hf n)
    refine h.trans ?_
    rw [show (1:ℝ)/(1:ℝ≥0∞).toReal-1/(2:ℝ≥0∞).toReal=1/2 by norm_num]
    rw [ENNReal.coe_mul,ENNReal.coe_rpow_of_nonneg _ (by norm_num),ENNReal.coe_toNNReal (measure_ne_top _ _)]
    exact mul_le_mul' (hM n) le_rfl

theorem tendsto_integral_of_sq_moments (f : ℕ → Ω → ℝ) (g : Ω → ℝ)
    (hf : ∀ n, MemLp (f n) 2 μ) (M : ℝ) (hM : ∀ n, ∫ ω, (f n ω)^2 ∂μ≤M)
    (ht : TendstoInMeasure μ f atTop g) :
    Integrable g μ ∧ Tendsto (fun n => ∫ ω, f n ω ∂μ) atTop (𝓝 (∫ ω,g ω ∂μ)) := by
  have hM₀ : 0≤M := (integral_nonneg fun ω => sq_nonneg (f 0 ω)).trans (hM 0)
  have he (n : ℕ) : eLpNorm (f n) 2 μ ≤ ENNReal.ofReal (Real.sqrt M) := by
    rw [(hf n).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat,Real.norm_eq_abs,Real.rpow_two,sq_abs]
    rw [show (2:ℝ)⁻¹=1/2 by norm_num,← Real.sqrt_eq_rpow]
    exact ENNReal.ofReal_le_ofReal (Real.sqrt_le_sqrt (hM n))
  let N := Real.toNNReal (Real.sqrt M)
  have hUI := uniformIntegrable_one_of_eLpNorm_two_le f (fun n => (hf n).aestronglyMeasurable)
    N (fun n => by exact he n)
  have hg := hUI.integrable_of_tendstoInMeasure ht
  refine ⟨hg,?_⟩
  have hlp := tendsto_Lp_finite_of_tendstoInMeasure (p:=1) (by norm_num) (by norm_num)
    (fun n => (hf n).aestronglyMeasurable) (memLp_one_iff_integrable.mpr hg) hUI.unifIntegrable ht
  exact tendsto_integral_of_L1' g hg.aestronglyMeasurable
    (Eventually.of_forall (fun n => (hf n).integrable (by norm_num))) hlp
end OrientedLines


namespace OrientedLines
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

theorem summable_norm_sq_operator_of_bound
    {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]
    (L : ℕ → H →L[ℝ] H) (D : ℝ)
    (h : ∀ S : Finset ℕ, ∀ z : H, ∑ b∈S, ‖L b z‖^2≤D*‖z‖^2) :
    Summable (fun b => ‖L b‖^2) := by
  let v := Module.finBasis ℝ H
  obtain ⟨C,hC,hCn⟩ := v.exists_opNorm_le (F:=H)
  have hpt (b : ℕ) : ‖L b‖^2 ≤ C^2*(∑ i, ‖L b (v i)‖^2) := by
    have hh := hCn (u:=L b) (Real.sqrt_nonneg (∑ i, ‖L b (v i)‖^2)) (fun i => by
      have h' := Real.sqrt_le_sqrt (Finset.single_le_sum (f:=fun i => ‖L b (v i)‖^2)
        (fun _ _ => sq_nonneg _) (mem_univ i))
      simpa [Real.sqrt_sq (norm_nonneg _)] using h')
    calc
      _ ≤ (C*Real.sqrt (∑ i, ‖L b (v i)‖^2))^2 := pow_le_pow_left₀ (norm_nonneg _) hh 2
      _ = _ := by rw [mul_pow,Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)]
  apply summable_of_sum_le (c:=C^2*∑ i, D*‖v i‖^2) (fun _ => sq_nonneg _)
  intro S
  calc
    _ ≤ ∑ b∈S, C^2*(∑ i, ‖L b (v i)‖^2) := sum_le_sum fun b _ => hpt b
    _ = C^2*(∑ i, ∑ b∈S, ‖L b (v i)‖^2) := by rw [← mul_sum,Finset.sum_comm]
    _ ≤ _ := mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => h S (v i)) (sq_nonneg _)

theorem exists_tendstoInMeasure_vector_series
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (X : ℕ → Ω → ℝ) (hi : iIndepFun X μ)
    (hG : ∀ b, HasSubgaussianMGF (X b) 1 μ)
    (v : ℕ → E) (hv : Summable (fun b => ‖v b‖^2)) :
    ∃ g : Ω → E, AEStronglyMeasurable g μ ∧
      TendstoInMeasure μ (fun n ω => ∑ b∈range n, X b ω • v b) atTop g := by
  let basis := Module.finBasis ℝ E
  let φ := basis.equivFunL
  let a := fun j b => φ (v b) j
  have ha (j : Fin (Module.finrank ℝ E)) : Summable (fun b => (a j b)^2) := by
    refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) (fun b => ?_) (hv.mul_left (‖φ.toContinuousLinearMap‖^2))
    have h₁ : |a j b|≤‖φ.toContinuousLinearMap‖*‖v b‖ :=
      (norm_le_pi_norm (φ (v b)) j).trans (φ.toContinuousLinearMap.le_opNorm (v b))
    have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
    simpa only [sq_abs,mul_pow] using h₂
  have hscalar (j : Fin (Module.finrank ℝ E)) : ∃ g : Ω → ℝ, MemLp g 2 μ ∧
      TendstoInMeasure μ (fun n ω => ∑ b∈range n, a j b*X b ω) atTop g := by
    let c := fun b => (⟨(a j b)^2,sq_nonneg _⟩ : ℝ≥0)
    exact exists_tendstoInMeasure_subgaussian_series _ c
      (hi.comp (fun b x => a j b*x) (fun _ => measurable_const.mul measurable_id))
      (fun b => by
        have h := (hG b).const_mul (a j b)
        have he : (⟨(a j b)^2,sq_nonneg _⟩ : ℝ≥0)*1 = c b := mul_one _
        exact he ▸ h) (ha j)
  choose g hg hgt using hscalar
  let G := fun ω => φ.symm (fun j => g j ω)
  have hga : AEStronglyMeasurable (fun ω j => g j ω) μ := by
    exact (aemeasurable_pi_lambda _ (fun j => (hg j).aemeasurable)).aestronglyMeasurable
  have hga' : AEStronglyMeasurable G μ := φ.symm.continuous.comp_aestronglyMeasurable hga
  refine ⟨G,hga',?_⟩
  have hpi := tendstoInMeasure_pi (f:=fun n ω j => ∑ b∈range n, a j b*X b ω)
    (g:=fun ω j => g j ω) hgt
  have hf (n : ℕ) : AEStronglyMeasurable (fun ω j => ∑ b∈range n, a j b*X b ω) μ := by
    apply AEMeasurable.aestronglyMeasurable
    apply aemeasurable_pi_lambda
    intro j
    exact Finset.aemeasurable_fun_sum _ fun b _ => aemeasurable_const.mul (hG b).aemeasurable
  have ht := tendstoInMeasure_continuous_comp hf hpi φ.symm φ.symm.continuous
  have he (n : ℕ) (ω : Ω) : φ.symm (fun j => ∑ b∈range n, a j b*X b ω) =
      ∑ b∈range n, X b ω • v b := by
    apply φ.injective
    rw [φ.apply_symm_apply,map_sum]
    ext j
    simp only [map_smul,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,a,mul_comm]
  simpa only [Function.comp_def,he] using ht
end OrientedLines
