module

public import OrientedLines.Analysis.ResponseComparison

/-! # Countable quadratic responses: convergence, moments and conjugation -/

@[expose] public section

namespace OrientedLines.Analysis
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial ContinuousLinearMap
open scoped Topology ENNReal NNReal RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]

theorem tendsto_transformedMinimizer_of_energy (V : Submodule ℝ H) (x : H)
    (T : H →L[ℝ] H) (Tn : ℕ → H →L[ℝ] H) (ht : Tendsto Tn atTop (𝓝 T))
    (he : Tendsto (fun n => ‖transformedMinimizer V x (Tn n)‖^2) atTop
      (𝓝 (‖transformedMinimizer V x T‖^2))) :
    Tendsto (fun n => transformedMinimizer V x (Tn n)) atTop (𝓝 (transformedMinimizer V x T)) := by
  let Y := transformedMinimizer V x T
  let Yn := fun n => transformedMinimizer V x (Tn n)
  obtain ⟨v,hv⟩ := transformedMinimizer_mem_affine V x T
  let w := fun n => Tn n (x+v)
  have hw : Tendsto w atTop (𝓝 Y) := by
    rw [show Y=T (x+v) from hv]
    exact (ContinuousLinearMap.apply ℝ H (x+(v:H))).continuous.continuousAt.tendsto.comp ht
  have hd (n : ℕ) : ‖w n-Yn n‖^2=‖w n‖^2-‖Yn n‖^2 := by
    obtain ⟨vn,hvn⟩ := transformedMinimizer_mem_affine V x (Tn n)
    have hm : w n-Yn n∈transformedVariation V (Tn n) := by
      change Tn n (x+v)-transformedMinimizer V x (Tn n)∈_
      rw [hvn,← map_sub,show x+(v:H)-(x+vn)=v-vn by abel]
      exact ⟨v-vn,V.sub_mem v.property vn.property,rfl⟩
    have hh := transformedMinimizer_orthogonal V x (Tn n) ⟨w n-Yn n,hm⟩
    change ⟪Yn n,w n-Yn n⟫=0 at hh
    have heq : w n=Yn n+(w n-Yn n) := by abel
    conv_rhs => rw [heq,norm_add_sq_real,hh]
    ring
  have hD : Tendsto (fun n => ‖w n-Yn n‖^2) atTop (𝓝 0) := by
    simp_rw [hd]
    simpa [Y,Yn] using (hw.norm.pow 2).sub he
  have hn : Tendsto (fun n => ‖w n-Yn n‖) atTop (𝓝 0) := by
    have h := Real.continuous_sqrt.continuousAt.tendsto.comp hD
    simpa only [Function.comp_def,Real.sqrt_sq (norm_nonneg _),Real.sqrt_zero] using h
  have hz : Tendsto (fun n => w n-Yn n) atTop (𝓝 0) := tendsto_zero_iff_norm_tendsto_zero.mpr hn
  have h := hw.sub hz
  simpa [Yn,sub_sub_cancel] using h

theorem tendsto_minimizer_of_nilpotent_series (V : Submodule ℝ H) (x : H)
    (S : ℕ → H →L[ℝ] H) (Slim : H →L[ℝ] H)
    (hS : ∀ n m, S n*S m=0) (ht : Tendsto S atTop (𝓝 Slim)) :
    Tendsto (fun n => transformedMinimizer V x (1+S n)) atTop
      (𝓝 (transformedMinimizer V x (1+Slim))) :=
  tendsto_transformedMinimizer_of_energy V x _ _ (tendsto_const_nhds.add ht)
    (tendsto_energy_of_nilpotent_series V x S Slim hS ht)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {J : Type*} [Fintype J]

theorem tendstoInMeasure_minimizer_of_nilpotent_series
    (V : J → Submodule ℝ H) (x : J → H)
    (S : ℕ → Ω → J → H →L[ℝ] H) (Slim : Ω → J → H →L[ℝ] H)
    (hS : ∀ n m ω j,S n ω j*S m ω j=0)
    (hSt : TendstoInMeasure μ S atTop Slim)
    (hY : ∀ N j,AEStronglyMeasurable (fun ω => transformedMinimizer (V j) (x j) (1+S N ω j)) μ)
    (j : J) :
    TendstoInMeasure μ (fun N ω => transformedMinimizer (V j) (x j) (1+S N ω j)) atTop
      (fun ω => transformedMinimizer (V j) (x j) (1+Slim ω j)) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff (fun N => hY N j)).mpr
  intro ns hns
  obtain ⟨ms,hms,hae⟩ := (hSt.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms,hms,?_⟩
  filter_upwards [hae] with ω hω
  exact tendsto_minimizer_of_nilpotent_series (V j) (x j)
    (fun n => S (ns (ms n)) ω j) (Slim ω j) (fun n m => hS _ _ ω j)
    ((continuous_apply j).continuousAt.tendsto.comp hω)

theorem continuous_streamMinimizer {I : Type*} [Fintype I] [DecidableEq I]
    (V : Submodule ℝ H) (x : H) (L : I → H →L[ℝ] H) (hL : ∀ b c z,L b (L c z)=0) :
    Continuous (fun ξ : I → ℝ => transformedMinimizer V x (linearStreamTransform L ξ)) := by
  rw [continuous_iff_seqContinuous]
  intro ξn ξ hξ
  apply tendsto_transformedMinimizer_of_energy
  · exact (show Continuous (linearStreamTransform L) by
      unfold linearStreamTransform
      fun_prop).continuousAt.tendsto.comp hξ
  · exact (contDiff_streamEnergy V x L hL).continuous.continuousAt.tendsto.comp hξ


end OrientedLines.Analysis

namespace OrientedLines
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem integral_pow_le_of_tendstoInMeasure {f : ℕ → Ω → ℝ} {g : Ω → ℝ}
    (hf : ∀ N,AEStronglyMeasurable (f N) μ) (ht : TendstoInMeasure μ f atTop g)
    (k : ℕ) (Q M : ℝ)
    (hI : ∀ N,Integrable (fun ω => (f N ω)^(2*k)) μ)
    (hM : ∀ N,∫ ω,(f N ω)^(2*k) ∂μ≤M)
    (hQ : ∀ N,∫ ω,(f N ω)^k ∂μ≤Q) :
    Integrable (fun ω => (g ω)^k) μ ∧ (∫ ω,(g ω)^k ∂μ)≤Q := by
  have hp (N : ℕ) : MemLp (fun ω => (f N ω)^k) 2 μ :=
    by
    apply (memLp_two_iff_integrable_sq ((hf N).pow k)).mpr
    change Integrable (fun ω => ((f N ω)^k)^2) μ
    simpa only [← pow_mul,mul_comm k 2] using hI N
  have ht' := tendstoInMeasure_continuous_comp hf ht (fun t : ℝ => t^k) (by fun_prop)
  obtain ⟨hgi,hlim⟩ := tendsto_integral_of_sq_moments _ _ hp M
    (fun N => by simpa only [← pow_mul,mul_comm k 2] using hM N) ht'
  exact ⟨hgi,le_of_tendsto' hlim hQ⟩

end OrientedLines

namespace OrientedLines.Analysis
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial ContinuousLinearMap
open scoped Topology ENNReal NNReal RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
variable {K X : Type*} [Fintype K] [DecidableEq K]
variable [TopologicalSpace X] [SecondCountableTopology X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]
set_option maxHeartbeats 2000000

theorem abs_countable_streamEnergy_comparison_of_limits {n : ℕ} (hn : 1≤n)
    (ξ : X → ℝ) (hξ : Continuous ξ) (hb : ∀ x, |ξ x|≤1)
    (hmean : ∫ x, ξ x ∂μ=0) (hthird : ∫ x, ξ x^3 ∂μ=0)
    (V : Fin n → Submodule ℝ H) (x : Fin n → H)
    (L : Fin n → ℕ → H →L[ℝ] H) (hL : ∀ j b c z,L j b (L j c z)=0)
    (A : K → ℕ → ℝ) (p : MvPolynomial K ℝ) (m : ℕ) (hm : 1≤m)
    (hp : p.totalDegree≤m) (hcoeff : ∑ d∈p.support,|p.coeff d|≤1)
    {C D Q Q' η : ℝ} (hC : 0≤C) (hD : 0≤D) (hQ : 0≤Q) (hQ' : 0≤Q') (hη : 0≤η)
    (hbound : ∀ j b, ‖L j b‖≤C)
    (hsum : ∀ j (S : Finset ℕ) y, ∑ b∈S,(‖L j b y‖^2+‖ContinuousLinearMap.adjoint (L j b) y‖^2)≤D*‖y‖^2)
    (hcancel : ∀ j k,Tendsto (fun N => ∑ b∈range N,A k b • L j b) atTop (𝓝 0))
    (hmom : ∀ N j, ∫ e, (partialStreamEnergy (V j) (x j) (L j) ξ N e)^(2*n) ∂(Measure.infinitePi fun _ : ℕ => μ)≤Q)
    (hmom' : ∀ N j, ∫ e, (partialStreamEnergy (V j) (x j) (L j) ξ N e)^(4*n) ∂(Measure.infinitePi fun _ : ℕ => μ)≤Q')
    (hA : ∀ k b, |A k b|≤η) (hAs : ∀ k,Summable (fun b => (A k b)^2))
    (hA₂ : ∀ k, ∑' b,(A k b)^2≤1)
    (S : (ℕ → X) → Fin n → H →L[ℝ] H) (Z : (ℕ → X) → K → ℝ) (G : (ℕ → ℝ) → K → ℝ)
    (hSt : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => μ) (fun N e j => ∑ b∈range N,ξ (e b) • L j b) atTop S)
    (hZt : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => μ) (fun N e j => ∑ b∈range N,A j b*ξ (e b)) atTop Z)
    (hGt : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
      (fun N z j => ∑ b∈range N,(Real.sqrt (∫ x, ξ x^2 ∂μ)*A j b)*z b) atTop G) :
    let ν := Measure.infinitePi fun _ : ℕ => μ
    let ρ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
    let F := fun e => ∏ j, ‖transformedMinimizer (V j) (x j) (1+S e j)‖^2
    |(∫ e, F e*eval (Z e) p ∂ν)-(∫ e,F e ∂ν)*(∫ z,eval (G z) p ∂ρ)| ≤
        η*((2/3)*((m:ℝ)+3*m^2+3*m^3+m^4)*affineComparisonMoment m 1 m (streamProductMoment C D Q n)) := by
  obtain ⟨S', Z', G', hS',hZ',hG',_,_,_,hcomp⟩ :=
    exists_countable_streamEnergy_comparison μ hn ξ hξ hb hmean hthird V x L hL A p m hm hp hcoeff
      hC hD hQ hQ' hη hbound hsum hcancel hmom hmom' hA hAs hA₂
  have hs := tendstoInMeasure_ae_unique hSt hS'
  have hz := tendstoInMeasure_ae_unique hZt hZ'
  have hg := tendstoInMeasure_ae_unique hGt hG'
  have heF : (fun e => ∏ j, ‖transformedMinimizer (V j) (x j) (1+S e j)‖^2) =ᵐ[Measure.infinitePi fun _ : ℕ => μ]
      (fun e => ∏ j, ‖transformedMinimizer (V j) (x j) (1+S' e j)‖^2) := by
    filter_upwards [hs] with e he
    rw [he]
  have heFZ : (fun e => (∏ j, ‖transformedMinimizer (V j) (x j) (1+S e j)‖^2)*eval (Z e) p)
      =ᵐ[Measure.infinitePi fun _ : ℕ => μ]
      (fun e => (∏ j, ‖transformedMinimizer (V j) (x j) (1+S' e j)‖^2)*eval (Z' e) p) := by
    filter_upwards [hs,hz] with e he he'
    rw [he,he']
  have heG : (fun z => eval (G z) p) =ᵐ[Measure.infinitePi fun _ : ℕ => gaussianReal 0 1]
      (fun z => eval (G' z) p) := by
    filter_upwards [hg] with z he
    rw [he]
  dsimp only
  rw [integral_congr_ae heFZ,integral_congr_ae heF,integral_congr_ae heG]
  exact hcomp


theorem countable_minimizer_limit {n : ℕ}
    (ξ : X → ℝ) (hξ : Continuous ξ)
    (V : Fin n → Submodule ℝ H) (x : Fin n → H) (L : Fin n → ℕ → H →L[ℝ] H)
    (hL : ∀ j b c z,L j b (L j c z)=0)
    (S : (ℕ → X) → Fin n → H →L[ℝ] H)
    (hSt : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => μ)
      (fun N e j => ∑ b∈range N,ξ (e b) • L j b) atTop S) (j : Fin n) :
    let ν := Measure.infinitePi fun _ : ℕ => μ
    TendstoInMeasure ν
      (fun N e => transformedMinimizer (V j) (x j) (1+∑ b∈range N,ξ (e b) • L j b)) atTop
      (fun e => transformedMinimizer (V j) (x j) (1+S e j)) := by
  let ν := Measure.infinitePi fun _ : ℕ => μ
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  have hY (N : ℕ) (j : Fin n) :
      AEStronglyMeasurable (fun e : ℕ → X => transformedMinimizer (V j) (x j)
        (1+∑ b∈range N,ξ (e b) • L j b)) ν := by
    have h := (continuous_streamMinimizer (V j) (x j) (fun b : ↥(range N) => L j b)
      (fun b c => hL j b c)).measurable.comp
      (show Measurable (fun e : ℕ → X => fun b : ↥(range N) => ξ (e b)) from measurable_pi_lambda _ (fun b => hξ.measurable.comp (measurable_pi_apply (b:ℕ))))
    have he (e : ℕ → X) : linearStreamTransform (fun b : ↥(range N) => L j b) (fun b => ξ (e b))=
        1+∑ b∈range N,ξ (e b) • L j b := by
      rw [linearStreamTransform]
      congr 1
      exact Finset.sum_coe_sort (range N) (fun b : ℕ => ξ (e b) • L j b)
    simpa only [Function.comp_def,he] using h.aestronglyMeasurable
  exact tendstoInMeasure_minimizer_of_nilpotent_series V x _ S
    (fun N M e j => sum_stream_operators_mul_zero (L j) (hL j) (fun b => ξ (e b)) (fun b => ξ (e b)) N M)
    hSt hY j

theorem aestronglyMeasurable_countable_minimizer {n : ℕ}
    (ξ : X → ℝ) (hξ : Continuous ξ)
    (V : Fin n → Submodule ℝ H) (x : Fin n → H) (L : Fin n → ℕ → H →L[ℝ] H)
    (hL : ∀ j b c z,L j b (L j c z)=0)
    (S : (ℕ → X) → Fin n → H →L[ℝ] H)
    (hSt : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => μ)
      (fun N e j => ∑ b∈range N,ξ (e b) • L j b) atTop S) (j : Fin n) :
    AEStronglyMeasurable (fun e => transformedMinimizer (V j) (x j) (1+S e j)) (Measure.infinitePi fun _ : ℕ => μ) := by
  let : MeasurableSpace H := borel H
  let : BorelSpace H := ⟨rfl⟩
  apply (countable_minimizer_limit μ ξ hξ V x L hL S hSt j).aestronglyMeasurable
  intro N
  have h := (continuous_streamMinimizer (V j) (x j) (fun b : ↥(range N) => L j b)
    (fun b c => hL j b c)).measurable.comp
    (show Measurable (fun e : ℕ → X => fun b : ↥(range N) => ξ (e b)) from measurable_pi_lambda _ (fun b => hξ.measurable.comp (measurable_pi_apply (b:ℕ))))
  have he (e : ℕ → X) : linearStreamTransform (fun b : ↥(range N) => L j b) (fun b => ξ (e b))=
      1+∑ b∈range N,ξ (e b) • L j b := by
    rw [linearStreamTransform]
    congr 1
    exact Finset.sum_coe_sort (range N) (fun b : ℕ => ξ (e b) • L j b)
  simpa only [Function.comp_def,he] using h.aestronglyMeasurable

theorem countable_minimum_energy_moments {n : ℕ}
    (ξ : X → ℝ) (hξ : Continuous ξ)
    (V : Fin n → Submodule ℝ H) (x : Fin n → H) (L : Fin n → ℕ → H →L[ℝ] H)
    (hL : ∀ j b c z,L j b (L j c z)=0)
    (S : (ℕ → X) → Fin n → H →L[ℝ] H)
    (hSt : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => μ)
      (fun N e j => ∑ b∈range N,ξ (e b) • L j b) atTop S)
    (k : ℕ) (Q Q' : ℝ)
    (hmom : ∀ N j, ∫ e, (partialStreamEnergy (V j) (x j) (L j) ξ N e)^k ∂(Measure.infinitePi fun _ : ℕ => μ)≤Q)
    (hmom' : ∀ N j, ∫ e, (partialStreamEnergy (V j) (x j) (L j) ξ N e)^(2*k) ∂(Measure.infinitePi fun _ : ℕ => μ)≤Q')
    (j : Fin n) :
    let ν := Measure.infinitePi fun _ : ℕ => μ
    let E := fun e => ‖transformedMinimizer (V j) (x j) (1+S e j)‖^2
    Integrable (fun e => E e^k) ν ∧ (∫ e,E e^k ∂ν)≤Q := by
  let ν := Measure.infinitePi fun _ : ℕ => μ
  let F := fun N => partialStreamEnergy (V j) (x j) (L j) ξ N
  have hF (N : ℕ) : ∀ p : ℝ≥0∞,MemLp (F N) p ν :=
    memLp_partialStreamEnergy μ (V j) (x j) (L j) (hL j) ξ hξ N
  have hft : TendstoInMeasure ν F atTop (fun e => ‖transformedMinimizer (V j) (x j) (1+S e j)‖^2) := by
    apply (exists_seq_tendstoInMeasure_atTop_iff (fun N => (hF N 2).aestronglyMeasurable)).mpr
    intro ns hns
    obtain ⟨ms,hms,hae⟩ := (hSt.comp hns.tendsto_atTop).exists_seq_tendsto_ae
    refine ⟨ms,hms,?_⟩
    filter_upwards [hae] with e he
    simp only [F,partialStreamEnergy_eq]
    exact tendsto_energy_of_nilpotent_series (V j) (x j)
      (fun N => ∑ b∈range (ns (ms N)),ξ (e b) • L j b) (S e j)
      (fun N M => sum_stream_operators_mul_zero (L j) (hL j) _ _ _ _)
      ((continuous_apply j).continuousAt.tendsto.comp he)
  have hI (N : ℕ) : Integrable (fun e => (F N e)^(2*k)) ν := by
    have h := (hF N (↑(2*k):ℝ≥0∞)).integrable_norm_pow'
    have he (e : ℕ → X) : 0≤F N e := by simp only [F,partialStreamEnergy,streamEnergy]; positivity
    simpa only [Real.norm_eq_abs,abs_of_nonneg (he _)] using h
  exact integral_pow_le_of_tendstoInMeasure (fun N => (hF N 2).aestronglyMeasurable) hft k Q Q' hI
    (fun N => hmom' N j) (fun N => hmom N j)

end OrientedLines.Analysis

namespace OrientedLines
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology ENNReal NNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {K : Type*} [Fintype K]

theorem countable_coarse_abs_moment (X : ℕ → Ω → ℝ)
    (hi : iIndepFun X μ) (hG : ∀ b,HasSubgaussianMGF (X b) 1 μ)
    (A : K → ℕ → ℝ) (hA₂ : ∀ k N,∑ b∈range N,(A k b)^2≤1)
    (Z : Ω → K → ℝ)
    (hZ : TendstoInMeasure μ (fun N ω j => ∑ b∈range N,A j b*X b ω) atTop Z) (j : K) (k : ℕ) :
    Integrable (fun ω => |Z ω j|^k) μ ∧
      (∫ ω,|Z ω j|^k ∂μ)≤2*Real.exp (1/2)*(k.factorial:ℝ) := by
  let F := fun N ω => ∑ b∈range N,A j b*X b ω
  have hFm (N : ℕ) : AEStronglyMeasurable (fun ω i => ∑ b∈range N,A i b*X b ω) μ :=
    (aemeasurable_pi_lambda _ fun i => (hasSubgaussianMGF_weighted_partial X hi hG (A i) N).aemeasurable).aestronglyMeasurable
  have hFt := tendstoInMeasure_continuous_comp hFm hZ (fun z => |z j|) (by fun_prop)
  have hF (N : ℕ) := hasSubgaussianMGF_weighted_partial X hi hG (A j) N
  have hI (N : ℕ) : Integrable (fun ω => |F N ω|^(2*k)) μ :=
    integrable_pow_abs_of_mem_interior_integrableExpSet (by rw [(hF N).integrableExpSet_eq_univ]; simp) _
  exact integral_pow_le_of_tendstoInMeasure (fun N => by simpa only [Function.comp_def,Real.norm_eq_abs] using (hF N).integrable.aestronglyMeasurable.norm)
    hFt k _ _ hI (fun N => integral_weighted_partial_pow_le X hi hG (A j) N 1 (hA₂ j N) (2*k))
    (fun N => integral_weighted_partial_pow_le X hi hG (A j) N 1 (hA₂ j N) k)

end OrientedLines

namespace OrientedLines.Analysis
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial ContinuousLinearMap
open scoped Topology ENNReal NNReal RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
variable {K X : Type*} [Fintype K] [DecidableEq K]
variable [TopologicalSpace X] [SecondCountableTopology X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]
set_option maxHeartbeats 2000000

theorem conjugated_minimum_norm_sq_le (V : Submodule ℝ H) (x : H) (T U W : H →L[ℝ] H)
    (hWU : W*U=1) (hU : ‖U‖≤2) :
    ‖transformedMinimizer (V.map U.toLinearMap) (U x) (U*T*W)‖^2≤
      4*‖transformedMinimizer V x T‖^2 := by
  obtain ⟨v,hv⟩ := transformedMinimizer_mem_affine V x T
  let v' : V.map U.toLinearMap := ⟨U v,⟨v,v.property,rfl⟩⟩
  have h := transformedMinimizer_norm_le (V.map U.toLinearMap) (U x) (U*T*W) v'
  change _≤‖(U*T*W) (U x+U v)‖^2 at h
  rw [← map_add,conjugate_mul_apply U W T hWU,← hv] at h
  refine h.trans ((pow_le_pow_left₀ (norm_nonneg _) (U.le_opNorm _) 2).trans ?_)
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg U]) (sq_nonneg _)

theorem conjugated_countable_limit {n : ℕ} (ξ : X → ℝ)
    (L : Fin n → ℕ → H →L[ℝ] H) (U W : Fin n → H →L[ℝ] H)
    (S : (ℕ → X) → Fin n → H →L[ℝ] H)
    (hSt : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => μ)
      (fun N e j => ∑ b∈range N,ξ (e b) • L j b) atTop S)
    (hSm : ∀ N,AEStronglyMeasurable (fun e j => ∑ b∈range N,ξ (e b) • L j b)
      (Measure.infinitePi fun _ : ℕ => μ)) :
    TendstoInMeasure (Measure.infinitePi fun _ : ℕ => μ)
      (fun N e j => ∑ b∈range N,ξ (e b) • (U j*L j b*W j)) atTop
      (fun e j => U j*S e j*W j) := by
  let : MeasurableSpace (H →L[ℝ] H) := borel _
  let : BorelSpace (H →L[ℝ] H) := ⟨rfl⟩
  let φ := fun s : Fin n → H →L[ℝ] H => fun j => U j*s j*W j
  have hφ : Continuous φ := by
    apply continuous_pi
    intro j
    exact (continuous_const.mul (continuous_apply j)).mul continuous_const
  have ht := tendstoInMeasure_continuous_comp hSm hSt φ hφ
  have he (N : ℕ) (e : ℕ → X) : φ (fun j => ∑ b∈range N,ξ (e b) • L j b)=
      fun j => ∑ b∈range N,ξ (e b) • (U j*L j b*W j) := by
    funext j
    exact (conjugate_coeff_sum (range N) (L j) (U j) (W j) (fun b => ξ (e b))).symm
  have heAll : (fun N : ℕ => φ ∘ (fun e : ℕ → X => fun j => ∑ b∈range N,ξ (e b) • L j b)) =
      (fun N e j => ∑ b∈range N,ξ (e b) • (U j*L j b*W j)) :=
    funext fun N => funext fun e => he N e
  rw [heAll] at ht
  exact ht

theorem conjugated_countable_coefficients {n : ℕ}
    (L : Fin n → ℕ → H →L[ℝ] H) (hL : ∀ j b c z,L j b (L j c z)=0)
    (U W : Fin n → H →L[ℝ] H) (hWU : ∀ j,W j*U j=1)
    (hU : ∀ j,‖U j‖≤2) (hW : ∀ j,‖W j‖≤2)
    (A : K → ℕ → ℝ) {C D : ℝ} (hC : 0≤C) (hD : 0≤D)
    (hbound : ∀ j b,‖L j b‖≤C)
    (hsum : ∀ j (s : Finset ℕ) y,∑ b∈s,(‖L j b y‖^2+‖adjoint (L j b) y‖^2)≤D*‖y‖^2)
    (hcancel : ∀ j k,Tendsto (fun N => ∑ b∈range N,A k b • L j b) atTop (𝓝 0)) :
    let L' := fun j b => U j*L j b*W j
    (∀ j b c z,L' j b (L' j c z)=0) ∧
    (∀ j b,‖L' j b‖≤4*C) ∧
    (∀ j (s : Finset ℕ) y,∑ b∈s,(‖L' j b y‖^2+‖adjoint (L' j b) y‖^2)≤32*D*‖y‖^2) ∧
    (∀ j k,Tendsto (fun N => ∑ b∈range N,A k b • L' j b) atTop (𝓝 0)) := by
  dsimp only
  have hzero (j : Fin n) (b c : ℕ) : L j b*L j c=0 := by
    ext z; exact hL j b c z
  refine ⟨fun j b c z => congrArg (fun f : H →L[ℝ] H => f z)
    (conjugate_coeff_mul_zero (L j) (U j) (W j) (hWU j) (hzero j) b c),?_⟩
  refine ⟨?_,?_,?_⟩
  · intro j b
    calc
      _ ≤ ‖U j*L j b‖*‖W j‖ := norm_mul_le _ _
      _ ≤ (‖U j‖*‖L j b‖)*‖W j‖ := mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
      _ ≤ (2*C)*2 := mul_le_mul (mul_le_mul (hU j) (hbound j b) (norm_nonneg _) (by norm_num)) (hW j) (norm_nonneg _) (mul_nonneg (by norm_num) hC)
      _ = _ := by ring
  · intro j s y
    refine (sum_conjugate_coeff_sq_le s (L j) (U j) (W j) D hD (hsum j s) y).trans ?_
    have hu : ‖U j‖^2≤4 := by nlinarith [norm_nonneg (U j),hU j]
    have hw : ‖W j‖^2≤4 := by nlinarith [norm_nonneg (W j),hW j]
    calc
      _ ≤ 2*4*4*D*‖y‖^2 := by gcongr
      _ = _ := by ring
  · intro j k
    simp_rw [conjugate_coeff_sum]
    simpa only [mul_zero,zero_mul] using (tendsto_const_nhds.mul (hcancel j k)).mul
      (tendsto_const_nhds (x:=W j))

theorem conjugated_transform_limit_eq (S U W : H →L[ℝ] H) (hUW : U*W=1) :
    1+U*S*W=U*(1+S)*W := by rw [mul_add,add_mul,mul_one,hUW]

end OrientedLines.Analysis
