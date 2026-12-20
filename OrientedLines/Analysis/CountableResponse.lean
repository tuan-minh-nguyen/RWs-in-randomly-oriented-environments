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

namespace OrientedLines.Analysis
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial ContinuousLinearMap
open scoped Topology ENNReal NNReal RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
variable {K X : Type*} [Fintype K] [DecidableEq K]
variable [TopologicalSpace X] [SecondCountableTopology X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]
set_option maxHeartbeats 2000000
theorem abs_countable_conjugated_energy_comparison_of_limits {n : ℕ} (hn : 1≤n)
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
      (fun N z j => ∑ b∈range N,(Real.sqrt (∫ x, ξ x^2 ∂μ)*A j b)*z b) atTop G)
    (hSm : ∀ N, AEStronglyMeasurable (fun e j => ∑ b∈range N,ξ (e b) • L j b) (Measure.infinitePi fun _ : ℕ => μ))
    (U Uinv : Fin n → H →L[ℝ] H)
    (hUU : ∀ j,U j*Uinv j=1) (hIU : ∀ j,Uinv j*U j=1)
    (hUn : ∀ j,‖U j‖≤2) (hIn : ∀ j,‖Uinv j‖≤2) :
    let ν := Measure.infinitePi fun _ : ℕ => μ
    let ρ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
    let q := fun e => eval (Z e) p
    let g := ∫ z,eval (G z) p ∂ρ
    let J := (2/3)*((m:ℝ)+3*m^2+3*m^3+m^4)*affineComparisonMoment m 1 m
      (streamProductMoment (4*C) (32*D) (4^(2*n)*Q) n)
    let EU := fun j e => ‖transformedMinimizer ((V j).map (U j).toLinearMap) (U j (x j))
        (U j*(1+S e j)*Uinv j)‖^2
    (∀ j,AEStronglyMeasurable (EU j) ν) ∧
      |jointMomentDifference ν q g (fun e => ∏ j,EU j e)|≤η*J := by
  let ν := Measure.infinitePi fun _ : ℕ => μ
  dsimp only
  let LU := fun j b => U j*L j b*Uinv j
  let VU := fun j => (V j).map (U j).toLinearMap
  let xU := fun j => U j (x j)
  let SU := fun e j => U j*S e j*Uinv j
  have hSU := conjugated_countable_limit μ ξ L U Uinv S hSt hSm
  obtain ⟨hLU,hLUb,hLUs,hLUc⟩ := conjugated_countable_coefficients L hL U Uinv hIU hUn hIn A hC hD hbound hsum hcancel
  have hEU (N : ℕ) (j : Fin n) (e : ℕ → X) :
      partialStreamEnergy (VU j) (xU j) (LU j) ξ N e≤4*partialStreamEnergy (V j) (x j) (L j) ξ N e := by
    simp only [partialStreamEnergy_eq,LU,VU,xU]
    rw [conjugate_coeff_sum,conjugated_transform_limit_eq _ _ _ (hUU j)]
    exact conjugated_minimum_norm_sq_le (V j) (x j) _ _ _ (hIU j) (hUn j)
  have hMom (k : ℕ) (Qk : ℝ)
      (hqk : ∀ N j,∫ e,(partialStreamEnergy (V j) (x j) (L j) ξ N e)^k ∂ν≤Qk) (N : ℕ) (j : Fin n) :
      ∫ e,(partialStreamEnergy (VU j) (xU j) (LU j) ξ N e)^k ∂ν≤4^k*Qk := by
    let f := partialStreamEnergy (VU j) (xU j) (LU j) ξ N
    let h := partialStreamEnergy (V j) (x j) (L j) ξ N
    have hf (e : ℕ → X) : 0≤f e := by dsimp [f,partialStreamEnergy,streamEnergy]; positivity
    have hh (e : ℕ → X) : 0≤h e := by dsimp [h,partialStreamEnergy,streamEnergy]; positivity
    have hfI : Integrable (fun e => f e^k) ν := by
      have hmem := (memLp_partialStreamEnergy μ (VU j) (xU j) (LU j) (hLU j) ξ hξ N (↑k : ℝ≥0∞)).integrable_norm_pow'
      change Integrable (fun e => ‖f e‖^k) ν at hmem
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hf _)] using hmem
    have hhI : Integrable (fun e => h e^k) ν := by
      have hmem := (memLp_partialStreamEnergy μ (V j) (x j) (L j) (hL j) ξ hξ N (↑k : ℝ≥0∞)).integrable_norm_pow'
      change Integrable (fun e => ‖h e‖^k) ν at hmem
      simpa only [Real.norm_eq_abs,abs_of_nonneg (hh _)] using hmem
    calc
      _ ≤ ∫ e,4^k*h e^k ∂ν := integral_mono hfI (hhI.const_mul _) fun e => by
        rw [← mul_pow]
        exact pow_le_pow_left₀ (hf e) (hEU N j e) k
      _ = 4^k*(∫ e,h e^k ∂ν) := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (hqk N j) (by positivity)
  have hcm (j : Fin n) := (aestronglyMeasurable_countable_minimizer μ ξ hξ VU xU LU hLU SU hSU j).norm.pow 2
  have hchoice' := abs_countable_streamEnergy_comparison_of_limits μ hn ξ hξ hb hmean hthird VU xU LU hLU A p m hm hp hcoeff
    (show 0≤4*C by positivity) (show 0≤32*D by positivity) (show 0≤4^(2*n)*Q by positivity)
    (show 0≤4^(4*n)*Q' by positivity) hη hLUb hLUs hLUc
    (hMom (2*n) Q hmom) (hMom (4*n) Q' hmom') hA hAs hA₂ SU Z G hSU hZt hGt
  have he (e : ℕ → X) (j : Fin n) : 1+SU e j=U j*(1+S e j)*Uinv j :=
    conjugated_transform_limit_eq _ _ _ (hUU j)
  simp only [he,VU,xU] at hcm hchoice'
  exact ⟨hcm, hchoice'⟩
end OrientedLines.Analysis

namespace OrientedLines.Analysis
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial ContinuousLinearMap
open scoped Topology ENNReal NNReal RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
variable {K X : Type*} [Fintype K] [DecidableEq K]
variable [TopologicalSpace X] [SecondCountableTopology X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]
set_option maxHeartbeats 2000000
theorem abs_countable_quadratic_response_comparison_of_limits {n : ℕ} (hn : 1≤n)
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
      (fun N z j => ∑ b∈range N,(Real.sqrt (∫ x, ξ x^2 ∂μ)*A j b)*z b) atTop G)
    (B : Fin n → H →L[ℝ] H) (hB : ∀ j,‖B j‖≤1)
    (hsym : ∀ j x y,⟪B j x,y⟫=⟪x,B j y⟫)
    (t : ℝ) (ht : 0<t) (ht' : t≤1/4) :
    let ν := Measure.infinitePi fun _ : ℕ => μ
    let ρ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
    let Y := fun e j => transformedMinimizer (V j) (x j) (1+S e j)
    let F := fun e => ∏ j,⟪Y e j,B j (Y e j)⟫
    let M := (n+1:ℝ)^(2*n-1)*(1+n*Q)
    let W := (m+1:ℝ)^(2*m-1)*(1+m*(2*Real.exp (1/2)*((2*m:ℕ).factorial:ℝ)))
    let J := (2/3)*((m:ℝ)+3*m^2+3*m^3+m^4)*affineComparisonMoment m 1 m
      (streamProductMoment (4*C) (32*D) (4^(2*n)*Q) n)
    |jointMomentDifference ν (fun e => eval (Z e) p) (∫ z,eval (G z) p ∂ρ) F|≤
      2*t*n*2^n*(2*Real.sqrt M*Real.sqrt W)+2^n*(η*J)/t^n := by
  classical
  dsimp only
  let ν := Measure.infinitePi fun _ : ℕ => μ
  let ρ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
  let v := ∫ x,ξ x^2 ∂μ
  let Y := fun e j => transformedMinimizer (V j) (x j) (1+S e j)
  let E := fun j e => ‖Y e j‖^2
  let R := fun j e => ⟪Y e j,B j (Y e j)⟫
  let q := fun e => eval (Z e) p
  let g := ∫ z,eval (G z) p ∂ρ
  let J := (2/3)*((m:ℝ)+3*m^2+3*m^3+m^4)*affineComparisonMoment m 1 m
      (streamProductMoment (4*C) (32*D) (4^(2*n)*Q) n)
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  letI : MeasurableSpace (H →L[ℝ] H) := borel _
  letI : BorelSpace (H →L[ℝ] H) := ⟨rfl⟩
  have hv : 0≤v := integral_nonneg fun _ => sq_nonneg _
  have hv₁ : v≤1 := by
    refine le_trans (integral_mono ((hξ.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const 1) fun y => ?_) (by simp)
    nlinarith [sq_abs (ξ y),hb y,abs_nonneg (ξ y)]
  have hSm (N : ℕ) : AEStronglyMeasurable (fun e : ℕ → X => fun j => ∑ b∈range N,ξ (e b) • L j b) ν := by
    apply (aemeasurable_pi_lambda _ (fun j => ?_)).aestronglyMeasurable
    exact (Finset.aestronglyMeasurable_fun_sum _ (fun b _ =>
      (hξ.measurable.comp (measurable_pi_apply b)).aestronglyMeasurable.smul aestronglyMeasurable_const)).aemeasurable
  have hY (j : Fin n) : AEStronglyMeasurable (fun e => Y e j) ν :=
    aestronglyMeasurable_countable_minimizer μ ξ hξ V x L hL S hSt j
  have hE (j : Fin n) : AEStronglyMeasurable (E j) ν := (hY j).norm.pow 2
  have hR (j : Fin n) : AEStronglyMeasurable (R j) ν :=
    continuous_inner.comp_aestronglyMeasurable ((hY j).prodMk ((B j).continuous.comp_aestronglyMeasurable (hY j)))
  have hE₀ (j : Fin n) (e : ℕ → X) : 0≤E j e := sq_nonneg _
  have hRle (j : Fin n) (e : ℕ → X) : |R j e|≤E j e := by
    calc
      _ ≤ ‖Y e j‖*‖B j (Y e j)‖ := abs_real_inner_le_norm _ _
      _ ≤ ‖Y e j‖*(‖B j‖*‖Y e j‖) := mul_le_mul_of_nonneg_left ((B j).le_opNorm _) (norm_nonneg _)
      _ ≤ ‖Y e j‖*(1*‖Y e j‖) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hB j) (norm_nonneg _)) (norm_nonneg _)
      _ = _ := by dsimp [E]; ring
  have hEmom (j : Fin n) : Integrable (fun e => E j e^(2*n)) ν ∧ (∫ e,E j e^(2*n) ∂ν)≤Q :=
    countable_minimum_energy_moments μ ξ hξ V x L hL S hSt (2*n) Q Q' hmom
      (by simpa only [show 2*(2*n)=4*n by omega] using hmom') j
  let M := (n+1:ℝ)^(2*n-1)*(1+n*Q)
  let W := (m+1:ℝ)^(2*m-1)*(1+m*(2*Real.exp (1/2)*((2*m:ℕ).factorial:ℝ)))
  have hPm : AEStronglyMeasurable (fun e => ∏ j,E j e) ν :=
    Finset.aestronglyMeasurable_fun_prod _ fun j _ => hE j
  have hPmom := integral_sq_energy_product_le E hE hE₀ (by simpa using hn) Q
    (fun j => by simpa using (hEmom j).1) (fun j => by simpa using (hEmom j).2)
  simp only [Fintype.card_fin] at hPmom
  let Xf := fun b (e : ℕ → X) => ξ (e b)
  let Xg := fun b (z : ℕ → ℝ) => z b
  let Aγ := fun j b => Real.sqrt v*A j b
  have ha (j : K) (N : ℕ) : ∑ b∈range N,(A j b)^2≤1 :=
    ((hAs j).sum_le_tsum _ (fun _ _ => sq_nonneg _)).trans (hA₂ j)
  have hγa (j : K) (N : ℕ) : ∑ b∈range N,(Aγ j b)^2≤1 := by
    simp only [Aγ,mul_pow,Real.sq_sqrt hv,← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (ha j N) hv).trans (by simpa using hv₁)
  have hif : iIndepFun Xf ν := iIndepFun_infinitePi (X:=fun _ => ξ) fun _ => hξ.measurable
  have hig : iIndepFun Xg ρ := iIndepFun_infinitePi (X:=fun _ => id) fun _ => measurable_id
  have hGf (b : ℕ) : HasSubgaussianMGF (Xf b) 1 ν :=
    hasSubgaussianMGF_infinite_iid_coord μ ξ hξ.measurable
      (hasSubgaussianMGF_bounded_centered μ ξ hξ.measurable hb hmean) b
  have hGg (b : ℕ) : HasSubgaussianMGF (Xg b) 1 ρ :=
    hasSubgaussianMGF_infinite_iid_coord (gaussianReal 0 1) id measurable_id hasSubgaussianMGF_standard_gaussian b
  have hZm := hZt.aestronglyMeasurable (fun N =>
    (aemeasurable_pi_lambda _ fun j => (hasSubgaussianMGF_weighted_partial Xf hif hGf (A j) N).aemeasurable).aestronglyMeasurable)
  have hGm := hGt.aestronglyMeasurable (fun N =>
    (aemeasurable_pi_lambda _ fun j => (hasSubgaussianMGF_weighted_partial Xg hig hGg (Aγ j) N).aemeasurable).aestronglyMeasurable)
  have hqm := (MvPolynomial.continuous_eval p).comp_aestronglyMeasurable hZm
  have hgm := (MvPolynomial.continuous_eval p).comp_aestronglyMeasurable hGm
  have hZmoms (j : K) := countable_coarse_abs_moment Xf hif hGf A ha Z hZt j (2*m)
  have hGmoms (j : K) := countable_coarse_abs_moment Xg hig hGg Aγ hγa G hGt j (2*m)
  have hqmom := integral_sq_polynomial_le Z hZm p m hm hp hcoeff _ (by positivity)
    (fun j => (hZmoms j).1) (fun j => (hZmoms j).2)
  have hgmom := integral_sq_polynomial_le G hGm p m hm hp hcoeff _ (by positivity)
    (fun j => (hGmoms j).1) (fun j => (hGmoms j).2)
  have hPenv := integral_joint_response_envelope (fun e => ∏ j,E j e) q (fun z => eval (G z) p)
    hPm hqm hgm (fun e => prod_nonneg fun j _ => hE₀ j e) M W (by dsimp [M]; positivity)
    (by dsimp [W]; positivity) hPmom.1 hqmom.1 hgmom.1 hPmom.2 hqmom.2 hgmom.2
  let hConj := abs_countable_conjugated_energy_comparison_of_limits μ hn ξ hξ hb hmean hthird
    V x L hL A p m hm hp hcoeff hC hD hQ hQ' hη hbound hsum hcancel hmom hmom' hA hAs hA₂ S Z G hSt hZt hGt hSm
  have hTabs : |t|≤1/4 := by rwa [abs_of_pos ht]
  choose U Uinv hUU hIU hUn hIn hmetric using fun j =>
    exists_quadratic_response_conjugation (B j) (hB j) (hsym j) t hTabs
  let Et := fun j e => ‖transformedMinimizer ((V j).map (U j).toLinearMap) (U j (x j))
      (U j*(1+S e j)*Uinv j)‖^2
  have hPert (j : Fin n) (e : ℕ → X) :
      Et j e≤4*E j e ∧ |Et j e-E j e-t*R j e|≤2*t^2*E j e :=
    transformedMinimizer_conjugate_response (V j) (x j) (1+S e j) (B j) (U j) (Uinv j)
      (hB j) (hsym j) t hTabs (hUU j) (hIU j) (hUn j) (hmetric j)
  have hEtm := (hConj U Uinv hUU hIU hUn hIn).1
  have hchoice (s : Finset (Fin n)) : |jointMomentDifference ν q g (fun e => ∏ j, if j∈s then E j e else Et j e)|≤η*J := by
    let U' := fun j => if j∈s then 1 else U j
    let D' := fun j => if j∈s then 1 else Uinv j
    have hUD (j : Fin n) : U' j*D' j=1 := by by_cases h : j∈s <;> simp [U',D',h,hUU]
    have hDU (j : Fin n) : D' j*U' j=1 := by by_cases h : j∈s <;> simp [U',D',h,hIU]
    have hU' (j : Fin n) : ‖U' j‖≤2 := by
      by_cases h : j∈s
      · simp only [U',if_pos h]
        apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
        intro z
        change ‖z‖ ≤ 2*‖z‖
        linarith [norm_nonneg z]
      · simpa [U',h] using hUn j
    have hD' (j : Fin n) : ‖D' j‖≤2 := by
      by_cases h : j∈s
      · simp only [D',if_pos h]
        apply ContinuousLinearMap.opNorm_le_bound _ (by norm_num)
        intro z
        change ‖z‖ ≤ 2*‖z‖
        linarith [norm_nonneg z]
      · simpa [D',h] using hIn j
    have h := (hConj U' D' hUD hDU hU' hD').2
    have he (j : Fin n) (e : ℕ → X) :
        ‖transformedMinimizer ((V j).map (U' j).toLinearMap) (U' j (x j))
          (U' j*(1+S e j)*D' j)‖^2 = if j∈s then E j e else Et j e := by
      by_cases hj : j∈s
      · simp only [U',D',if_pos hj,one_mul,mul_one,E,Y]
        simp
        rw [show (1 : H →ₗ[ℝ] H)=LinearMap.id from rfl,Submodule.map_id]
      · simp [U',D',hj,Et]
    simpa only [he] using h
  have hJ : 0≤J := by
    have h := affineComparisonMoment_nonneg (M:=streamProductMoment (4*C) (32*D) (4^(2*n)*Q) n) (by positivity : 0≤(m:ℝ)) (by norm_num : (0:ℝ)≤1) m
    dsimp [J]; positivity
  have hres := abs_jointMomentDifference_response E Et R q g t (η*J) ht ht'
    (mul_nonneg hη hJ) hE₀ hRle (fun j e => (hPert j e).2) hE hEtm hR hqm
    (fun j e => ⟨sq_nonneg _,(hPert j e).1⟩) hPenv.1 hPenv.2.1 hchoice
  simp only [Fintype.card_fin] at hres
  have hcoef : 0≤2*t*(n:ℝ)*2^n := by positivity
  exact hres.trans (add_le_add (mul_le_mul_of_nonneg_left hPenv.2.2 hcoef) le_rfl)

end OrientedLines.Analysis

namespace OrientedLines.Analysis
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial ContinuousLinearMap
open scoped Topology ENNReal NNReal RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
variable {K X : Type*} [Fintype K] [DecidableEq K]
variable [TopologicalSpace X] [SecondCountableTopology X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]
set_option maxHeartbeats 2000000
theorem abs_countable_quadratic_response_rate_of_limits {n : ℕ} (hn : 1≤n)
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
      (fun N z j => ∑ b∈range N,(Real.sqrt (∫ x, ξ x^2 ∂μ)*A j b)*z b) atTop G)
    (B : Fin n → H →L[ℝ] H) (hB : ∀ j,‖B j‖≤1)
    (hsym : ∀ j x y,⟪B j x,y⟫=⟪x,B j y⟫)
    (R₀ A₀ : ℝ) (hR₀ : 1≤R₀) (hA₀ : 0≤A₀) (hηR : η≤A₀/R₀) :
    let ν := Measure.infinitePi fun _ : ℕ => μ
    let ρ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
    let Y := fun e j => transformedMinimizer (V j) (x j) (1+S e j)
    let F := fun e => ∏ j,⟪Y e j,B j (Y e j)⟫
    let M := (n+1:ℝ)^(2*n-1)*(1+n*Q)
    let W := (m+1:ℝ)^(2*m-1)*(1+m*(2*Real.exp (1/2)*((2*m:ℕ).factorial:ℝ)))
    let J := (2/3)*((m:ℝ)+3*m^2+3*m^3+m^4)*affineComparisonMoment m 1 m
      (streamProductMoment (4*C) (32*D) (4^(2*n)*Q) n)
    |jointMomentDifference ν (fun e => eval (Z e) p) (∫ z,eval (G z) p ∂ρ) F|≤
      (n*2^n*Real.sqrt M*Real.sqrt W+2^n*J*A₀*4^n)*R₀^(-(1:ℝ)/(n+1)) := by
  dsimp only
  let M := (n+1:ℝ)^(2*n-1)*(1+n*Q)
  let W := (m+1:ℝ)^(2*m-1)*(1+m*(2*Real.exp (1/2)*((2*m:ℕ).factorial:ℝ)))
  let J := (2/3)*((m:ℝ)+3*m^2+3*m^3+m^4)*affineComparisonMoment m 1 m
      (streamProductMoment (4*C) (32*D) (4^(2*n)*Q) n)
  have hJ : 0≤J := by
    have h := affineComparisonMoment_nonneg (M:=streamProductMoment (4*C) (32*D) (4^(2*n)*Q) n)
      (by positivity : 0≤(m:ℝ)) (by norm_num : (0:ℝ)≤1) m
    dsimp [J]; positivity
  let a := 2*(n:ℝ)*2^n*(2*Real.sqrt M*Real.sqrt W)
  let b := 2^n*J
  have hB₀ : 0≤b := by dsimp [b]; positivity
  have hA₁ : 0≤a := by dsimp [a]; positivity
  have h := response_rate_of_all_small_t n hR₀ hA₁ hB₀ hA₀
    (F:=jointMomentDifference (Measure.infinitePi fun _ : ℕ => μ) (fun e => eval (Z e) p)
      (∫ z,eval (G z) p ∂(Measure.infinitePi fun _ : ℕ => gaussianReal 0 1))
      (fun e => ∏ j,⟪transformedMinimizer (V j) (x j) (1+S e j),B j (transformedMinimizer (V j) (x j) (1+S e j))⟫))
    (fun t ht ht' => by
      refine (abs_countable_quadratic_response_comparison_of_limits μ hn ξ hξ hb hmean hthird V x L hL
        A p m hm hp hcoeff hC hD hQ hQ' hη hbound hsum hcancel hmom hmom' hA hAs hA₂ S Z G hSt hZt hGt B hB hsym t ht ht').trans ?_
      change 2*t*n*2^n*(2*Real.sqrt M*Real.sqrt W)+2^n*(η*J)/t^n≤a*t+b*(A₀/R₀)/t^n
      have he : 2*t*(n:ℝ)*2^n*(2*Real.sqrt M*Real.sqrt W)=a*t := by dsimp [a]; ring
      rw [he]
      apply add_le_add_right
      apply div_le_div_of_nonneg_right _ (pow_nonneg ht.le _)
      rw [show 2^n*(η*J)=b*η by dsimp [b]; ring]
      exact mul_le_mul_of_nonneg_left hηR hB₀)
  refine h.trans_eq ?_
  dsimp [a,b]
  ring

end OrientedLines.Analysis

namespace OrientedLines.Analysis
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial ContinuousLinearMap
open scoped Topology ENNReal NNReal RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
variable {K X : Type*} [Fintype K] [DecidableEq K]
variable [TopologicalSpace X] [SecondCountableTopology X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]
set_option maxHeartbeats 2000000
theorem transformedMinimizer_add (V : Submodule ℝ H) (x y : H) (T : H →L[ℝ] H) :
    transformedMinimizer V (x+y) T=transformedMinimizer V x T+transformedMinimizer V y T := by
  simp only [transformedMinimizer,map_add]
  abel

theorem transformedMinimizer_smul (V : Submodule ℝ H) (a : ℝ) (x : H) (T : H →L[ℝ] H) :
    transformedMinimizer V (a • x) T=a • transformedMinimizer V x T := by
  simp only [transformedMinimizer,map_smul,smul_sub]

theorem transformedMinimizer_sub (V : Submodule ℝ H) (x y : H) (T : H →L[ℝ] H) :
    transformedMinimizer V (x-y) T=transformedMinimizer V x T-transformedMinimizer V y T := by
  simp only [transformedMinimizer,map_sub]
  abel

theorem transformedMinimizer_polarisation (V : Submodule ℝ H) (x y : H) (T : H →L[ℝ] H) :
    ⟪transformedMinimizer V x T,transformedMinimizer V y T⟫ =
      ‖transformedMinimizer V ((1/2:ℝ) • (x+y)) T‖^2-
        ‖transformedMinimizer V ((1/2:ℝ) • (x-y)) T‖^2 := by
  rw [transformedMinimizer_smul,transformedMinimizer_smul,transformedMinimizer_add,transformedMinimizer_sub,
    norm_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2),mul_pow,mul_pow,
    norm_add_sq_real,norm_sub_sq_real]
  ring

theorem norm_half_add_sub_le_one (x y : H) (hx : ‖x‖≤1) (hy : ‖y‖≤1) :
    ‖(1/2:ℝ) • (x+y)‖≤1 ∧ ‖(1/2:ℝ) • (x-y)‖≤1 := by
  constructor
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    linarith [norm_add_le x y]
  · rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤1/2)]
    linarith [norm_sub_le x y]


theorem abs_countable_polarised_energy_comparison_of_limits {n : ℕ} (hn : 1≤n)
    (ξ : X → ℝ) (hξ : Continuous ξ) (hb : ∀ x, |ξ x|≤1)
    (hmean : ∫ x, ξ x ∂μ=0) (hthird : ∫ x, ξ x^3 ∂μ=0)
    (V : Fin n → Submodule ℝ H) (x y : Fin n → H)
    (L : Fin n → ℕ → H →L[ℝ] H) (hL : ∀ j b c z,L j b (L j c z)=0)
    (A : K → ℕ → ℝ) (p : MvPolynomial K ℝ) (m : ℕ) (hm : 1≤m)
    (hp : p.totalDegree≤m) (hcoeff : ∑ d∈p.support,|p.coeff d|≤1)
    {C D Q Q' η : ℝ} (hC : 0≤C) (hD : 0≤D) (hQ : 0≤Q) (hQ' : 0≤Q') (hη : 0≤η)
    (hbound : ∀ j b, ‖L j b‖≤C)
    (hsum : ∀ j (S : Finset ℕ) y, ∑ b∈S,(‖L j b y‖^2+‖ContinuousLinearMap.adjoint (L j b) y‖^2)≤D*‖y‖^2)
    (hcancel : ∀ j k,Tendsto (fun N => ∑ b∈range N,A k b • L j b) atTop (𝓝 0))
    (hmom : ∀ N j (b : Bool), ∫ e, (partialStreamEnergy (V j) ((1/2:ℝ) • (if b then x j+y j else x j-y j)) (L j) ξ N e)^(2*n) ∂(Measure.infinitePi fun _ : ℕ => μ)≤Q)
    (hmom' : ∀ N j (b : Bool), ∫ e, (partialStreamEnergy (V j) ((1/2:ℝ) • (if b then x j+y j else x j-y j)) (L j) ξ N e)^(4*n) ∂(Measure.infinitePi fun _ : ℕ => μ)≤Q')
    (hA : ∀ k b, |A k b|≤η) (hAs : ∀ k,Summable (fun b => (A k b)^2))
    (hA₂ : ∀ k, ∑' b,(A k b)^2≤1)
    (S : (ℕ → X) → Fin n → H →L[ℝ] H) (Z : (ℕ → X) → K → ℝ) (G : (ℕ → ℝ) → K → ℝ)
    (hSt : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => μ) (fun N e j => ∑ b∈range N,ξ (e b) • L j b) atTop S)
    (hZt : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => μ) (fun N e j => ∑ b∈range N,A j b*ξ (e b)) atTop Z)
    (hGt : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
      (fun N z j => ∑ b∈range N,(Real.sqrt (∫ x, ξ x^2 ∂μ)*A j b)*z b) atTop G)
    : let ν := Measure.infinitePi fun _ : ℕ => μ
      let ρ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
      let F := fun e => ∏ j,⟪transformedMinimizer (V j) (x j) (1+S e j),
          transformedMinimizer (V j) (y j) (1+S e j)⟫
      |jointMomentDifference ν (fun e => eval (Z e) p) (∫ z,eval (G z) p ∂ρ) F|≤
        2^n*(η*((2/3)*((m:ℝ)+3*m^2+3*m^3+m^4)*affineComparisonMoment m 1 m (streamProductMoment C D Q n))) := by
  classical
  dsimp only
  let ν := Measure.infinitePi fun _ : ℕ => μ
  let ρ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
  let E := fun j e => ‖transformedMinimizer (V j) ((1/2:ℝ) • (x j-y j)) (1+S e j)‖^2
  let Et := fun j e => ‖transformedMinimizer (V j) ((1/2:ℝ) • (x j+y j)) (1+S e j)‖^2
  let q := fun e => eval (Z e) p
  let g := ∫ z,eval (G z) p ∂ρ
  let J := (2/3)*((m:ℝ)+3*m^2+3*m^3+m^4)*affineComparisonMoment m 1 m (streamProductMoment C D Q n)
  have hJ : 0≤J := by
    have h := affineComparisonMoment_nonneg (M:=streamProductMoment C D Q n)
      (by positivity : 0≤(m:ℝ)) (by norm_num : (0:ℝ)≤1) m
    dsimp [J]; positivity
  let xc := fun (s : Finset (Fin n)) j => (1/2:ℝ) • (if j∈s then x j-y j else x j+y j)
  let F := fun (s : Finset (Fin n)) j e => ‖transformedMinimizer (V j) (xc s j) (1+S e j)‖^2
  have hxc (s : Finset (Fin n)) (N : ℕ) (j : Fin n) :
    (∫ e, (partialStreamEnergy (V j) (xc s j) (L j) ξ N e)^(2*n) ∂ν)≤Q := by
      by_cases hj : j∈s
      · simpa [xc,hj] using hmom N j false
      · simpa [xc,hj] using hmom N j true
  have hxc' (s : Finset (Fin n)) (N : ℕ) (j : Fin n) :
    (∫ e, (partialStreamEnergy (V j) (xc s j) (L j) ξ N e)^(4*n) ∂ν)≤Q' := by
      by_cases hj : j∈s
      · simpa [xc,hj] using hmom' N j false
      · simpa [xc,hj] using hmom' N j true
  have hsel (s : Finset (Fin n)) (j : Fin n) (e : ℕ → X) :
      F s j e = if j∈s then E j e else Et j e := by
    by_cases hj : j∈s <;> simp [F,xc,E,Et,hj]
  have hcomp (s : Finset (Fin n)) : |jointMomentDifference ν q g
      (fun e => ∏ j, if j∈s then E j e else Et j e)|≤η*J := by
    have h := abs_countable_streamEnergy_comparison_of_limits μ hn ξ hξ hb hmean hthird V (xc s) L hL
      A p m hm hp hcoeff hC hD hQ hQ' hη hbound hsum hcancel (hxc s) (hxc' s) hA hAs hA₂ S Z G hSt hZt hGt
    change |jointMomentDifference ν q g (fun e => ∏ j,F s j e)|≤η*J at h
    simpa only [hsel] using h
  letI : MeasurableSpace H := borel H
  letI : BorelSpace H := ⟨rfl⟩
  have hFm (s : Finset (Fin n)) (j : Fin n) : AEStronglyMeasurable (F s j) ν :=
    (aestronglyMeasurable_countable_minimizer μ ξ hξ V (xc s) L hL S hSt j).norm.pow 2
  have hFmom (s : Finset (Fin n)) (j : Fin n) :
      Integrable (fun e => F s j e^(2*n)) ν ∧ (∫ e,F s j e^(2*n) ∂ν)≤Q :=
    countable_minimum_energy_moments μ ξ hξ V (xc s) L hL S hSt (2*n) Q Q' (hxc s)
      (by simpa only [show 2*(2*n)=4*n by omega] using hxc' s) j
  have hPmom (s : Finset (Fin n)) : Integrable (fun e => (∏ j,F s j e)^2) ν := by
    exact (integral_sq_energy_product_le (F s) (hFm s) (fun j e => sq_nonneg _) (by simpa using hn) Q
      (fun j => by simpa using (hFmom s j).1) (fun j => by simpa using (hFmom s j).2)).1
  have hP (s : Finset (Fin n)) : MemLp (fun e => ∏ j,if j∈s then E j e else Et j e) 2 ν := by
    simp_rw [← hsel]
    exact (memLp_two_iff_integrable_sq (Finset.aestronglyMeasurable_fun_prod _ fun j _ => hFm s j)).mpr (hPmom s)
  let Xf := fun b (e : ℕ → X) => ξ (e b)
  have ha (j : K) (N : ℕ) : ∑ b∈range N,(A j b)^2≤1 :=
    ((hAs j).sum_le_tsum _ (fun _ _ => sq_nonneg _)).trans (hA₂ j)
  have hif : iIndepFun Xf ν := iIndepFun_infinitePi (X:=fun _ => ξ) fun _ => hξ.measurable
  have hGf (b : ℕ) : HasSubgaussianMGF (Xf b) 1 ν :=
    hasSubgaussianMGF_infinite_iid_coord μ ξ hξ.measurable
      (hasSubgaussianMGF_bounded_centered μ ξ hξ.measurable hb hmean) b
  have hZm := hZt.aestronglyMeasurable (fun N =>
    (aemeasurable_pi_lambda _ fun j => (hasSubgaussianMGF_weighted_partial Xf hif hGf (A j) N).aemeasurable).aestronglyMeasurable)
  have hqm := (MvPolynomial.continuous_eval p).comp_aestronglyMeasurable hZm
  have hZmoms (j : K) := countable_coarse_abs_moment Xf hif hGf A ha Z hZt j (2*m)
  have hqmom := integral_sq_polynomial_le Z hZm p m hm hp hcoeff _ (by positivity)
    (fun j => (hZmoms j).1) (fun j => (hZmoms j).2)
  have hq : MemLp q 2 ν := (memLp_two_iff_integrable_sq hqm).mpr hqmom.1
  let : ENNReal.HolderTriple 2 2 1 := ⟨by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have h := abs_jointMomentDifference_finite_difference E Et q g 1 (η*J) (by norm_num)
    (mul_nonneg hη hJ) (fun s => (hP s).integrable (by norm_num))
    (fun s => (hP s).integrable_mul hq) hcomp
  simp only [one_pow,div_one,Fintype.card_fin] at h
  simp_rw [transformedMinimizer_polarisation]
  exact h
end OrientedLines.Analysis

namespace OrientedLines.Analysis
open MeasureTheory ProbabilityTheory Filter Finset ContinuousLinearMap
open scoped Topology ENNReal NNReal RealInnerProductSpace
variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]

/-- The covariance with a coarse linear form equals the corresponding
linear functional of the deterministic coefficient-weighted operator sum. -/
theorem integral_coarse_operator_covariance
    (X : ℕ → Ω → ℝ) (hi : iIndepFun X μ) (hG : ∀ b,HasSubgaussianMGF (X b) 1 μ)
    (hm : ∀ b,∫ ω,X b ω ∂μ=0) (v : ℝ) (hv : ∀ b,∫ ω,X b ω^2 ∂μ=v)
    (L : ℕ → H →L[ℝ] H) (hL : Summable (fun b => ‖L b‖^2))
    (a : ℕ → ℝ) (ha : Summable (fun b => (a b)^2))
    (S : Ω → H →L[ℝ] H) (Z : Ω → ℝ)
    (hS : let : MeasurableSpace (H →L[ℝ] H) := borel _
      TendstoInMeasure μ (fun N ω => ∑ b∈range N,X b ω • L b) atTop S)
    (hZ : TendstoInMeasure μ (fun N ω => ∑ b∈range N,a b*X b ω) atTop Z)
    (φ : (H →L[ℝ] H) →L[ℝ] ℝ)
    (T : H →L[ℝ] H) (hT : Tendsto (fun N => ∑ b∈range N,a b • L b) atTop (𝓝 T)) :
    Integrable (fun ω => Z ω*φ (S ω)) μ ∧
      (∫ ω,Z ω*φ (S ω) ∂μ)=v*φ T := by
  let : MeasurableSpace (H →L[ℝ] H) := borel _
  let : BorelSpace (H →L[ℝ] H) := ⟨rfl⟩
  let c := fun b => φ (L b)
  have hc : Summable (fun b => (c b)^2) := by
    apply Summable.of_nonneg_of_le (fun _ => sq_nonneg _) _ (hL.mul_left (‖φ‖^2))
    intro b
    have h := pow_le_pow_left₀ (norm_nonneg (φ (L b))) (φ.le_opNorm (L b)) 2
    simpa only [Real.norm_eq_abs,sq_abs,mul_pow] using h
  have hSm (N : ℕ) : AEStronglyMeasurable (fun ω => ∑ b∈range N,X b ω • L b) μ :=
    Finset.aestronglyMeasurable_fun_sum _ (fun b _ => (hG b).aestronglyMeasurable.smul aestronglyMeasurable_const)
  have hSt := tendstoInMeasure_continuous_comp hSm hS φ φ.continuous
  have he (N : ℕ) : φ ∘ (fun ω => ∑ b∈range N,X b ω • L b) =
      fun ω => ∑ b∈range N,c b*X b ω := by
    funext ω
    simp only [Function.comp_apply,map_sum,map_smul,smul_eq_mul,c,mul_comm]
  simp_rw [he] at hSt
  have h := integral_weighted_limit_mul X hi hG hm v hv a c ha hc Z (φ ∘ S) hZ hSt
  have ht := φ.continuous.continuousAt.tendsto.comp hT
  change Tendsto (fun N => φ (∑ b∈range N,a b • L b)) atTop (𝓝 (φ T)) at ht
  simp only [map_sum,map_smul,smul_eq_mul] at ht
  have heq : (∑' b,a b*c b)=φ T := tendsto_nhds_unique (summable_mul_of_sq ha hc).hasSum.tendsto_sum_nat ht
  exact ⟨h.1,h.2.trans (congrArg (fun t => v*t) heq)⟩

theorem tendsto_weighted_operator_sum_zero_iff_covariance_zero
    (X : ℕ → Ω → ℝ) (hi : iIndepFun X μ) (hG : ∀ b,HasSubgaussianMGF (X b) 1 μ)
    (hm : ∀ b,∫ ω,X b ω ∂μ=0) (v : ℝ) (hv : ∀ b,∫ ω,X b ω^2 ∂μ=v) (hv₀ : 0<v)
    (L : ℕ → H →L[ℝ] H) {D : ℝ} (hD : 0≤D)
    (hL : ∀ (s : Finset ℕ) z,∑ b∈s,‖L b z‖^2≤D*‖z‖^2)
    (a : ℕ → ℝ) (ha : Summable (fun b => (a b)^2))
    (S : Ω → H →L[ℝ] H) (Z : Ω → ℝ)
    (hS : let : MeasurableSpace (H →L[ℝ] H) := borel _
      TendstoInMeasure μ (fun N ω => ∑ b∈range N,X b ω • L b) atTop S)
    (hZ : TendstoInMeasure μ (fun N ω => ∑ b∈range N,a b*X b ω) atTop Z) :
    Tendsto (fun N => ∑ b∈range N,a b • L b) atTop (𝓝 0) ↔
      ∀ z w : H, ∫ ω,Z ω*⟪S ω z,w⟫ ∂μ=0 := by
  have hLs := summable_norm_sq_operator_of_bound L D hL
  obtain ⟨T,hT⟩ := exists_tendsto_weighted_operator_sum L a D hD ha hL
  let φ := fun z w : H => (innerSL ℝ w).comp (ContinuousLinearMap.apply ℝ H z)
  have hφ (z w : H) (U : H →L[ℝ] H) : φ z w U=⟪U z,w⟫ := by
    change ⟪w,U z⟫=⟪U z,w⟫
    exact real_inner_comm _ _
  have hcov (z w : H) : (∫ ω,Z ω*⟪S ω z,w⟫ ∂μ)=v*⟪T z,w⟫ := by
    have h := (integral_coarse_operator_covariance X hi hG hm v hv L hLs a ha S Z hS hZ (φ z w) T hT).2
    simpa only [hφ] using h
  constructor
  · intro h z w
    have he := tendsto_nhds_unique hT h
    simp [hcov,he]
  · intro h
    have hzero : T=0 := by
      ext z
      have he : v*⟪T z,T z⟫=0 := (hcov z (T z)).symm.trans (h z (T z))
      have hz : ⟪T z,T z⟫=0 := (mul_eq_zero.mp he).resolve_left hv₀.ne'
      exact inner_self_eq_zero.mp hz
    simpa only [hzero] using hT
end OrientedLines.Analysis

namespace OrientedLines.Analysis
open MeasureTheory ProbabilityTheory Filter Finset ContinuousLinearMap
open scoped Topology ENNReal NNReal RealInnerProductSpace
variable {Ω H : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
variable {I : Type*} [Fintype I]

theorem continuousLinearMap_eq_zero_of_basis_inner (e : Module.Basis I ℝ H)
    (T : H →L[ℝ] H) (h : ∀ i j,⟪T (e i),e j⟫=0) : T=0 := by
  have hz (i : I) : T (e i)=0 := by
    have he : ⟪T (e i),T (e i)⟫=0 := by
      calc
        _ = ⟪T (e i),∑ j,(e.repr (T (e i))) j • e j⟫ := congrArg (fun w : H => ⟪T (e i),w⟫) (e.sum_repr _).symm
        _ = 0 := by rw [inner_sum]; simp [inner_smul_right,h]
    exact inner_self_eq_zero.mp he
  ext z
  rw [← e.sum_repr z,map_sum]
  simp [map_smul,hz]

theorem tendsto_weighted_operator_sum_zero_of_basis_covariance
    (X : ℕ → Ω → ℝ) (hi : iIndepFun X μ) (hG : ∀ b,HasSubgaussianMGF (X b) 1 μ)
    (hm : ∀ b,∫ ω,X b ω ∂μ=0) (v : ℝ) (hv : ∀ b,∫ ω,X b ω^2 ∂μ=v) (hv₀ : 0<v)
    (L : ℕ → H →L[ℝ] H) {D : ℝ} (hD : 0≤D)
    (hL : ∀ (s : Finset ℕ) z,∑ b∈s,‖L b z‖^2≤D*‖z‖^2)
    (a : ℕ → ℝ) (ha : Summable (fun b => (a b)^2))
    (S : Ω → H →L[ℝ] H) (Z : Ω → ℝ)
    (hS : let : MeasurableSpace (H →L[ℝ] H) := borel _
      TendstoInMeasure μ (fun N ω => ∑ b∈range N,X b ω • L b) atTop S)
    (hZ : TendstoInMeasure μ (fun N ω => ∑ b∈range N,a b*X b ω) atTop Z)
    (e : Module.Basis I ℝ H) (hcov : ∀ i j,∫ ω,Z ω*⟪S ω (e i),e j⟫ ∂μ=0) :
    Tendsto (fun N => ∑ b∈range N,a b • L b) atTop (𝓝 0) := by
  have hLs := summable_norm_sq_operator_of_bound L D hL
  obtain ⟨T,hT⟩ := exists_tendsto_weighted_operator_sum L a D hD ha hL
  let φ := fun i j : I => (innerSL ℝ (e j)).comp (ContinuousLinearMap.apply ℝ H (e i))
  have hφ (i j : I) (U : H →L[ℝ] H) : φ i j U=⟪U (e i),e j⟫ := by
    change ⟪e j,U (e i)⟫=⟪U (e i),e j⟫
    exact real_inner_comm _ _
  have ht : T=0 := continuousLinearMap_eq_zero_of_basis_inner e T fun i j => by
    have h := (integral_coarse_operator_covariance X hi hG hm v hv L hLs a ha S Z hS hZ (φ i j) T hT).2
    simp only [hφ,hcov] at h
    exact (mul_eq_zero.mp h.symm).resolve_left hv₀.ne'
  simpa only [ht] using hT
end OrientedLines.Analysis

namespace OrientedLines.Analysis
open MeasureTheory
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- Symmetry in law of the bounded environment variable forces its two
odd moments used by the replacement estimate to vanish. -/
theorem odd_moments_zero_of_symmetric_law (ξ : X → ℝ) (hξ : Measurable ξ)
    (hsym : Measure.map ξ μ=Measure.map (fun x => -ξ x) μ) :
    (∫ x,ξ x ∂μ)=0 ∧ (∫ x,ξ x^3 ∂μ)=0 := by
  have h₁ : (∫ x,ξ x ∂μ)=(∫ x,-ξ x ∂μ) := by
    calc
      _ = ∫ y : ℝ,y ∂(Measure.map ξ μ) := (integral_map hξ.aemeasurable measurable_id.aestronglyMeasurable).symm
      _ = ∫ y : ℝ,y ∂(Measure.map (fun x => -ξ x) μ) := by rw [hsym]
      _ = _ := integral_map hξ.neg.aemeasurable measurable_id.aestronglyMeasurable
  have h₃ : (∫ x,ξ x^3 ∂μ)=(∫ x,(-ξ x)^3 ∂μ) := by
    calc
      _ = ∫ y : ℝ,y^3 ∂(Measure.map ξ μ) := (integral_map hξ.aemeasurable (measurable_id.pow_const 3).aestronglyMeasurable).symm
      _ = ∫ y : ℝ,y^3 ∂(Measure.map (fun x => -ξ x) μ) := by rw [hsym]
      _ = _ := integral_map hξ.neg.aemeasurable (measurable_id.pow_const 3).aestronglyMeasurable
  rw [integral_neg] at h₁
  have he (x : X) : (-ξ x)^3=-(ξ x^3) := by ring
  simp_rw [he] at h₃
  rw [integral_neg] at h₃
  constructor <;> linarith
end OrientedLines.Analysis
