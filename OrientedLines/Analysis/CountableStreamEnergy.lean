module

public import OrientedLines.Analysis.CountableSeries
public import OrientedLines.Analysis.BoundedStreamEnergy
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.MeasureTheory.Function.L2Space

/-! # Countable stream energy approximation -/

@[expose] public section

namespace OrientedLines
open MeasureTheory ProbabilityTheory Filter Finset Set MvPolynomial
open scoped Topology ENNReal NNReal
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

theorem integral_infinitePi_restrict {I : Finset ℕ} (f : (I → X) → ℝ)
    (hf : AEStronglyMeasurable f (Measure.pi fun _ : I => ν)) :
    ∫ e : ℕ → X, f (I.restrict e) ∂(Measure.infinitePi fun _ : ℕ => ν) =
      ∫ e, f e ∂(Measure.pi fun _ : I => ν) := by
  have h := Measure.infinitePi_map_restrict (μ:=fun _ : ℕ => ν) (I:=I)
  have hf' : AEStronglyMeasurable f ((Measure.infinitePi fun _ : ℕ => ν).map I.restrict) := h.symm ▸ hf
  rw [← integral_map (Finset.measurable_restrict I).aemeasurable hf',h]

theorem memLp_infinitePi_restrict {I : Finset ℕ} (f : (I → X) → ℝ) {p : ℝ≥0∞}
    (hf : MemLp f p (Measure.pi fun _ : I => ν)) :
    MemLp (fun e : ℕ → X => f (I.restrict e)) p (Measure.infinitePi fun _ : ℕ => ν) := by
  have h := Measure.infinitePi_map_restrict (μ:=fun _ : ℕ => ν) (I:=I)
  have hf' : MemLp f p ((Measure.infinitePi fun _ : ℕ => ν).map I.restrict) := h.symm ▸ hf
  exact (memLp_map_measure_iff hf'.aestronglyMeasurable (Finset.measurable_restrict I).aemeasurable).mp hf'
end OrientedLines

namespace OrientedLines.Analysis
open Filter ContinuousLinearMap
open scoped Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]

theorem tendsto_energy_of_nilpotent_series (V : Submodule ℝ H) (x : H)
    (S : ℕ → H →L[ℝ] H) (Slimit : H →L[ℝ] H)
    (hS : ∀ n m, S n*S m=0) (ht : Tendsto S atTop (𝓝 Slimit)) :
    Tendsto (fun n => ‖transformedMinimizer V x (1+S n)‖^2) atTop
      (𝓝 (‖transformedMinimizer V x (1+Slimit)‖^2)) := by
  have h₁ (n : ℕ) : S n*Slimit=0 := by
    apply tendsto_nhds_unique ((tendsto_const_nhds (x:=S n)).mul ht)
    simpa only [hS] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:H →L[ℝ] H)) atTop (𝓝 0))
  have h₂ (n : ℕ) : Slimit*S n=0 := by
    apply tendsto_nhds_unique (ht.mul (tendsto_const_nhds (x:=S n)))
    simpa only [hS] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:H →L[ℝ] H)) atTop (𝓝 0))
  have h₃ : Slimit*Slimit=0 := by
    apply tendsto_nhds_unique (ht.mul ht)
    simpa only [hS] using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0:H →L[ℝ] H)) atTop (𝓝 0))
  let R := fun n => S n-Slimit
  have hR (n : ℕ) : R n*R n=0 := by dsimp [R]; simp [sub_mul,mul_sub,hS,h₁,h₂,h₃]
  have hT (n : ℕ) : 1+S n=(1+Slimit)+R n*(1+Slimit) := by
    dsimp [R]
    simp only [sub_mul,mul_add,mul_one,h₁,h₃,sub_zero,add_zero]
    abel
  apply tendsto_transformedMinimizer_energy V x (1+Slimit) (fun n => 1+S n) R
  · intro n z
    rw [hT n]
    rfl
  · intro n z
    change (R n*R n) z=0
    rw [hR]
    rfl
  · simpa [R] using ht.sub (tendsto_const_nhds (x:=Slimit))
end OrientedLines.Analysis

namespace OrientedLines
open MeasureTheory Finset MvPolynomial
open scoped ENNReal
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
variable {I K : Type*} [Fintype I] [Fintype K] [DecidableEq K]

theorem integral_one_add_sum_pow_le
    (f : I → Ω → ℝ) (hf : ∀ j, AEStronglyMeasurable (f j) μ)
    (h₀ : ∀ j ω, 0≤f j ω) (k : ℕ) (hk : 1≤k)
    (Q : ℝ) (hI : ∀ j, Integrable (fun ω => f j ω^k) μ)
    (hQ : ∀ j, ∫ ω,f j ω^k ∂μ≤Q) :
    Integrable (fun ω => (1+∑ j,f j ω)^k) μ ∧
      ∫ ω,(1+∑ j,f j ω)^k ∂μ≤(Fintype.card I+1:ℝ)^(k-1)*(1+(Fintype.card I:ℝ)*Q) := by
  let M := (Fintype.card I+1:ℝ)^(k-1)
  let g := fun ω => M*(1+∑ j,f j ω^k)
  have hg : Integrable g μ := ((integrable_const 1).add (integrable_finsetSum _ fun j _ => hI j)).const_mul M
  have hM : 0≤M := by dsimp [M]; positivity
  have hpt (ω : Ω) : (1+∑ j,f j ω)^k≤g ω := by
    simpa only [one_pow] using add_sum_pow_le hk 1 (fun j => f j ω) (by norm_num) (fun j => h₀ j ω)
  have hgn (ω : Ω) : 0≤(1+∑ j,f j ω)^k := pow_nonneg (add_nonneg (by norm_num) (sum_nonneg fun j _ => h₀ j ω)) _
  have hfi : Integrable (fun ω => (1+∑ j,f j ω)^k) μ := by
    apply hg.mono' (((aestronglyMeasurable_const.add (Finset.aestronglyMeasurable_fun_sum _ fun j _ => hf j)).pow k)) 
    filter_upwards [] with ω
    change |(1+∑ j,f j ω)^k|≤g ω
    rw [abs_of_nonneg (hgn ω)]
    exact hpt ω
  refine ⟨hfi,(integral_mono hfi hg hpt).trans ?_⟩
  change (∫ ω, M*(1+∑ j,f j ω^k) ∂μ)≤_
  rw [integral_const_mul,integral_add (integrable_const _) (integrable_finsetSum _ fun j _ => hI j),
    integral_finsetSum _ (fun j _ => hI j)]
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul]
  apply mul_le_mul_of_nonneg_left _ hM
  apply add_le_add_right
  simpa [sum_const,nsmul_eq_mul] using (sum_le_sum (s:=(univ:Finset I)) fun j _ => hQ j)

theorem memLp_energy_product_poly_two
    (E : I → Ω → ℝ) (Z : Ω → K → ℝ) (p : MvPolynomial K ℝ) (m : ℕ) (hm : 1≤m)
    (hp : p.totalDegree≤m) (hc : ∑ d∈p.support,|p.coeff d|≤1)
    (hE : ∀ j, AEStronglyMeasurable (E j) μ) (hE₀ : ∀ j ω, 0≤E j ω)
    (hZ : AEStronglyMeasurable Z μ) (hI : 1≤Fintype.card I)
    (Q R : ℝ)
    (hEI : ∀ j, Integrable (fun ω => E j ω^(4*Fintype.card I)) μ)
    (hEQ : ∀ j, ∫ ω,E j ω^(4*Fintype.card I) ∂μ≤Q)
    (hZI : ∀ j, Integrable (fun ω => |Z ω j|^(4*m)) μ)
    (hZR : ∀ j, ∫ ω,|Z ω j|^(4*m) ∂μ≤R) :
    let F := fun ω => (∏ j, E j ω)*eval (Z ω) p
    MemLp F 2 μ ∧
      ∫ ω,F ω^2 ∂μ≤
        ((Fintype.card I+1:ℝ)^(4*Fintype.card I-1)*(1+(Fintype.card I:ℝ)*Q)+
         (Fintype.card K+1:ℝ)^(4*m-1)*(1+(Fintype.card K:ℝ)*R))/2 := by
  dsimp only
  let n := Fintype.card I
  let A := fun ω => 1+∑ j,E j ω
  let D := fun ω => 1+∑ j, |Z ω j|
  let F := fun ω => (∏ j,E j ω)*eval (Z ω) p
  have hA (ω : Ω) : 0≤A ω := add_nonneg (by norm_num) (sum_nonneg fun j _ => hE₀ j ω)
  have hD (ω : Ω) : 1≤D ω := by dsimp [D]; linarith [sum_nonneg (s:=univ) (fun j _ => abs_nonneg (Z ω j))]
  have hEval (ω : Ω) : |eval (Z ω) p|≤D ω^m := by
    have hZpt (j : K) : |Z ω j|≤D ω := by
      have h := Finset.single_le_sum (s:=univ) (f:=fun j => |Z ω j|) (fun j _ => abs_nonneg _) (mem_univ j)
      dsimp [D]
      linarith
    refine (abs_eval_le_coeffSum_mul_pow p (Z ω) (D ω) (hD ω) hZpt).trans ?_
    calc
      _ ≤ 1*(D ω)^p.totalDegree := mul_le_mul_of_nonneg_right hc (pow_nonneg (by linarith [hD ω]) _)
      _ ≤ _ := by rw [one_mul]; exact pow_le_pow_right₀ (hD ω) hp
  have hF (ω : Ω) : |F ω|≤A ω^n*D ω^m := by
    rw [show F ω=(∏ j,E j ω)*eval (Z ω) p from rfl,abs_mul,abs_of_nonneg (prod_nonneg fun j _ => hE₀ j ω)]
    apply mul_le_mul _ (hEval ω) (abs_nonneg _) (pow_nonneg (hA ω) _)
    calc
      _ ≤ ∏ _j : I, A ω := prod_le_prod (fun j _ => hE₀ j ω) (fun j _ => by
        have hh := Finset.single_le_sum (f:=fun j => E j ω) (fun j _ => hE₀ j ω) (mem_univ j)
        dsimp [A]; linarith)
      _ = _ := by simp [n]
  have hpt (ω : Ω) : F ω^2 ≤ (A ω^(4*n)+D ω^(4*m))/2 := by
    have h := pow_le_pow_left₀ (abs_nonneg _) (hF ω) 2
    have hh : F ω^2≤A ω^(n*2)*D ω^(m*2) := by
      simpa only [sq_abs,mul_pow,← pow_mul] using h
    have h' := sq_nonneg (A ω^(n*2)-D ω^(m*2))
    rw [sub_sq,← pow_mul,← pow_mul] at h'
    have hn : n*2*2=4*n := by omega
    have hm' : m*2*2=4*m := by omega
    rw [hn,hm'] at h'
    linarith [hh]
  have hAI := integral_one_add_sum_pow_le E hE hE₀ (4*n) (by omega) Q hEI hEQ
  have hZI' (j : K) : AEStronglyMeasurable (fun ω => |Z ω j|) μ :=
    by simpa only [Real.norm_eq_abs] using ((continuous_apply j).comp_aestronglyMeasurable hZ).norm
  have hDI := integral_one_add_sum_pow_le (fun j ω => |Z ω j|) hZI' (fun _ _ => abs_nonneg _) (4*m) (by omega) R hZI hZR
  have hFa : AEStronglyMeasurable F μ :=
    (Finset.aestronglyMeasurable_fun_prod _ (fun j _ => hE j)).mul ((MvPolynomial.continuous_eval p).comp_aestronglyMeasurable hZ)
  have hi : Integrable (fun ω => (A ω^(4*n)+D ω^(4*m))/2) μ := (hAI.1.add hDI.1).div_const 2
  have hFint : Integrable (fun ω => F ω^2) μ := by
    refine hi.mono' (hFa.pow _) ?_
    filter_upwards [] with ω
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact hpt ω
  refine ⟨(memLp_two_iff_integrable_sq hFa).mpr hFint,(integral_mono hFint hi hpt).trans ?_⟩
  rw [integral_div,integral_add hAI.1 hDI.1]
  gcongr
  · exact hAI.2
  · exact hDI.2
end OrientedLines

namespace OrientedLines.Analysis
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial ContinuousLinearMap
open scoped Topology
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
variable {J K : Type*} [Fintype J] [Fintype K] [DecidableEq K]

theorem tendstoInMeasure_energy_product_poly
    (V : J → Submodule ℝ H) (x : J → H)
    (S : ℕ → Ω → J → H →L[ℝ] H) (Slim : Ω → J → H →L[ℝ] H)
    (hS : ∀ n m ω j, S n ω j*S m ω j=0)
    (hSt : TendstoInMeasure μ S atTop Slim)
    (Z : ℕ → Ω → K → ℝ) (Zlim : Ω → K → ℝ)
    (hZt : TendstoInMeasure μ Z atTop Zlim)
    (p : MvPolynomial K ℝ)
    (hf : ∀ n, AEStronglyMeasurable (fun ω =>
      (∏ j, ‖transformedMinimizer (V j) (x j) (1+S n ω j)‖^2)*eval (Z n ω) p) μ) :
    TendstoInMeasure μ
      (fun n ω => (∏ j, ‖transformedMinimizer (V j) (x j) (1+S n ω j)‖^2)*eval (Z n ω) p) atTop
      (fun ω => (∏ j, ‖transformedMinimizer (V j) (x j) (1+Slim ω j)‖^2)*eval (Zlim ω) p) := by
  apply (exists_seq_tendstoInMeasure_atTop_iff hf).mpr
  intro ns hns
  have hj := tendstoInMeasure_prod hSt hZt
  obtain ⟨ms,hms,hω⟩ := (hj.comp hns.tendsto_atTop).exists_seq_tendsto_ae
  refine ⟨ms,hms,?_⟩
  filter_upwards [hω] with ω hω
  have hS' : Tendsto (fun n => S (ns (ms n)) ω) atTop (𝓝 (Slim ω)) :=
    continuous_fst.continuousAt.tendsto.comp hω
  have hZ' : Tendsto (fun n => Z (ns (ms n)) ω) atTop (𝓝 (Zlim ω)) :=
    continuous_snd.continuousAt.tendsto.comp hω
  have hEj (j : J) : Tendsto (fun n => ‖transformedMinimizer (V j) (x j) (1+S (ns (ms n)) ω j)‖^2)
      atTop (𝓝 (‖transformedMinimizer (V j) (x j) (1+Slim ω j)‖^2)) :=
    tendsto_energy_of_nilpotent_series (V j) (x j) _ _ (fun n m => hS _ _ ω j)
      ((continuous_apply j).continuousAt.tendsto.comp hS')
  exact (tendsto_finsetProd _ (fun j _ => hEj j)).mul ((MvPolynomial.continuous_eval p).continuousAt.tendsto.comp hZ')

theorem sum_stream_operators_mul_zero
    (L : ℕ → H →L[ℝ] H) (hL : ∀ b c z,L b (L c z)=0)
    (u v : ℕ → ℝ) (n m : ℕ) :
    (∑ b∈range n,u b • L b)*(∑ c∈range m,v c • L c)=0 := by
  ext z
  simp [Finset.sum_mul,Finset.mul_sum,smul_mul_assoc,mul_smul_comm,mul_apply,hL]

theorem exists_countable_stream_limit
    (X : ℕ → Ω → ℝ) (hi : iIndepFun X μ) (hG : ∀ b,HasSubgaussianMGF (X b) 1 μ)
    (L : J → ℕ → H →L[ℝ] H) (D : ℝ)
    (hL : ∀ j (S : Finset ℕ) (z : H), ∑ b∈S,‖L j b z‖^2≤D*‖z‖^2) :
    ∃ S : Ω → J → H →L[ℝ] H,
      TendstoInMeasure μ (fun n ω j => ∑ b∈range n,X b ω • L j b) atTop S := by
  letI : MeasurableSpace (H →L[ℝ] H) := borel _
  letI : BorelSpace (H →L[ℝ] H) := ⟨rfl⟩
  have h (j : J) := exists_tendstoInMeasure_vector_series X hi hG (L j)
    (summable_norm_sq_operator_of_bound (L j) D (hL j))
  choose g hga hg using h
  exact ⟨fun ω j => g j ω,tendstoInMeasure_pi hg⟩

theorem exists_countable_coarse_limit
    (X : ℕ → Ω → ℝ) (hi : iIndepFun X μ) (hG : ∀ b,HasSubgaussianMGF (X b) 1 μ)
    (A : K → ℕ → ℝ) (hA : ∀ j,Summable (fun b => (A j b)^2)) :
    ∃ Z : Ω → K → ℝ, TendstoInMeasure μ (fun n ω j => ∑ b∈range n,A j b*X b ω) atTop Z := by
  have h (j : K) := exists_tendstoInMeasure_vector_series X hi hG (A j)
    (by simpa [Real.norm_eq_abs,sq_abs] using hA j)
  choose g hga hg using h
  refine ⟨fun ω j => g j ω,tendstoInMeasure_pi ?_⟩
  intro j
  simpa only [smul_eq_mul,mul_comm] using hg j
end OrientedLines.Analysis

namespace OrientedLines.Analysis
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial
open scoped Topology NNReal ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
variable {K X : Type*} [Fintype K] [DecidableEq K]
variable [TopologicalSpace X] [SecondCountableTopology X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]

noncomputable def partialStreamEnergy (V : Submodule ℝ H) (x : H) (L : ℕ → H →L[ℝ] H)
    (ξ : X → ℝ) (N : ℕ) (e : ℕ → X) : ℝ :=
  streamEnergy V x (fun b : range N => L b) (fun b => ξ (e b))

theorem partialStreamEnergy_eq (V : Submodule ℝ H) (x : H) (L : ℕ → H →L[ℝ] H)
    (ξ : X → ℝ) (N : ℕ) (e : ℕ → X) :
    partialStreamEnergy V x L ξ N e = ‖transformedMinimizer V x (1+∑ b∈range N,ξ (e b) • L b)‖^2 := by
  unfold partialStreamEnergy streamEnergy linearStreamTransform
  rw [Finset.sum_coe_sort (range N) (fun b => ξ (e b) • L b)]

theorem continuous_partialStreamEnergy_restrict (V : Submodule ℝ H) (x : H) (L : ℕ → H →L[ℝ] H)
    (hL : ∀ b c z,L b (L c z)=0) (ξ : X → ℝ) (hξ : Continuous ξ) (N : ℕ) :
    Continuous (fun e : range N → X => streamEnergy V x (fun b : range N => L b) (ξ ∘ e)) :=
  (contDiff_streamEnergy V x (fun b : range N => L b) (fun b c => hL b c)).continuous.comp (continuous_iid_array ξ hξ)

theorem memLp_partialStreamEnergy (V : Submodule ℝ H) (x : H) (L : ℕ → H →L[ℝ] H)
    (hL : ∀ b c z,L b (L c z)=0) (ξ : X → ℝ) (hξ : Continuous ξ) (N : ℕ) (p : ℝ≥0∞) :
    MemLp (partialStreamEnergy V x L ξ N) p (Measure.infinitePi fun _ : ℕ => μ) := by
  have h := continuous_partialStreamEnergy_restrict V x L hL ξ hξ N
  exact memLp_infinitePi_restrict μ _ (h.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))

theorem integral_partialStreamEnergy_pow (V : Submodule ℝ H) (x : H) (L : ℕ → H →L[ℝ] H)
    (hL : ∀ b c z,L b (L c z)=0) (ξ : X → ℝ) (hξ : Continuous ξ) (N k : ℕ) :
    ∫ e, (partialStreamEnergy V x L ξ N e)^k ∂(Measure.infinitePi fun _ : ℕ => μ) =
      ∫ e : range N → X, (streamEnergy V x (fun b : range N => L b) (ξ ∘ e))^k ∂(Measure.pi fun _ : range N => μ) := by
  exact integral_infinitePi_restrict μ _ ((continuous_partialStreamEnergy_restrict V x L hL ξ hξ N).pow k).aestronglyMeasurable

theorem streamEnergyProduct_finRange_eq {n : ℕ} {B : Type*} [Fintype B] [DecidableEq B]
    (V : Fin n → Submodule ℝ H) (x : Fin n → H) (L : Fin n → B → H →L[ℝ] H) (ξ : B → ℝ) :
    streamEnergyProduct (List.finRange n) V x L ξ = ∏ j, streamEnergy (V j) (x j) (L j) ξ := by
  rw [streamEnergyProduct,← List.ofFn_eq_map,List.prod_ofFn]

theorem abs_countable_partial_comparison {n : ℕ} (hn : 1≤n)
    (ξ : X → ℝ) (hξ : Continuous ξ) (hb : ∀ x, |ξ x|≤1)
    (hmean : ∫ x, ξ x ∂μ=0) (hthird : ∫ x, ξ x^3 ∂μ=0)
    (V : Fin n → Submodule ℝ H) (x : Fin n → H)
    (L : Fin n → ℕ → H →L[ℝ] H) (hL : ∀ j b c z,L j b (L j c z)=0)
    (A : K → ℕ → ℝ) (p : MvPolynomial K ℝ) (m : ℕ) (hm : 1≤m)
    (hp : p.totalDegree≤m) (hcoeff : ∑ d∈p.support,|p.coeff d|≤1)
    {C D Q η r : ℝ} (hC : 0≤C) (hD : 0≤D) (hQ : 0≤Q) (hη : 0≤η) (hr : 0≤r)
    (N : ℕ)
    (hbound : ∀ j b, ‖L j b‖≤C)
    (hsum : ∀ j y, ∑ b∈range N,(‖L j b y‖^2+‖ContinuousLinearMap.adjoint (L j b) y‖^2)≤D*‖y‖^2)
    (hcancel : ∀ j k,‖∑ b∈range N,A k b • L j b‖≤r)
    (hmom : ∀ j, ∫ e, (partialStreamEnergy (V j) (x j) (L j) ξ N e)^(2*n) ∂(Measure.infinitePi fun _ : ℕ => μ)≤Q)
    (hA : ∀ k b, |A k b|≤η) (hA₂ : ∀ k, ∑ b∈range N,(A k b)^2≤1) :
    let F := fun e : ℕ → X => ∏ j, partialStreamEnergy (V j) (x j) (L j) ξ N e
    let Z := fun e : ℕ → X => fun j => ∑ b∈range N,A j b*ξ (e b)
    let G := fun z : ℕ → ℝ => fun j => ∑ b∈range N,(Real.sqrt (∫ x,ξ x^2 ∂μ)*A j b)*z b
    |(∫ e, F e*eval (Z e) p ∂(Measure.infinitePi fun _ : ℕ => μ)) -
      (∫ e, F e ∂(Measure.infinitePi fun _ : ℕ => μ))*
        (∫ z, eval (G z) p ∂(Measure.infinitePi fun _ : ℕ => gaussianReal 0 1))|≤
      η*((2/3)*((m:ℝ)+3*m^2+3*m^3+m^4)*affineComparisonMoment m 1 m (streamProductMoment C D Q n)) +
        (m:ℝ)*(2*n*r)*affineComparisonMoment m 1 m (streamProductMoment C D Q n) := by
  dsimp only
  let B := ↥(range N)
  let L' : Fin n → B → H →L[ℝ] H := fun j b => L j b
  let A' : K → B → ℝ := fun j b => A j b
  let F := streamEnergyProduct (List.finRange n) V x L'
  let v := ∫ x,ξ x^2 ∂μ
  have hh := abs_variance_streamEnergy_polynomial_comparison_linear_residual μ hn ξ hξ hb hmean hthird
    V x L' (fun j b c => hL j b c) A' p m hm hp hcoeff hC hD hQ hη hr
    (fun j b => hbound j b)
    (fun j y => by
      change (∑ b : range N, (‖L j b y‖^2+‖ContinuousLinearMap.adjoint (L j b) y‖^2))≤_
      rw [Finset.sum_coe_sort (range N) (fun b => ‖L j b y‖^2+‖ContinuousLinearMap.adjoint (L j b) y‖^2)]
      exact hsum j y)
    (fun j k => by
      change ‖∑ b : range N,A k b • L j b‖≤_
      rw [Finset.sum_coe_sort (range N) (fun b => A k b • L j b)]
      exact hcancel j k)
    (fun j => by
      have h := hmom j
      rw [integral_partialStreamEnergy_pow μ (V j) (x j) (L j) (hL j) ξ hξ N (2*n)] at h
      exact h)
    (fun k b => hA k b) (fun k => by
      change (∑ b : range N,(A k b)^2)≤_
      rw [Finset.sum_coe_sort (range N) (fun b => (A k b)^2)]
      exact hA₂ k)
  have hFc : Continuous (fun e : B → X => F (ξ ∘ e)) :=
    (contDiff_streamEnergyProduct (List.finRange n) V x L' (fun j b c => hL j b c)).continuous.comp (continuous_iid_array ξ hξ)
  have hZc : Continuous (fun e : B → X => coarseForms A' (ξ ∘ e)) := by
    apply continuous_pi
    intro j
    apply continuous_finsetSum
    intro b _
    exact continuous_const.mul (hξ.comp (continuous_apply b))
  have hFZc : Continuous (fun e : B → X => F (ξ ∘ e)*eval (coarseForms A' (ξ ∘ e)) p) :=
    hFc.mul ((MvPolynomial.continuous_eval p).comp hZc)
  have hG : Integrable (fun z : B → ℝ => eval (fun j => ∑ b,(Real.sqrt v*A' j b)*z b) p) (standardGaussianLaw B) := by
    simpa using integrable_gaussian_affine_poly (fun j b => Real.sqrt v*A' j b) (fun _ => 0) p
  have heF := integral_infinitePi_restrict (I:=range N) μ _ hFc.aestronglyMeasurable
  have heFZ := integral_infinitePi_restrict (I:=range N) μ _ hFZc.aestronglyMeasurable
  have heG := integral_infinitePi_restrict (I:=range N) (gaussianReal 0 1) _ hG.aestronglyMeasurable
  dsimp only at hh
  change |(∫ e : B → X, F (ξ ∘ e)*eval (coarseForms A' (ξ ∘ e)) p ∂(Measure.pi fun _ : B => μ)) -
      (∫ e : B → X, F (ξ ∘ e) ∂(Measure.pi fun _ : B => μ))*(∫ z : B → ℝ, eval (fun j => ∑ b, (Real.sqrt v*A' j b)*z b) p ∂standardGaussianLaw B)| ≤ _ at hh
  rw [← heF,← heFZ,show standardGaussianLaw B = Measure.pi (fun _ : B => gaussianReal 0 1) by rfl,← heG] at hh
  have heF' (e : ℕ → X) : F (ξ ∘ (range N).restrict e) = ∏ j, partialStreamEnergy (V j) (x j) (L j) ξ N e := by
    rw [show F=streamEnergyProduct (List.finRange n) V x L' by rfl,streamEnergyProduct_finRange_eq]
    rfl
  have heZ' (e : ℕ → X) : coarseForms A' (ξ ∘ (range N).restrict e)=fun j => ∑ b∈range N,A j b*ξ (e b) := by
    funext j
    change (∑ b : range N,A j b*ξ (e b))=_
    exact Finset.sum_coe_sort (range N) (fun b : ℕ => A j b*ξ (e b))
  have heG' (z : ℕ → ℝ) : (fun j => ∑ b:B,(Real.sqrt v*A' j b)*(range N).restrict z b)=
      fun j => ∑ b∈range N,(Real.sqrt v*A j b)*z b := by
    funext j
    change (∑ b : range N,(Real.sqrt v*A j b)*z b)=_
    exact Finset.sum_coe_sort (range N) (fun b : ℕ => (Real.sqrt v*A j b)*z b)
  simpa only [heF',heZ',heG',v] using hh
end OrientedLines.Analysis

namespace OrientedLines
open MeasureTheory ProbabilityTheory Finset Filter
open scoped NNReal ENNReal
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

theorem integral_abs_partial_pow_le (X : ℕ → Ω → ℝ) (hi : iIndepFun X μ)
    (hG : ∀ b,HasSubgaussianMGF (X b) 1 μ) (a : ℕ → ℝ) (N : ℕ)
    (ha : ∑ b∈range N,(a b)^2≤1) (k : ℕ) :
    ∫ ω,|∑ b∈range N,a b*X b ω|^k ∂μ≤2*Real.exp (1/2)*(k.factorial:ℝ) := by
  have h := integral_abs_pow_le (hasSubgaussianMGF_weighted_partial X hi hG a N) k (t:=1) (by norm_num)
  have he : ((∑ b∈range N,‖a b‖₊^2 : ℝ≥0):ℝ) = ∑ b∈range N,(a b)^2 := by
    simp [Real.norm_eq_abs,sq_abs]
  rw [he] at h
  norm_num at h
  refine h.trans ?_
  have hE := Real.exp_le_exp.mpr (show (∑ b∈range N,(a b)^2)/2≤1/2 by linarith)
  calc
    _ ≤ (k.factorial:ℝ)*(2*Real.exp (1/2)) := by gcongr
    _ = _ := by ring

variable {J K H : Type*} [Fintype K] [NormedAddCommGroup H] [NormedSpace ℝ H] [CompleteSpace H]

theorem exists_partial_covariance_residual (L : J → ℕ → H →L[ℝ] H) (A : K → ℕ → ℝ)
    (D : ℝ) (hD : 0≤D)
    (hA : ∀ k,Summable (fun b => (A k b)^2))
    (hL : ∀ j (S : Finset ℕ) (y : H),∑ b∈S,‖L j b y‖^2≤D*‖y‖^2)
    (hc : ∀ j k,Tendsto (fun N => ∑ b∈range N,A k b • L j b) atTop (nhds 0)) :
    ∃ r : ℕ → ℝ, (∀ N, 0≤r N) ∧ Tendsto r atTop (nhds 0) ∧
      ∀ N j k, ‖∑ b∈range N,A k b • L j b‖≤r N := by
  let t := fun k N => (∑' b,(A k b)^2)-(∑ b∈range N,(A k b)^2)
  let r := fun N => Real.sqrt D*Real.sqrt (∑ k,t k N)
  have ht₀ (k : K) (N : ℕ) : 0≤t k N := sub_nonneg.mpr ((hA k).sum_le_tsum _ (fun _ _ => sq_nonneg _))
  have ht (k : K) : Tendsto (t k) atTop (nhds 0) := by
    let a := ∑' b,(A k b)^2
    have ha : Tendsto (fun N => ∑ b∈range N,(A k b)^2) atTop (nhds a) := (hA k).hasSum.tendsto_sum_nat
    have hh : Tendsto (fun N => a-∑ b∈range N,(A k b)^2) atTop (nhds (a-a)) :=
      (tendsto_const_nhds (x:=a)).sub ha
    rw [sub_self] at hh
    exact hh
  refine ⟨r,fun N => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _),?_,?_⟩
  · have hsum : Tendsto (fun N => ∑ k,t k N) atTop (nhds (∑ _k : K,(0:ℝ))) := tendsto_finsetSum _ (fun k _ => ht k)
    simp only [sum_const_zero] at hsum
    simpa [r] using (tendsto_const_nhds (x:=Real.sqrt D)).mul (Real.continuous_sqrt.continuousAt.tendsto.comp hsum)
  · intro N j k
    refine (norm_partial_operator_sum_le_tail_of_tendsto_zero (L j) (A k) D hD (hA k) (hL j) (hc j k) N).trans ?_
    apply mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (Real.sqrt_nonneg _)
    exact single_le_sum (fun k _ => ht₀ k N) (mem_univ k)
end OrientedLines

namespace OrientedLines.Analysis
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial
open scoped Topology NNReal ENNReal
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
variable {K X : Type*} [Fintype K] [DecidableEq K]
variable [TopologicalSpace X] [SecondCountableTopology X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]

/-- Countable joint comparison for the actual affine minimum energies.
The random operator and coarse forms are the limits in measure of the finite sums. -/
theorem exists_countable_streamEnergy_comparison {n : ℕ} (hn : 1≤n)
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
    (hA₂ : ∀ k, ∑' b,(A k b)^2≤1) :
    let ν := Measure.infinitePi fun _ : ℕ => μ
    let ρ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
    let v := ∫ x, ξ x^2 ∂μ
    ∃ S : (ℕ → X) → Fin n → H →L[ℝ] H, ∃ Z : (ℕ → X) → K → ℝ, ∃ G : (ℕ → ℝ) → K → ℝ,
      TendstoInMeasure ν (fun N e j => ∑ b∈range N,ξ (e b) • L j b) atTop S ∧
      TendstoInMeasure ν (fun N e j => ∑ b∈range N,A j b*ξ (e b)) atTop Z ∧
      TendstoInMeasure ρ (fun N z j => ∑ b∈range N,(Real.sqrt v*A j b)*z b) atTop G ∧
      let F := fun e => ∏ j, ‖transformedMinimizer (V j) (x j) (1+S e j)‖^2
      |(∫ e, F e*eval (Z e) p ∂ν)-(∫ e,F e ∂ν)*(∫ z,eval (G z) p ∂ρ)| ≤
        η*((2/3)*((m:ℝ)+3*m^2+3*m^3+m^4)*affineComparisonMoment m 1 m (streamProductMoment C D Q n)) := by
  classical
  dsimp only
  let ν := Measure.infinitePi fun _ : ℕ => μ
  let ρ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
  let v := ∫ x, ξ x^2 ∂μ
  have hv : 0≤v := integral_nonneg fun _ => sq_nonneg _
  have hv₁ : v≤1 := by
    refine le_trans (integral_mono ((hξ.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      (integrable_const 1) fun y => ?_) (by simp)
    nlinarith [sq_abs (ξ y),hb y,abs_nonneg (ξ y)]
  let Aγ := fun k b => Real.sqrt v*A k b
  have ha (N : ℕ) (k : K) : ∑ b∈range N,(A k b)^2≤1 :=
    ((hAs k).sum_le_tsum _ (fun _ _ => sq_nonneg _)).trans (hA₂ k)
  have hγs (k : K) : Summable (fun b => (Aγ k b)^2) := by
    simpa only [Aγ,mul_pow] using (hAs k).mul_left ((Real.sqrt v)^2)
  have hγa (N : ℕ) (k : K) : ∑ b∈range N,(Aγ k b)^2≤1 := by
    simp only [Aγ,mul_pow,Real.sq_sqrt hv,← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (ha N k) hv).trans (by simpa using hv₁)
  let Xf := fun b (e : ℕ → X) => ξ (e b)
  let Xg := fun b (z : ℕ → ℝ) => z b
  have hif : iIndepFun Xf ν :=
    iIndepFun_infinitePi (X:=fun _ => ξ) (fun _ => hξ.measurable)
  have hig : iIndepFun Xg ρ :=
    iIndepFun_infinitePi (X:=fun _ => id) (fun _ => measurable_id)
  have hGf (b : ℕ) : HasSubgaussianMGF (Xf b) 1 ν :=
    hasSubgaussianMGF_infinite_iid_coord μ ξ hξ.measurable (hasSubgaussianMGF_bounded_centered μ ξ hξ.measurable hb hmean) b
  have hGg (b : ℕ) : HasSubgaussianMGF (Xg b) 1 ρ :=
    hasSubgaussianMGF_infinite_iid_coord (gaussianReal 0 1) id measurable_id hasSubgaussianMGF_standard_gaussian b
  have hsum₁ (j : Fin n) (T : Finset ℕ) (y : H) : ∑ b∈T,‖L j b y‖^2≤D*‖y‖^2 :=
    (Finset.sum_le_sum fun b _ => le_add_of_nonneg_right (sq_nonneg _)).trans (hsum j T y)
  obtain ⟨S,hSt⟩ := exists_countable_stream_limit Xf hif hGf L D hsum₁
  obtain ⟨Z,hZt⟩ := exists_countable_coarse_limit Xf hif hGf A hAs
  obtain ⟨G,hGt⟩ := exists_countable_coarse_limit Xg hig hGg Aγ hγs
  refine ⟨S,Z,G,hSt,hZt,hGt,?_⟩
  let E := fun N j => partialStreamEnergy (V j) (x j) (L j) ξ N
  let ZN := fun N e j => ∑ b∈range N,A j b*Xf b e
  let GN := fun N z j => ∑ b∈range N,Aγ j b*Xg b z
  let FN := fun N e => ∏ j,E N j e
  let F := fun e => ∏ j, ‖transformedMinimizer (V j) (x j) (1+S e j)‖^2
  let T := fun N e j => ∑ b∈range N,Xf b e • L j b
  let R := 2*Real.exp (1/2)*((4*m:ℕ).factorial:ℝ)
  let M := ((n+1:ℝ)^(4*n-1)*(1+n*Q')+(Fintype.card K+1:ℝ)^(4*m-1)*(1+(Fintype.card K:ℝ)*R))/2
  let Mg := ((1+1:ℝ)^(4*1-1)*(1+1)+(Fintype.card K+1:ℝ)^(4*m-1)*(1+(Fintype.card K:ℝ)*R))/2
  have hE (N : ℕ) (j : Fin n) (q : ℝ≥0∞) : MemLp (E N j) q ν :=
    memLp_partialStreamEnergy μ (V j) (x j) (L j) (hL j) ξ hξ N q
  have hE₀ (N : ℕ) (j : Fin n) (e : ℕ → X) : 0≤E N j e := by
    dsimp [E,partialStreamEnergy,streamEnergy]; positivity
  have hZ (N : ℕ) (j : K) := hasSubgaussianMGF_weighted_partial Xf hif hGf (A j) N
  have hG (N : ℕ) (j : K) := hasSubgaussianMGF_weighted_partial Xg hig hGg (Aγ j) N
  have hZa (N : ℕ) : AEStronglyMeasurable (ZN N) ν :=
    (aemeasurable_pi_lambda _ (fun j => (hZ N j).aemeasurable)).aestronglyMeasurable
  have hGa (N : ℕ) : AEStronglyMeasurable (GN N) ρ :=
    (aemeasurable_pi_lambda _ (fun j => (hG N j).aemeasurable)).aestronglyMeasurable
  have hFZ (N : ℕ) (q : MvPolynomial K ℝ) (hq : q.totalDegree≤m) (hqc : ∑ d∈q.support,|q.coeff d|≤1) :
      MemLp (fun e => FN N e*eval (ZN N e) q) 2 ν ∧
      ∫ e,(FN N e*eval (ZN N e) q)^2 ∂ν≤M := by
    have hh := memLp_energy_product_poly_two (μ:=ν) (E N) (ZN N) q m hm hq hqc
      (fun j => (hE N j 2).aestronglyMeasurable) (hE₀ N) (hZa N)
      (by simpa using hn) Q' R
      (fun j => by
        have hi := (hE N j (↑(4*n:ℕ) : ℝ≥0∞)).integrable_norm_pow'
        simpa [Real.norm_eq_abs,abs_of_nonneg (hE₀ N j _)] using hi)
      (fun j => by simpa [E] using hmom' N j)
      (fun j => by
        have hi := ((hZ N j).memLp (4*m:ℕ)).integrable_norm_pow'
        simpa [Real.norm_eq_abs] using hi)
      (fun j => integral_abs_partial_pow_le Xf hif hGf (A j) N (ha N j) (4*m))
    simpa [FN,M] using hh
  have hGq (N : ℕ) : MemLp (fun z => eval (GN N z) p) 2 ρ ∧ ∫ z,(eval (GN N z) p)^2 ∂ρ≤Mg := by
    have hh := memLp_energy_product_poly_two (μ:=ρ) (I:=Fin 1) (fun _ _ => (1:ℝ)) (GN N) p m hm hp hcoeff
      (fun _ => aestronglyMeasurable_const) (fun _ _ => by norm_num) (hGa N) (by simp) 1 R
      (fun _ => by simp) (fun _ => by simp)
      (fun j => by
        have hi := ((hG N j).memLp (4*m:ℕ)).integrable_norm_pow'
        simpa [Real.norm_eq_abs] using hi)
      (fun j => integral_abs_partial_pow_le Xg hig hGg (Aγ j) N (hγa N j) (4*m))
    simpa [Mg] using hh
  have hF (N : ℕ) : MemLp (FN N) 2 ν ∧ ∫ e,(FN N e)^2 ∂ν≤M := by
    simpa using hFZ N (1: MvPolynomial K ℝ) (by simp) (by simp)
  have hTN (N P : ℕ) (e : ℕ → X) (j : Fin n) : T N e j*T P e j=0 :=
    sum_stream_operators_mul_zero (L j) (hL j) _ _ N P
  have hEq (N : ℕ) (e : ℕ → X) : (∏ j,‖transformedMinimizer (V j) (x j) (1+T N e j)‖^2)=FN N e := by
    apply Finset.prod_congr rfl
    intro j _
    exact (partialStreamEnergy_eq (V j) (x j) (L j) ξ N e).symm
  have htFZ (q : MvPolynomial K ℝ) (hq : q.totalDegree≤m) (hqc : ∑ d∈q.support,|q.coeff d|≤1) :
      TendstoInMeasure ν (fun N e => FN N e*eval (ZN N e) q) atTop (fun e => F e*eval (Z e) q) := by
    have hh := tendstoInMeasure_energy_product_poly V x T S hTN hSt ZN Z hZt q
      (fun N => by simpa only [hEq] using (hFZ N q hq hqc).1.aestronglyMeasurable)
    simpa only [hEq,F] using hh
  have htF : TendstoInMeasure ν FN atTop F := by
    simpa using htFZ (1:MvPolynomial K ℝ) (by simp) (by simp)
  have htG : TendstoInMeasure ρ (fun N z => eval (GN N z) p) atTop (fun z => eval (G z) p) :=
    tendstoInMeasure_continuous_comp hGa hGt (fun z => eval z p) (MvPolynomial.continuous_eval p)
  have hlimFZ := (tendsto_integral_of_sq_moments _ _ (fun N => (hFZ N p hp hcoeff).1) M
    (fun N => (hFZ N p hp hcoeff).2) (htFZ p hp hcoeff)).2
  have hlimF := (tendsto_integral_of_sq_moments _ _ (fun N => (hF N).1) M (fun N => (hF N).2) htF).2
  have hlimG := (tendsto_integral_of_sq_moments _ _ (fun N => (hGq N).1) Mg (fun N => (hGq N).2) htG).2
  obtain ⟨r,hr,hrt,hrL⟩ := exists_partial_covariance_residual L A D hD hAs hsum₁ hcancel
  let B := affineComparisonMoment m 1 m (streamProductMoment C D Q n)
  let err := η*((2/3)*((m:ℝ)+3*m^2+3*m^3+m^4)*B)
  have hErr : Tendsto (fun N => err+(m:ℝ)*(2*n*r N)*B) atTop (𝓝 err) := by
    have hh := tendsto_const_nhds (x:=err) |>.add ((tendsto_const_nhds (x:=(m:ℝ))).mul
      ((tendsto_const_nhds (x:=2*(n:ℝ))).mul hrt) |>.mul (tendsto_const_nhds (x:=B)))
    simpa using hh
  have hbnd (N : ℕ) :
      |(∫ e, FN N e*eval (ZN N e) p ∂ν)-(∫ e,FN N e ∂ν)*(∫ z,eval (GN N z) p ∂ρ)|≤err+(m:ℝ)*(2*n*r N)*B := by
    exact abs_countable_partial_comparison μ hn ξ hξ hb hmean hthird V x L hL A p m hm hp hcoeff
      hC hD hQ hη (hr N) N hbound (fun j y => hsum j (range N) y) (hrL N) (hmom N) hA (ha N)
  exact le_of_tendsto_of_tendsto' ((hlimFZ.sub (hlimF.mul hlimG)).abs) hErr hbnd
end OrientedLines.Analysis
