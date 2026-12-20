module

public import OrientedLines.Analysis.CountableResponse
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-! # Finite direct sums of quadratic response spaces -/

@[expose] public section

open scoped ENNReal RealInnerProductSpace Topology
open Finset Filter
namespace OrientedLines.Analysis

variable {J : Type*} [Fintype J] [DecidableEq J] (H : J → Type*)
    [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
    [∀ j, FiniteDimensional ℝ (H j)]

abbrev ResponseDirectSum := PiLp 2 H

noncomputable def responseEmbed (j : J) : H j →L[ℝ] ResponseDirectSum H :=
  LinearMap.toContinuousLinearMap
    { toFun := PiLp.single 2 j
      map_add' := fun _ _ => PiLp.single_add 2 j
      map_smul' := by
        intro c x
        ext k
        by_cases hk : k=j
        · subst k
          simp [PiLp.single_eq_same]
        · simp [PiLp.single_eq_of_ne 2 hk] }

@[simp] theorem responseEmbed_apply (j : J) (x : H j) :
    responseEmbed H j x = PiLp.single 2 j x := rfl

@[simp] theorem norm_responseEmbed (j : J) (x : H j) :
    ‖responseEmbed H j x‖ = ‖x‖ := PiLp.norm_single 2 H j x

theorem inner_responseEmbed (j : J) (x : H j) (y : ResponseDirectSum H) :
    ⟪responseEmbed H j x,y⟫ = ⟪x,y j⟫ := by
  rw [PiLp.inner_apply]
  classical
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [PiLp.single_eq_of_ne 2 hk]
  · simp

omit [DecidableEq J] [∀ j, FiniteDimensional ℝ (H j)] in
theorem norm_proj_responseDirectSum_le (j : J) (z : ResponseDirectSum H) :
    ‖z j‖ ≤ ‖z‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [← real_inner_self_eq_norm_sq (x := z),PiLp.inner_apply]
  simpa only [real_inner_self_eq_norm_sq] using
    (Finset.single_le_sum (f := fun k => ‖z k‖^2) (fun _ _ => sq_nonneg _) (mem_univ j))

noncomputable def responseOpEmbed (j : J) (A : H j →L[ℝ] H j) :
    ResponseDirectSum H →L[ℝ] ResponseDirectSum H :=
  (responseEmbed H j).comp (A.comp (PiLp.proj 2 H j))

theorem responseOpEmbed_apply (j : J) (A : H j →L[ℝ] H j) (z : ResponseDirectSum H) :
    responseOpEmbed H j A z = responseEmbed H j (A (z j)) := rfl

theorem responseOpEmbed_embed (j : J) (A : H j →L[ℝ] H j) (z : H j) :
    responseOpEmbed H j A (responseEmbed H j z) = responseEmbed H j (A z) := by
  rw [responseOpEmbed_apply]
  simp

theorem norm_responseOpEmbed_le (j : J) (A : H j →L[ℝ] H j) :
    ‖responseOpEmbed H j A‖ ≤ ‖A‖ := by
  apply (responseOpEmbed H j A).opNorm_le_bound (norm_nonneg _)
  intro z
  rw [responseOpEmbed_apply,norm_responseEmbed]
  exact (A.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_proj_responseDirectSum_le H j z) (norm_nonneg _))

theorem responseOpEmbed_adjoint (j : J) (A : H j →L[ℝ] H j) :
    ContinuousLinearMap.adjoint (responseOpEmbed H j A) =
      responseOpEmbed H j (ContinuousLinearMap.adjoint A) := by
  ext z : 1
  apply ext_inner_left ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right,responseOpEmbed_apply,responseOpEmbed_apply,
    inner_responseEmbed]
  calc
    _ = ⟪w j,ContinuousLinearMap.adjoint A (z j)⟫ :=
      (ContinuousLinearMap.adjoint_inner_right A _ _).symm
    _ = ⟪ContinuousLinearMap.adjoint A (z j),w j⟫ := real_inner_comm _ _
    _ = ⟪responseEmbed H j (ContinuousLinearMap.adjoint A (z j)),w⟫ :=
      (inner_responseEmbed H j _ w).symm
    _ = _ := real_inner_comm _ _

noncomputable def responseOpEmbedCLM (j : J) :
    (H j →L[ℝ] H j) →L[ℝ] (ResponseDirectSum H →L[ℝ] ResponseDirectSum H) :=
  LinearMap.toContinuousLinearMap {
    toFun := responseOpEmbed H j
    map_add' := by intro A B; ext z : 1; simp [responseOpEmbed_apply,map_add]
    map_smul' := by intro c A; ext z : 1; simp [responseOpEmbed_apply,map_smul] }

theorem responseOpEmbedCLM_apply (j : J) (A : H j →L[ℝ] H j) :
    responseOpEmbedCLM H j A = responseOpEmbed H j A := rfl

theorem responseOpEmbed_mul_zero (j : J) (A B : H j →L[ℝ] H j)
    (h : ∀ z,A (B z)=0) (z : ResponseDirectSum H) :
    responseOpEmbed H j A (responseOpEmbed H j B z) = 0 := by
  rw [responseOpEmbed_apply H j B,responseOpEmbed_embed,h,map_zero]

theorem sum_sq_responseOpEmbed_le {I : Type*} (S : Finset I) (j : J)
    (L : I → H j →L[ℝ] H j) {D : ℝ} (hD : 0 ≤ D)
    (h : ∀ z : H j, ∑ b ∈ S, (‖L b z‖^2+‖ContinuousLinearMap.adjoint (L b) z‖^2) ≤ D*‖z‖^2)
    (z : ResponseDirectSum H) :
    ∑ b ∈ S, (‖responseOpEmbed H j (L b) z‖^2 +
      ‖ContinuousLinearMap.adjoint (responseOpEmbed H j (L b)) z‖^2) ≤ D*‖z‖^2 := by
  simp_rw [responseOpEmbed_adjoint,responseOpEmbed_apply,norm_responseEmbed]
  exact (h (z j)).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (norm_proj_responseDirectSum_le H j z) 2) hD)

theorem responseTransform_embed (j : J) (A : H j →L[ℝ] H j) (x : H j) :
    (1+responseOpEmbed H j A) (responseEmbed H j x) = responseEmbed H j ((1+A) x) := by
  rw [add_apply,one_apply_eq_self,responseOpEmbed_embed,
    add_apply,one_apply_eq_self,map_add]

theorem transformedMinimizer_responseEmbed (j : J) (V : Submodule ℝ (H j))
    (x : H j) (A : H j →L[ℝ] H j) :
    transformedMinimizer (V.map (responseEmbed H j).toLinearMap) (responseEmbed H j x)
      (1+responseOpEmbed H j A) =
      responseEmbed H j (transformedMinimizer V x (1+A)) := by
  let V' := V.map (responseEmbed H j).toLinearMap
  let x' := responseEmbed H j x
  let T := 1+A
  let T' := 1+responseOpEmbed H j A
  let Y := transformedMinimizer V' x' T'
  let y := responseEmbed H j (transformedMinimizer V x T)
  have hya : ∃ v : V', y = T' (x'+v) := by
    obtain ⟨v,hv⟩ := transformedMinimizer_mem_affine V x T
    refine ⟨⟨responseEmbed H j v,⟨v,v.property,rfl⟩⟩,?_⟩
    change responseEmbed H j (transformedMinimizer V x T) =
      T' (responseEmbed H j x+responseEmbed H j v)
    rw [hv,← map_add,responseTransform_embed]
  obtain ⟨v,hv⟩ := hya
  obtain ⟨w,hw⟩ := transformedMinimizer_mem_affine V' x' T'
  have hd : y-Y ∈ transformedVariation V' T' := by
    refine ⟨((v-w:V') : ResponseDirectSum H),(v-w).property,?_⟩
    change T' ((v:ResponseDirectSum H)-(w:ResponseDirectSum H)) = y-Y
    rw [hv,show Y = T' (x'+w) from hw,map_sub]
    simp only [map_add]
    abel
  have hyorth (u : transformedVariation V' T') : ⟪y,(u:ResponseDirectSum H)⟫ = 0 := by
    obtain ⟨u₀,hu₀,hu⟩ := u.property
    obtain ⟨a,ha,hea⟩ := Submodule.mem_map.mp hu₀
    have he : (u:ResponseDirectSum H) = responseEmbed H j (T a) := by
      rw [← hu,← hea]
      exact responseTransform_embed H j A a
    rw [he,show y = responseEmbed H j (transformedMinimizer V x T) from rfl,inner_responseEmbed]
    simp only [responseEmbed_apply,PiLp.single_eq_same]
    exact transformedMinimizer_orthogonal V x T ⟨T a,⟨a,ha,rfl⟩⟩
  have hz : ⟪y-Y,y-Y⟫ = 0 := by
    rw [inner_sub_left,hyorth ⟨y-Y,hd⟩,transformedMinimizer_orthogonal V' x' T' ⟨y-Y,hd⟩,sub_zero]
  exact (sub_eq_zero.mp (inner_self_eq_zero.mp hz)).symm

theorem responseOpEmbed_sum {I : Type*} (S : Finset I) (j : J)
    (L : I → H j →L[ℝ] H j) (a : I → ℝ) :
    responseOpEmbed H j (∑ b ∈ S, a b • L b) =
      ∑ b ∈ S, a b • responseOpEmbed H j (L b) := by
  rw [← responseOpEmbedCLM_apply,map_sum]
  simp only [map_smul,responseOpEmbedCLM_apply]

theorem norm_sq_transformedMinimizer_responseEmbed (j : J) (V : Submodule ℝ (H j))
    (x : H j) (A : H j →L[ℝ] H j) :
    ‖transformedMinimizer (V.map (responseEmbed H j).toLinearMap) (responseEmbed H j x)
      (1+responseOpEmbed H j A)‖^2 = ‖transformedMinimizer V x (1+A)‖^2 := by
  rw [transformedMinimizer_responseEmbed,norm_responseEmbed]

theorem inner_responseEmbed_responseEmbed (j : J) (x y : H j) :
    ⟪responseEmbed H j x,responseEmbed H j y⟫ = ⟪x,y⟫ := by rw [inner_responseEmbed]; simp

theorem quadratic_responseEmbed (j : J) (A : H j →L[ℝ] H j) (x : H j) :
    ⟪responseEmbed H j x,responseOpEmbed H j A (responseEmbed H j x)⟫ = ⟪x,A x⟫ := by
  rw [responseOpEmbed_embed,inner_responseEmbed_responseEmbed]

theorem symm_responseOpEmbed (j : J) (B : H j →L[ℝ] H j)
    (h : ∀ x y,⟪B x,y⟫ = ⟪x,B y⟫) (x y : ResponseDirectSum H) :
    ⟪responseOpEmbed H j B x,y⟫ = ⟪x,responseOpEmbed H j B y⟫ := by
  rw [responseOpEmbed_apply,responseOpEmbed_apply,inner_responseEmbed,h]
  calc
    _ = ⟪B (y j),x j⟫ := real_inner_comm _ _
    _ = ⟪responseEmbed H j (B (y j)), x⟫ := (inner_responseEmbed H j _ x).symm
    _ = _ := real_inner_comm _ _

theorem partialStreamEnergy_responseEmbed {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (j : J) (V : Submodule ℝ (H j)) (x : H j)
    (L : ℕ → H j →L[ℝ] H j) (ξ : X → ℝ) (N : ℕ) (e : ℕ → X) :
    partialStreamEnergy (V.map (responseEmbed H j).toLinearMap) (responseEmbed H j x)
      (fun b => responseOpEmbed H j (L b)) ξ N e = partialStreamEnergy V x L ξ N e := by
  rw [partialStreamEnergy_eq,partialStreamEnergy_eq,← responseOpEmbed_sum,
    norm_sq_transformedMinimizer_responseEmbed]

theorem tendsto_responseOpEmbed_sum_zero (j : J) (L : ℕ → H j →L[ℝ] H j) (a : ℕ → ℝ)
    (h : Tendsto (fun N => ∑ b ∈ range N, a b • L b) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ b ∈ range N, a b • responseOpEmbed H j (L b)) atTop (𝓝 0) := by
  have hh := (responseOpEmbedCLM H j).continuous.continuousAt.tendsto.comp h
  rw [map_zero] at hh
  apply hh.congr
  intro N
  exact responseOpEmbed_sum H (range N) j L a

end OrientedLines.Analysis

open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial ContinuousLinearMap
open scoped Topology ENNReal NNReal RealInnerProductSpace
namespace OrientedLines.Analysis
variable {K X : Type*} [Fintype K] [DecidableEq K]
variable [TopologicalSpace X] [SecondCountableTopology X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]
set_option maxHeartbeats 2000000

theorem abs_countable_quadratic_response_rate_of_limits_dependent {n : ℕ} (hn : 1≤n)
    (H : Fin n → Type*) [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
    [∀ j, FiniteDimensional ℝ (H j)] [∀ j, CompleteSpace (H j)]
    (ξ : X → ℝ) (hξ : Continuous ξ) (hb : ∀ x, |ξ x|≤1)
    (hmean : ∫ x, ξ x ∂μ=0) (hthird : ∫ x, ξ x^3 ∂μ=0)
    (V : (j : Fin n) → Submodule ℝ (H j)) (x : (j : Fin n) → H j)
    (L : (j : Fin n) → ℕ → H j →L[ℝ] H j) (hL : ∀ j b c z,L j b (L j c z)=0)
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
    (S : (ℕ → X) → (j : Fin n) → H j →L[ℝ] H j) (Z : (ℕ → X) → K → ℝ) (G : (ℕ → ℝ) → K → ℝ)
    (hSt : ∀ j, TendstoInMeasure (Measure.infinitePi fun _ : ℕ => μ) (fun N e => ∑ b∈range N,ξ (e b) • L j b) atTop (fun e => S e j))
    (hZt : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => μ) (fun N e j => ∑ b∈range N,A j b*ξ (e b)) atTop Z)
    (hGt : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
      (fun N z j => ∑ b∈range N,(Real.sqrt (∫ x, ξ x^2 ∂μ)*A j b)*z b) atTop G)
    (B : (j : Fin n) → H j →L[ℝ] H j) (hB : ∀ j,‖B j‖≤1)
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
  classical
  dsimp only
  let V' := fun j => (V j).map (responseEmbed H j).toLinearMap
  let x' := fun j => responseEmbed H j (x j)
  let L' := fun j b => responseOpEmbed H j (L j b)
  let S' := fun e j => responseOpEmbed H j (S e j)
  have hL' : ∀ j b c z, L' j b (L' j c z)=0 :=
    fun j b c => responseOpEmbed_mul_zero H j (L j b) (L j c) (hL j b c)
  have hb' : ∀ j b, ‖L' j b‖≤C := fun j b =>
    (norm_responseOpEmbed_le H j (L j b)).trans (hbound j b)
  have hs' : ∀ j (s : Finset ℕ) (z : ResponseDirectSum H),
      ∑ b∈s,(‖L' j b z‖^2+‖ContinuousLinearMap.adjoint (L' j b) z‖^2)≤D*‖z‖^2 :=
    fun j s z => sum_sq_responseOpEmbed_le H s j (L j) hD (hsum j s) z
  have hc' : ∀ j k,Tendsto (fun N => ∑ b∈range N,A k b • L' j b) atTop (𝓝 0) :=
    fun j k => tendsto_responseOpEmbed_sum_zero H j (L j) (A k) (hcancel j k)
  let : MeasurableSpace (ResponseDirectSum H →L[ℝ] ResponseDirectSum H) := borel _
  let : BorelSpace (ResponseDirectSum H →L[ℝ] ResponseDirectSum H) := ⟨rfl⟩
  have ht' : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => μ)
      (fun N e j => ∑ b∈range N,ξ (e b) • L' j b) atTop S' := by
    apply tendstoInMeasure_pi
    intro j
    let : MeasurableSpace (H j →L[ℝ] H j) := borel _
    let : BorelSpace (H j →L[ℝ] H j) := ⟨rfl⟩
    have hf (N : ℕ) : AEStronglyMeasurable (fun e : ℕ → X => ∑ b∈range N,ξ (e b) • L j b)
        (Measure.infinitePi fun _ : ℕ => μ) :=
      (Finset.measurable_sum _ fun b _ => (hξ.measurable.comp (measurable_pi_apply b)).smul measurable_const).aestronglyMeasurable
    have h := tendstoInMeasure_continuous_comp hf (hSt j) (responseOpEmbedCLM H j)
      (responseOpEmbedCLM H j).continuous
    apply h.congr
    · intro N
      filter_upwards [] with e
      exact responseOpEmbed_sum H (range N) j (L j) (fun b => ξ (e b))
    · rfl

  let B' := fun j => responseOpEmbed H j (B j)
  have hB' : ∀ j, ‖B' j‖ ≤ 1 := fun j => (norm_responseOpEmbed_le H j (B j)).trans (hB j)
  have hsym' : ∀ j z w, ⟪B' j z,w⟫=⟪z,B' j w⟫ := fun j => symm_responseOpEmbed H j (B j) (hsym j)
  have h := abs_countable_quadratic_response_rate_of_limits μ hn ξ hξ hb hmean hthird V' x' L' hL'
    A p m hm hp hcoeff hC hD hQ hQ' hη hb' hs' hc'
    (fun N j => by simpa only [V',x',L',partialStreamEnergy_responseEmbed] using hmom N j)
    (fun N j => by simpa only [V',x',L',partialStreamEnergy_responseEmbed] using hmom' N j)
    hA hAs hA₂ S' Z G ht' hZt hGt B' hB' hsym' R₀ A₀ hR₀ hA₀ hηR
  simpa only [V',x',L',S',B',transformedMinimizer_responseEmbed,quadratic_responseEmbed] using h

theorem abs_countable_polarised_energy_comparison_of_limits_dependent {n : ℕ} (hn : 1≤n)
    (H : Fin n → Type*) [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
    [∀ j, FiniteDimensional ℝ (H j)] [∀ j, CompleteSpace (H j)]
    (ξ : X → ℝ) (hξ : Continuous ξ) (hb : ∀ x, |ξ x|≤1)
    (hmean : ∫ x, ξ x ∂μ=0) (hthird : ∫ x, ξ x^3 ∂μ=0)
    (V : (j : Fin n) → Submodule ℝ (H j)) (x y : (j : Fin n) → H j)
    (L : (j : Fin n) → ℕ → H j →L[ℝ] H j) (hL : ∀ j b c z,L j b (L j c z)=0)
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
    (S : (ℕ → X) → (j : Fin n) → H j →L[ℝ] H j) (Z : (ℕ → X) → K → ℝ) (G : (ℕ → ℝ) → K → ℝ)
    (hSt : ∀ j, TendstoInMeasure (Measure.infinitePi fun _ : ℕ => μ) (fun N e => ∑ b∈range N,ξ (e b) • L j b) atTop (fun e => S e j))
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
  let V' := fun j => (V j).map (responseEmbed H j).toLinearMap
  let x' := fun j => responseEmbed H j (x j)
  let L' := fun j b => responseOpEmbed H j (L j b)
  let S' := fun e j => responseOpEmbed H j (S e j)
  have hL' : ∀ j b c z, L' j b (L' j c z)=0 :=
    fun j b c => responseOpEmbed_mul_zero H j (L j b) (L j c) (hL j b c)
  have hb' : ∀ j b, ‖L' j b‖≤C := fun j b =>
    (norm_responseOpEmbed_le H j (L j b)).trans (hbound j b)
  have hs' : ∀ j (s : Finset ℕ) (z : ResponseDirectSum H),
      ∑ b∈s,(‖L' j b z‖^2+‖ContinuousLinearMap.adjoint (L' j b) z‖^2)≤D*‖z‖^2 :=
    fun j s z => sum_sq_responseOpEmbed_le H s j (L j) hD (hsum j s) z
  have hc' : ∀ j k,Tendsto (fun N => ∑ b∈range N,A k b • L' j b) atTop (𝓝 0) :=
    fun j k => tendsto_responseOpEmbed_sum_zero H j (L j) (A k) (hcancel j k)
  let : MeasurableSpace (ResponseDirectSum H →L[ℝ] ResponseDirectSum H) := borel _
  let : BorelSpace (ResponseDirectSum H →L[ℝ] ResponseDirectSum H) := ⟨rfl⟩
  have ht' : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => μ)
      (fun N e j => ∑ b∈range N,ξ (e b) • L' j b) atTop S' := by
    apply tendstoInMeasure_pi
    intro j
    let : MeasurableSpace (H j →L[ℝ] H j) := borel _
    let : BorelSpace (H j →L[ℝ] H j) := ⟨rfl⟩
    have hf (N : ℕ) : AEStronglyMeasurable (fun e : ℕ → X => ∑ b∈range N,ξ (e b) • L j b)
        (Measure.infinitePi fun _ : ℕ => μ) :=
      (Finset.measurable_sum _ fun b _ => (hξ.measurable.comp (measurable_pi_apply b)).smul measurable_const).aestronglyMeasurable
    have h := tendstoInMeasure_continuous_comp hf (hSt j) (responseOpEmbedCLM H j)
      (responseOpEmbedCLM H j).continuous
    apply h.congr
    · intro N
      filter_upwards [] with e
      exact responseOpEmbed_sum H (range N) j (L j) (fun b => ξ (e b))
    · rfl

  let y' := fun j => responseEmbed H j (y j)
  have hxy (j : Fin n) (b : Bool) : (1/2:ℝ) • (if b then x' j+y' j else x' j-y' j) =
      responseEmbed H j ((1/2:ℝ) • (if b then x j+y j else x j-y j)) := by
    cases b <;> simp only [Bool.false_eq_true, if_false, if_true, x', y', map_add, map_sub, map_smul]
  have h := abs_countable_polarised_energy_comparison_of_limits μ hn ξ hξ hb hmean hthird V' x' y' L' hL'
    A p m hm hp hcoeff hC hD hQ hQ' hη hb' hs' hc'
    (fun N j b => by simpa only [hxy,V',L',partialStreamEnergy_responseEmbed] using hmom N j b)
    (fun N j b => by simpa only [hxy,V',L',partialStreamEnergy_responseEmbed] using hmom' N j b)
    hA hAs hA₂ S' Z G ht' hZt hGt
  simpa only [V',x',y',L',S',transformedMinimizer_responseEmbed,inner_responseEmbed_responseEmbed] using h

end OrientedLines.Analysis

open scoped RealInnerProductSpace Topology
open Finset Filter MeasureTheory
namespace OrientedLines.Analysis
variable {J : Type*} [Fintype J] [DecidableEq J] (H : J → Type*)
    [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
    [∀ j, FiniteDimensional ℝ (H j)]

noncomputable def responseBlockOp (A : (j : J) → H j →L[ℝ] H j) :
    ResponseDirectSum H →L[ℝ] ResponseDirectSum H := ∑ j,responseOpEmbed H j (A j)

@[simp] theorem responseBlockOp_apply (A : (j : J) → H j →L[ℝ] H j) (z : ResponseDirectSum H) (j : J) :
    responseBlockOp H A z j = A j (z j) := by
  classical
  rw [responseBlockOp,_root_.sum_apply]
  change (∑ k,responseEmbed H k (A k (z k))) j = _
  change (PiLp.proj (𝕜 := ℝ) 2 H j) (∑ k,responseEmbed H k (A k (z k))) = _
  rw [map_sum]
  change ∑ k,(responseEmbed H k (A k (z k))) j = _
  rw [Finset.sum_eq_single j]
  · simp
  · intro k _ hk
    simp [PiLp.single_eq_of_ne 2 (Ne.symm hk)]
  · simp

omit [DecidableEq J] [∀ j, FiniteDimensional ℝ (H j)] in
theorem norm_sq_responseDirectSum (z : ResponseDirectSum H) : ‖z‖^2=∑ j,‖z j‖^2 := by
  rw [← real_inner_self_eq_norm_sq,PiLp.inner_apply]
  simp only [real_inner_self_eq_norm_sq]

theorem responseBlockOp_adjoint (A : (j : J) → H j →L[ℝ] H j) :
    ContinuousLinearMap.adjoint (responseBlockOp H A) =
      responseBlockOp H (fun j => ContinuousLinearMap.adjoint (A j)) := by
  ext z : 1
  apply ext_inner_left ℝ
  intro w
  rw [ContinuousLinearMap.adjoint_inner_right,PiLp.inner_apply,PiLp.inner_apply]
  simp only [responseBlockOp_apply,ContinuousLinearMap.adjoint_inner_right]

theorem norm_responseBlockOp_le (A : (j : J) → H j →L[ℝ] H j) {C : ℝ} (hC : 0≤C)
    (h : ∀ j, ‖A j‖≤C) : ‖responseBlockOp H A‖≤C := by
  apply (responseBlockOp H A).opNorm_le_bound hC
  intro z
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).mp
  rw [norm_sq_responseDirectSum,mul_pow,norm_sq_responseDirectSum,Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [responseBlockOp_apply,← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) ((A j).le_opNorm (z j) |>.trans
    (mul_le_mul_of_nonneg_right (h j) (norm_nonneg _))) 2

theorem sum_sq_responseBlockOp_le {I : Type*} (s : Finset I)
    (L : (j : J) → I → H j →L[ℝ] H j) {D : ℝ}
    (h : ∀ j (z : H j), ∑ b∈s,(‖L j b z‖^2+‖ContinuousLinearMap.adjoint (L j b) z‖^2)≤D*‖z‖^2)
    (z : ResponseDirectSum H) :
    ∑ b∈s,(‖responseBlockOp H (fun j => L j b) z‖^2+
        ‖ContinuousLinearMap.adjoint (responseBlockOp H (fun j => L j b)) z‖^2)≤D*‖z‖^2 := by
  simp_rw [responseBlockOp_adjoint,norm_sq_responseDirectSum,responseBlockOp_apply,← Finset.sum_add_distrib]
  rw [Finset.sum_comm,Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => h j (z j)

theorem responseBlockOp_mul_zero (A B : (j : J) → H j →L[ℝ] H j)
    (h : ∀ j z,A j (B j z)=0) (z : ResponseDirectSum H) :
    responseBlockOp H A (responseBlockOp H B z)=0 := by
  ext j
  simp only [responseBlockOp_apply,h,PiLp.zero_apply]

theorem responseBlockOp_sum {I : Type*} (s : Finset I) (L : (j : J) → I → H j →L[ℝ] H j)
    (a : I → ℝ) :
    responseBlockOp H (fun j => ∑ b∈s,a b • L j b) =
      ∑ b∈s,a b • responseBlockOp H (fun j => L j b) := by
  ext z j
  change responseBlockOp H (fun j => ∑ b∈s,a b • L j b) z j = (∑ b∈s,a b • responseBlockOp H (fun j => L j b)) z j
  rw [responseBlockOp_apply]
  simp only [_root_.sum_apply]
  change (∑ b∈s,(a b • L j b) (z j)) = (PiLp.proj (𝕜 := ℝ) 2 H j) (∑ b∈s,(a b • responseBlockOp H (fun j => L j b)) z)
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro b _
  simp only [_root_.smul_apply,map_smul]
  change a b • L j b (z j) = a b • responseBlockOp H (fun j => L j b) z j
  rw [responseBlockOp_apply]

theorem tendsto_responseBlockOp_sum_zero (L : (j : J) → ℕ → H j →L[ℝ] H j) (a : ℕ → ℝ)
    (h : ∀ j,Tendsto (fun N => ∑ b∈range N,a b • L j b) atTop (𝓝 0)) :
    Tendsto (fun N => ∑ b∈range N,a b • responseBlockOp H (fun j => L j b)) atTop (𝓝 0) := by
  have hh := tendsto_finsetSum (Finset.univ : Finset J) fun j _ =>
    (tendsto_responseOpEmbed_sum_zero H j (L j) a (h j))
  simp only [Finset.sum_const_zero] at hh
  apply hh.congr
  intro n
  unfold responseBlockOp
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  rw [Finset.smul_sum]

/-- The variation space for a family of independent cell minimizations. -/
noncomputable def responseBlockVariations (V : (j : J) → Submodule ℝ (H j)) :
    Submodule ℝ (ResponseDirectSum H) where
  carrier := {z | ∀ j, z j ∈ V j}
  zero_mem' := fun j => (V j).zero_mem
  add_mem' := fun hx hy j => (V j).add_mem (hx j) (hy j)
  smul_mem' := fun c _ hx j => (V j).smul_mem c (hx j)

theorem transformedMinimizer_responseBlock (V : (j : J) → Submodule ℝ (H j))
    (x : ResponseDirectSum H) (A : (j : J) → H j →L[ℝ] H j) (j : J) :
    transformedMinimizer (responseBlockVariations H V) x (1+responseBlockOp H A) j =
      transformedMinimizer (V j) (x j) (1+A j) := by
  classical
  let T := 1+responseBlockOp H A
  let Tj := fun j => 1 + A j
  let y := fun j => transformedMinimizer (V j) (x j) (Tj j)
  let Y := transformedMinimizer (responseBlockVariations H V) x T
  have hT (z : ResponseDirectSum H) (j : J) : T z j = Tj j (z j) := by
    simp [T,Tj]
  obtain ⟨v,hv⟩ := transformedMinimizer_mem_affine (responseBlockVariations H V) x T
  have hY (k : J) : Y k = Tj k (x k + (v:ResponseDirectSum H) k) := by
    change (transformedMinimizer (responseBlockVariations H V) x T) k = _
    rw [hv,hT]
    rfl
  obtain ⟨w,hw⟩ := transformedMinimizer_mem_affine (V j) (x j) (Tj j)
  have hd : Y j-y j ∈ transformedVariation (V j) (Tj j) := by
    change Y j - transformedMinimizer _ _ _ ∈ _
    rw [hY,hw,← map_sub]
    refine ⟨(v:ResponseDirectSum H) j-w, (V j).sub_mem (v.property j) w.property,?_⟩
    apply congrArg (Tj j)
    abel
  have hYo (u : transformedVariation (V j) (Tj j)) : ⟪Y j,(u:H j)⟫=0 := by
    obtain ⟨a,ha,he⟩ := u.property
    have hja : responseEmbed H j a ∈ responseBlockVariations H V := by
      intro k
      by_cases hk : k=j
      · subst k; simpa using ha
      · simp [PiLp.single_eq_of_ne 2 hk]
    have hm : responseEmbed H j (u:H j) ∈ transformedVariation (responseBlockVariations H V) T := by
      refine ⟨responseEmbed H j a,hja,?_⟩
      ext k
      change T (responseEmbed H j a) k = responseEmbed H j (u:H j) k
      rw [hT]
      by_cases hk : k=j
      · subst k; simpa using he
      · simp [PiLp.single_eq_of_ne 2 hk]
    have hor := transformedMinimizer_orthogonal (responseBlockVariations H V) x T
      ⟨responseEmbed H j (u:H j),hm⟩
    change ⟪Y,responseEmbed H j (u:H j)⟫=0 at hor
    rw [real_inner_comm,inner_responseEmbed,real_inner_comm] at hor
    exact hor
  have hzero : ⟪Y j-y j,Y j-y j⟫=0 := by
    rw [inner_sub_left,hYo ⟨_,hd⟩,transformedMinimizer_orthogonal (V j) (x j) (Tj j) ⟨_,hd⟩,sub_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hzero)


theorem partialStreamEnergy_responseBlock (V : (j : J) → Submodule ℝ (H j))
    (x : ResponseDirectSum H) (L : (j : J) → ℕ → H j →L[ℝ] H j)
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] (ξ : X → ℝ) (N : ℕ) (ω : ℕ → X) :
    partialStreamEnergy (responseBlockVariations H V) x
      (fun b => responseBlockOp H (fun j => L j b)) ξ N ω =
      ∑ j, partialStreamEnergy (V j) (x j) (L j) ξ N ω := by
  simp only [partialStreamEnergy_eq, ← responseBlockOp_sum]
  rw [norm_sq_responseDirectSum]
  simp only [transformedMinimizer_responseBlock]

end OrientedLines.Analysis

open MeasureTheory Filter Finset
open scoped Topology ENNReal
namespace OrientedLines.Analysis
variable {J Ω : Type*} [Fintype J] [DecidableEq J] (H : J → Type*)
    [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]
    [∀ j, FiniteDimensional ℝ (H j)] [MeasurableSpace Ω] {μ : Measure Ω}


theorem responseBlockOp_sub (A B : (j : J) → H j →L[ℝ] H j) :
    responseBlockOp H A - responseBlockOp H B = responseBlockOp H (fun j => A j - B j) := by
  ext z j
  change (responseBlockOp H A z - responseBlockOp H B z) j = _
  simp only [PiLp.sub_apply,responseBlockOp_apply,_root_.sub_apply]

theorem tendstoInMeasure_responseBlock
    (F : (j : J) → ℕ → Ω → H j →L[ℝ] H j)
    (G : (j : J) → Ω → H j →L[ℝ] H j)
    (ht : ∀ j, TendstoInMeasure μ (F j) atTop (G j)) :
    TendstoInMeasure μ (fun n ω => responseBlockOp H (fun j => F j n ω)) atTop
      (fun ω => responseBlockOp H (fun j => G j ω)) := by
  rw [tendstoInMeasure_iff_norm]
  intro ε hε
  have hh (j : J) := (tendstoInMeasure_iff_norm.mp (ht j)) (ε/2) (by linarith)
  let S := fun n j => {ω : Ω | ε/2≤‖F j n ω-G j ω‖}
  have hsub (n : ℕ) : {ω : Ω | ε≤‖responseBlockOp H (fun j => F j n ω)-
        responseBlockOp H (fun j => G j ω)‖} ⊆ ⋃ j, S n j := by
    intro ω hω
    by_contra hn
    have hc (j : J) : ‖F j n ω-G j ω‖≤ε/2 := by
      apply le_of_lt
      apply lt_of_not_ge
      intro hj
      exact hn (Set.mem_iUnion.mpr ⟨j,hj⟩)
    have hz := norm_responseBlockOp_le H (fun j => F j n ω-G j ω) (by linarith : 0≤ε/2) hc
    change ε≤‖responseBlockOp H (fun j => F j n ω)-responseBlockOp H (fun j => G j ω)‖ at hω
    rw [responseBlockOp_sub] at hω
    linarith
  have hb (n : ℕ) : μ {ω : Ω | ε≤‖responseBlockOp H (fun j => F j n ω)-
        responseBlockOp H (fun j => G j ω)‖} ≤ ∑ j, μ (S n j) := by
    refine (measure_mono (hsub n)).trans ?_
    simpa [tsum_fintype] using measure_iUnion_le (μ:=μ) (S n)
  have ht' : Tendsto (fun n => ∑ j, μ (S n j)) atTop (𝓝 (∑ _j : J,(0:ℝ≥0∞))) :=
    tendsto_finsetSum _ (fun j _ => hh j)
  simp only [Finset.sum_const_zero] at ht'
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht' (fun _ => zero_le) hb

end OrientedLines.Analysis
