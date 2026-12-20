module

public import OrientedLines.Analysis.StreamSmoothness
public import OrientedLines.Analysis.VarianceCoarseMoments
public import Mathlib.Topology.Algebra.MvPolynomial

/-! # Actual affine minimum comparison for bounded independent variables -/

@[expose] public section

namespace OrientedLines.Analysis
open MeasureTheory Finset
variable {H B X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
variable [Fintype B] [DecidableEq B]
variable [TopologicalSpace X] [SecondCountableTopology X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]

theorem integral_streamProductBound_sq_le {n : ℕ} (hn : 1 ≤ n)
    (ξ : X → ℝ) (hξ : Continuous ξ)
    (V : Fin n → Submodule ℝ H) (x : Fin n → H)
    (L : Fin n → B → H →L[ℝ] H) (hL : ∀ j b c z, L j b (L j c z)=0)
    {C D Q : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (_hQ : 0 ≤ Q)
    (hmom : ∀ j, ∫ e : B → X, (streamEnergy (V j) (x j) (L j) (ξ ∘ e))^(2*n) ∂(Measure.pi fun _ : B => μ) ≤ Q) :
    let E := fun e : B → X => 1+∑ j, streamEnergy (V j) (x j) (L j) (ξ ∘ e)
    let k := 8*(1+(1+2*C)^2+2596*(1+2*C)^16*D+(2*1298^2)*(1+2*C)^34*D)
    ∫ e, (streamProductBound C D (E e) n)^2 ∂(Measure.pi fun _ : B => μ) ≤
      k^(2*n)*(n+1:ℝ)^(2*n-1)*(1+n*Q) := by
  dsimp only
  let ν := Measure.pi fun _ : B => μ
  let E := fun e : B → X => 1+∑ j, streamEnergy (V j) (x j) (L j) (ξ ∘ e)
  let k : ℝ := 8*(1+(1+2*C)^2+2596*(1+2*C)^16*D+(2*1298^2)*(1+2*C)^34*D)
  let f := fun j (e : B → X) => (streamEnergy (V j) (x j) (L j) (ξ ∘ e))^(2*n)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have harray := continuous_iid_array (B:=B) ξ hξ
  have hcont (j : Fin n) : Continuous (fun e : B → X => streamEnergy (V j) (x j) (L j) (ξ ∘ e)) :=
    (contDiff_streamEnergy (V j) (x j) (L j) (hL j)).continuous.comp harray
  have hf (j : Fin n) : Continuous (f j) := (hcont j).pow _
  have hfI (j : Fin n) : Integrable (f j) ν := integrable_continuous_iid μ _ (hf j)
  have hE : Continuous E := continuous_const.add (continuous_finset_sum _ fun j _ => hcont j)
  have he (e : B → X) : (streamProductBound C D (E e) n)^2 = k^(2*n)*(E e)^(2*n) := by
    unfold streamProductBound
    rw [← pow_mul,show n*2=2*n by omega]
    rw [show 8*((1+(1+2*C)^2+2596*(1+2*C)^16*D+(2*1298^2)*(1+2*C)^34*D)*E e) = k*E e by dsimp [k]; ring,mul_pow]
  change (∫ e, (streamProductBound C D (E e) n)^2 ∂ν) ≤ k^(2*n)*(n+1:ℝ)^(2*n-1)*(1+n*Q)
  simp_rw [he]
  rw [integral_const_mul,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hk _)
  have hpt (e : B → X) : (E e)^(2*n) ≤ (n+1:ℝ)^(2*n-1)*(1+∑ j, f j e) := by
    simpa [E,f,streamEnergy] using add_sum_pow_le (by omega : 1≤2*n) 1
      (fun j : Fin n => streamEnergy (V j) (x j) (L j) (ξ ∘ e)) (by norm_num)
      (fun j => sq_nonneg _)
  refine (integral_mono (integrable_continuous_iid μ _ (hE.pow _))
    (integrable_continuous_iid μ _ (continuous_const.mul (continuous_const.add
      (continuous_finset_sum _ fun j _ => hf j)))) hpt).trans ?_
  change (∫ e, (n+1:ℝ)^(2*n-1)*(1+∑ j, f j e) ∂ν)≤_
  rw [integral_const_mul,integral_add (integrable_const _) (integrable_finsetSum _ fun j _ => hfI j),
    integral_finsetSum _ (fun j _ => hfI j)]
  simp only [integral_const,probReal_univ,smul_eq_mul,one_mul]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hsum := Finset.sum_le_sum (s:=univ) fun j _ => hmom j
  simpa [Finset.sum_const,nsmul_eq_mul, f] using add_le_add_right hsum 1
end OrientedLines.Analysis

namespace OrientedLines.Analysis
open Finset Set MvPolynomial MeasureTheory
variable {H B K X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
variable [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K]
variable [TopologicalSpace X] [SecondCountableTopology X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]
set_option maxHeartbeats 2000000
theorem abs_variance_streamEnergyProduct_comparison_residual {n : ℕ} (hn : 1≤n)
    (ξ : X → ℝ) (hξ : Continuous ξ) (hb : ∀ x, |ξ x|≤1)
    (hmean : ∫ x, ξ x ∂μ=0) (hthird : ∫ x, ξ x^3 ∂μ=0)
    (V : Fin n → Submodule ℝ H) (x : Fin n → H)
    (L : Fin n → B → H →L[ℝ] H) (hL : ∀ j b c z, L j b (L j c z)=0)
    (A : K → B → ℝ) (p : MvPolynomial K ℝ) (m : ℕ) (hm : 1≤m)
    (hp : p.totalDegree≤m) (hcoeff : ∑ d∈p.support, |p.coeff d| ≤ 1)
    {C D Q η r : ℝ} (hC : 0≤C) (hD : 0≤D) (hQ : 0≤Q) (hη : 0≤η) (hr : 0≤r)
    (hbound : ∀ j b, ‖L j b‖≤C)
    (hsum : ∀ j y, ∑ b, (‖L j b y‖^2+‖ContinuousLinearMap.adjoint (L j b) y‖^2) ≤ D*‖y‖^2)
    (hcancel : ∀ j k, ‖∑ b, A k b • L j b‖ ≤ r)
    (hmom : ∀ j, (∫ e : B → X, (streamEnergy (V j) (x j) (L j) (ξ ∘ e))^(2*n) ∂(Measure.pi fun _ : B => μ)) ≤ Q)
    (hA : ∀ k b, |A k b|≤η) (hA₂ : ∀ k, ∑ b, (A k b)^2≤1) :
    let W : ℝ := Fintype.card K
    let k := 8*(1+(1+2*C)^2+2596*(1+2*C)^16*D+(2*1298^2)*(1+2*C)^34*D)
    let M := k^(2*n)*(n+1:ℝ)^(2*n-1)*(1+n*Q)
    let N := (m:ℝ)^4*((W+1)^(m-1)*(1+W*(2*Real.exp (1/2)*(m.factorial:ℝ))))*
      Real.sqrt ((W+1)^(2*m-1)*((1+2*η)^(2*m)+W*(2*Real.exp (1/2)*((2*m:ℕ).factorial:ℝ)))) * Real.sqrt M
    let F := streamEnergyProduct (List.finRange n) V x L
    |(∫ e : B → X, F (ξ ∘ e)*eval (coarseForms A (ξ ∘ e)) p ∂(Measure.pi fun _ : B => μ)) -
      (∫ e : B → X, F (ξ ∘ e) ∂(Measure.pi fun _ : B => μ)) *
        (∫ z, eval (fun j => ∑ b, (Real.sqrt (∫ x, ξ x^2 ∂μ)*A j b)*z b) p ∂standardGaussianLaw B)| ≤
      (2/3)*(W*η*N+3*(W*η)^2*N+3*(W*η)^2*W*N+(W*η)^2*W^2*N)+W*(2*n*r)*N := by
  classical
  dsimp only
  let W : ℝ := Fintype.card K
  let js := List.finRange n
  let F := streamEnergyProduct js V x L
  let F₁ := fun b ξ => streamEnergyProductPartial js V x L 1 b ξ
  let F₂ := fun b ξ => streamEnergyProductPartial js V x L 2 b ξ
  let F₃ := fun b ξ => streamEnergyProductPartial js V x L 3 b ξ
  let E := fun e : B → X => 1+∑ j, streamEnergy (V j) (x j) (L j) (ξ ∘ e)
  let g := fun e => streamProductBound C D (E e) n
  have hE (e : B → X) : 0 ≤ E e := by dsimp [E,streamEnergy]; positivity
  have hg (e : B → X) : 0 ≤ g e := streamProductBound_nonneg hC hD (hE e) n
  have hmajor (e : B → X) (j : Fin n) : streamEnergy (V j) (x j) (L j) (ξ ∘ e) ≤ E e := by
    have ht := Finset.single_le_sum (f:=fun j => streamEnergy (V j) (x j) (L j) (ξ ∘ e))
      (fun _ _ => sq_nonneg _) (mem_univ j)
    dsimp [E]
    linarith
  have hsum' (e : B → X) (s : B → ℝ) (hs : ∀ b, |s b|≤2) :
      DerivativeSumBound univ (fun b r => streamEnergyProductPartial js V x L r b
        (Function.update (ξ ∘ e) b (ξ (e b)+s b))) (g e) := by
    simpa [js,g] using streamEnergyProduct_derivativeSumBound js V x L hL (ξ ∘ e)
      hC hD (hE e) (fun j _ => hmajor e j) (fun j _ => hbound j) (fun j _ => hsum j) s hs
  let d₁ := fun (e : B → X) b => Real.sqrt (sSup ((fun t => |streamEnergyProductPartial js V x L 1 b (Function.update (ξ ∘ e) b (ξ (e b)+t))|^2) '' Set.Icc (-2:ℝ) 2))
  let d₂ := fun (e : B → X) b => sSup ((fun t => |streamEnergyProductPartial js V x L 2 b (Function.update (ξ ∘ e) b (ξ (e b)+t))|) '' Set.Icc (-2:ℝ) 2)
  let d₃ := fun (e : B → X) b => sSup ((fun t => |streamEnergyProductPartial js V x L 3 b (Function.update (ξ ∘ e) b (ξ (e b)+t))|) '' Set.Icc (-2:ℝ) 2)
  have henv (e : B → X) := derivative_envelopes_spec (fun b r t => streamEnergyProductPartial js V x L r b (Function.update (ξ ∘ e) b (ξ (e b)+t))) (hg e) (hsum' e)
  have harray := continuous_iid_array (B:=B) ξ hξ
  have hd₁c (b : B) : Continuous (fun e => d₁ e b) :=
    (continuous_streamDerivativeEnvelope_one js V x L hL b).comp harray
  have hd₂c (b : B) : Continuous (fun e => d₂ e b) :=
    (continuous_streamDerivativeEnvelope js V x L hL b 2).comp harray
  have hd₃c (b : B) : Continuous (fun e => d₃ e b) :=
    (continuous_streamDerivativeEnvelope js V x L hL b 3).comp harray
  have hEc : Continuous E := continuous_const.add (continuous_finset_sum _ fun j _ =>
    (contDiff_streamEnergy (V j) (x j) (L j) (hL j)).continuous.comp harray)
  have hgc : Continuous g := by
    unfold g streamProductBound
    exact (continuous_const.mul (continuous_const.mul hEc)).pow _
  have hshift (e : B → X) (b : B) (s : ℝ) (hs : s∈Icc (-1:ℝ) 1) :
      |s-ξ (e b)|≤2 := by
    have hsign : |ξ (e b)|≤1 := hb _
    have habs := abs_le.mpr hs
    exact (abs_sub_le s 0 (ξ (e b))).trans (by rw [sub_zero,zero_sub,abs_neg]; linarith)
  have hre (e : B → X) (b : B) (s : ℝ) : ξ (e b)+(s-ξ (e b))=s := by ring
  let T := fun e : B → X => 1+2*η+∑ j, |coarseForms A (ξ ∘ e) j|
  let c := (m:ℝ)^4*((W+1)^(m-1)*(1+W*(2*Real.exp (1/2)*(m.factorial:ℝ))))
  let Hc := fun e => c*T e^m
  let k := 8*(1+(1+2*C)^2+2596*(1+2*C)^16*D+(2*1298^2)*(1+2*C)^34*D)
  let M := k^(2*n)*(n+1:ℝ)^(2*n-1)*(1+n*Q)
  let N := c*Real.sqrt ((W+1)^(2*m-1)*((1+2*η)^(2*m)+W*(2*Real.exp (1/2)*((2*m:ℕ).factorial:ℝ)))) * Real.sqrt M
  have hc : 0≤c := by dsimp [c,W]; positivity
  have hH (e : B → X) : 0 ≤ Hc e := by dsimp [Hc,T]; positivity
  have hHc : Continuous Hc := continuous_const.mul ((continuous_coarse_envelope ξ hξ A η).pow m)
  have hmom' : (∫ e : B → X, (g e)^2 ∂(Measure.pi fun _ : B => μ)) ≤ M :=
    integral_streamProductBound_sq_le μ hn ξ hξ V x L hL hC hD hQ hmom
  have hcross : (∫ e : B → X, Hc e*g e ∂(Measure.pi fun _ : B => μ)) ≤ N := by
    have hh := integral_coarse_envelope_mul_le μ ξ hξ hb hmean A η hη hA₂ m hm g hgc hg
    change (∫ e : B → X, c*T e^m*g e ∂(Measure.pi fun _ : B => μ)) ≤ N
    simp_rw [mul_assoc c]
    rw [integral_const_mul]
    have hle := hh.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmom') (Real.sqrt_nonneg _))
    have hle' := mul_le_mul_of_nonneg_left hle hc
    simpa only [N,mul_assoc] using hle'
  change |(∫ e : B → X, F (ξ ∘ e)*eval (coarseForms A (ξ ∘ e)) p ∂(Measure.pi fun _ : B => μ)) -
      (∫ e : B → X, F (ξ ∘ e) ∂(Measure.pi fun _ : B => μ)) *
        (∫ z, eval (fun j => ∑ b, (Real.sqrt (∫ x, ξ x^2 ∂μ)*A j b)*z b) p ∂standardGaussianLaw B)| ≤
      (2/3)*(W*η*N+3*(W*η)^2*N+3*(W*η)^2*W*N+(W*η)^2*W^2*N)+W*(2*n*r)*N
  apply abs_variance_comparison_of_envelopes μ ξ hξ hb hmean hthird A F F₁ F₂ F₃ p
    (contDiff_streamEnergyProduct js V x L hL).continuous
    (fun b => (contDiff_streamEnergyProductPartial js V x L hL 1 b).continuous)
    Hc g d₁ d₂ d₃ η N (2*n*r) hη (by positivity) hA hA₂ hH hg hHc hgc hd₁c hd₂c hd₃c
    (fun e => (henv e).1) (fun e => (henv e).2.1) (fun e => (henv e).2.2.1)
    (fun e => (henv e).2.2.2.2.2.2.2.1) (fun e => (henv e).2.2.2.2.2.2.2.2.1)
    (fun e => (henv e).2.2.2.2.2.2.2.2.2)
  · intro b ξ s _
    simpa only [streamEnergyProductPartial_zero] using hasDerivAt_streamEnergyProductPartial js V x L hL ξ b s 0 (by decide)
  · exact fun b ξ s _ => hasDerivAt_streamEnergyProductPartial js V x L hL ξ b s 1 (by decide)
  · exact fun b ξ s _ => hasDerivAt_streamEnergyProductPartial js V x L hL ξ b s 2 (by decide)
  · intro e j
    have hh := abs_sum_streamEnergyProductPartial_le js V x L hL (A j) (ξ ∘ e) hr (fun k _ => hcancel k j)
    have hFbound : F (ξ ∘ e) ≤ g e := by
      simpa [F,js,g] using streamEnergyProduct_le_bound js V x L (ξ ∘ e) hC hD (hE e) (fun k _ => hmajor e k)
    refine hh.trans ?_
    rw [show js.length=n by simp [js]]
    exact mul_le_mul_of_nonneg_left hFbound (by positivity)
  · intro e b s hs
    have h := (henv e).2.2.2.1 b (s-ξ (e b)) (hshift e b s hs)
    simpa only [hre,streamEnergyProductPartial_zero] using h
  · intro e b s hs
    simpa only [hre] using (henv e).2.2.2.2.1 b (s-ξ (e b)) (hshift e b s hs)
  · intro e b s hs
    simpa only [hre] using (henv e).2.2.2.2.2.1 b (s-ξ (e b)) (hshift e b s hs)
  · intro e b s hs
    simpa only [hre] using (henv e).2.2.2.2.2.2.1 b (s-ξ (e b)) (hshift e b s hs)
  · intro t ht e b s hs js' hjs'
    let v := ∫ x, ξ x^2 ∂μ
    have hv : 0≤v := integral_nonneg fun _ => sq_nonneg _
    have hv₁ : v≤1 := by
      refine le_trans (integral_mono ((hξ.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (integrable_const 1) fun y => ?_) (by simp)
      nlinarith [sq_abs (ξ y),hb y,abs_nonneg (ξ y)]
    have hh := abs_varianceInterpolatedMoment_foldl_pderiv_update_le A v hv hv₁ η hη hA hA₂ p m hm hp hcoeff
      js' hjs' (ξ ∘ e) (fun b => hb _) b s t hs ⟨ht.1.le,ht.2.le⟩
    exact hh.trans (le_of_eq (by dsimp [Hc,T,c,W]; ring))
  · exact hcross

end OrientedLines.Analysis

namespace OrientedLines.Analysis
open Finset Set MvPolynomial MeasureTheory
variable {H B K X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
variable [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K]
variable [TopologicalSpace X] [SecondCountableTopology X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]
set_option maxHeartbeats 2000000
theorem abs_variance_streamEnergy_monomial_comparison_residual {n : ℕ} (hn : 1≤n)
    (ξ : X → ℝ) (hξ : Continuous ξ) (hb : ∀ x, |ξ x|≤1)
    (hmean : ∫ x, ξ x ∂μ=0) (hthird : ∫ x, ξ x^3 ∂μ=0)
    (V : Fin n → Submodule ℝ H) (x : Fin n → H)
    (L : Fin n → B → H →L[ℝ] H) (hL : ∀ j b c z, L j b (L j c z)=0)
    (A : K → B → ℝ) (d : K →₀ ℕ) (m : ℕ) (hm : 1≤m) (hd : d.sum (fun _ j => j) ≤ m)
    {C D Q η r : ℝ} (hC : 0≤C) (hD : 0≤D) (hQ : 0≤Q) (hη : 0≤η) (hη₁ : η≤1) (hr : 0≤r)
    (hbound : ∀ j b, ‖L j b‖≤C)
    (hsum : ∀ j y, ∑ b, (‖L j b y‖^2+‖ContinuousLinearMap.adjoint (L j b) y‖^2) ≤ D*‖y‖^2)
    (hcancel : ∀ j k, ‖∑ b, A k b • L j b‖ ≤ r)
    (hmom : ∀ j, (∫ e : B → X, (streamEnergy (V j) (x j) (L j) (ξ ∘ e))^(2*n) ∂(Measure.pi fun _ : B => μ)) ≤ Q)
    (hA : ∀ k b, |A k b|≤η) (hA₂ : ∀ k, ∑ b, (A k b)^2≤1) :
    let F := streamEnergyProduct (List.finRange n) V x L
    let p := monomial d (1:ℝ)
    |(∫ e : B → X, F (ξ ∘ e)*eval (coarseForms A (ξ ∘ e)) p ∂(Measure.pi fun _ : B => μ)) -
      (∫ e : B → X, F (ξ ∘ e) ∂(Measure.pi fun _ : B => μ)) *
        (∫ z, eval (fun j => ∑ b, (Real.sqrt (∫ x, ξ x^2 ∂μ)*A j b)*z b) p ∂standardGaussianLaw B)| ≤
      (η*((2/3)*((m:ℝ)+3*m^2+3*m^3+m^4)*affineComparisonMoment m 1 m (streamProductMoment C D Q n)) + (m:ℝ)*(2*n*r)*affineComparisonMoment m 1 m (streamProductMoment C D Q n)) := by
  classical
  dsimp only
  obtain ⟨e,he,hdeg⟩ := exists_monomial_on_support d
  let I := ↥d.support
  let A' : I → B → ℝ := fun k => A k.1
  let p : MvPolynomial I ℝ := monomial e 1
  have hp : p.totalDegree≤m := by
    rw [show p = monomial e 1 by rfl, totalDegree_monomial _ one_ne_zero,hdeg]
    exact hd
  have hcoeff : ∑ d∈p.support, |p.coeff d|≤1 := by
    simp [p,support_monomial,coeff_monomial]
  have hh := abs_variance_streamEnergyProduct_comparison_residual μ hn ξ hξ hb hmean hthird V x L hL A' p m hm hp hcoeff
    hC hD hQ hη hr hbound hsum (fun j k => hcancel j k.1) hmom
    (fun k => hA k.1) (fun k => hA₂ k.1)
  let W : ℝ := Fintype.card I
  have hW : 0≤W := by dsimp [W]; positivity
  have hWm : W≤(m:ℝ) := by
    dsimp [W,I]
    rw [Fintype.card_coe]
    exact_mod_cast (card_support_le_degree d).trans hd
  have herr := affineComparisonMoment_error_le (M:=streamProductMoment C D Q n) hW hWm hη hη₁ m
  have hrename : rename (Subtype.val : I → K) p = monomial d 1 := by
    rw [show p = monomial e 1 by rfl,rename_monomial,he]
  rw [← hrename]
  simp_rw [eval_rename]
  have hNN := affineComparisonMoment_mono (M:=streamProductMoment C D Q n) hW hWm hη hη₁ m
  have hN := affineComparisonMoment_nonneg (M:=streamProductMoment C D Q n) hW hη m
  exact hh.trans (add_le_add herr (by gcongr; exact hNN))

theorem abs_variance_streamEnergy_polynomial_comparison_residual {n : ℕ} (hn : 1≤n)
    (ξ : X → ℝ) (hξ : Continuous ξ) (hb : ∀ x, |ξ x|≤1)
    (hmean : ∫ x, ξ x ∂μ=0) (hthird : ∫ x, ξ x^3 ∂μ=0)
    (V : Fin n → Submodule ℝ H) (x : Fin n → H)
    (L : Fin n → B → H →L[ℝ] H) (hL : ∀ j b c z, L j b (L j c z)=0)
    (A : K → B → ℝ) (p : MvPolynomial K ℝ) (m : ℕ) (hm : 1≤m)
    (hp : p.totalDegree≤m) (hcoeff : ∑ d∈p.support, |p.coeff d|≤1)
    {C D Q η r : ℝ} (hC : 0≤C) (hD : 0≤D) (hQ : 0≤Q) (hη : 0≤η) (hη₁ : η≤1) (hr : 0≤r)
    (hbound : ∀ j b, ‖L j b‖≤C)
    (hsum : ∀ j y, ∑ b, (‖L j b y‖^2+‖ContinuousLinearMap.adjoint (L j b) y‖^2) ≤ D*‖y‖^2)
    (hcancel : ∀ j k, ‖∑ b, A k b • L j b‖ ≤ r)
    (hmom : ∀ j, (∫ e : B → X, (streamEnergy (V j) (x j) (L j) (ξ ∘ e))^(2*n) ∂(Measure.pi fun _ : B => μ)) ≤ Q)
    (hA : ∀ k b, |A k b|≤η) (hA₂ : ∀ k, ∑ b, (A k b)^2≤1) :
    let F := streamEnergyProduct (List.finRange n) V x L
    |(∫ e : B → X, F (ξ ∘ e)*eval (coarseForms A (ξ ∘ e)) p ∂(Measure.pi fun _ : B => μ)) -
      (∫ e : B → X, F (ξ ∘ e) ∂(Measure.pi fun _ : B => μ)) *
        (∫ z, eval (fun j => ∑ b, (Real.sqrt (∫ x, ξ x^2 ∂μ)*A j b)*z b) p ∂standardGaussianLaw B)| ≤
      (η*((2/3)*((m:ℝ)+3*m^2+3*m^3+m^4)*affineComparisonMoment m 1 m (streamProductMoment C D Q n)) + (m:ℝ)*(2*n*r)*affineComparisonMoment m 1 m (streamProductMoment C D Q n)) := by
  classical
  dsimp only
  let F := streamEnergyProduct (List.finRange n) V x L
  let Err := (η*((2/3)*((m:ℝ)+3*m^2+3*m^3+m^4)*affineComparisonMoment m 1 m (streamProductMoment C D Q n)) + (m:ℝ)*(2*n*r)*affineComparisonMoment m 1 m (streamProductMoment C D Q n))
  have herr : 0≤Err := by
    have h := affineComparisonMoment_nonneg (M:=streamProductMoment C D Q n) (by positivity : 0≤(m:ℝ)) (by norm_num : (0:ℝ)≤1) m
    dsimp [Err]; positivity
  let diff := fun q : MvPolynomial K ℝ =>
    (∫ e : B → X, F (ξ ∘ e)*eval (coarseForms A (ξ ∘ e)) q ∂(Measure.pi fun _ : B => μ)) -
      (∫ e : B → X, F (ξ ∘ e) ∂(Measure.pi fun _ : B => μ)) *
        (∫ z, eval (fun j => ∑ b, (Real.sqrt (∫ x, ξ x^2 ∂μ)*A j b)*z b) q ∂standardGaussianLaw B)
  have hmon (d : K →₀ ℕ) (hd : d∈p.support) : |diff (monomial d 1)|≤Err :=
    abs_variance_streamEnergy_monomial_comparison_residual μ hn ξ hξ hb hmean hthird V x L hL A d m hm ((le_totalDegree hd).trans hp)
      hC hD hQ hη hη₁ hr hbound hsum hcancel hmom hA hA₂
  have hint (q : MvPolynomial K ℝ) : Integrable (fun z : B → ℝ =>
      eval (fun j => ∑ b, (Real.sqrt (∫ x, ξ x^2 ∂μ)*A j b)*z b) q) (standardGaussianLaw B) := by
    simpa using integrable_gaussian_affine_poly (fun j b => Real.sqrt (∫ x, ξ x^2 ∂μ)*A j b) (fun _ => 0) q
  have harray := continuous_iid_array (B:=B) ξ hξ
  have hF := (contDiff_streamEnergyProduct (List.finRange n) V x L hL).continuous.comp harray
  have heval (q : MvPolynomial K ℝ) : Continuous (fun e : B → X => eval (coarseForms A (ξ ∘ e)) q) := by
    apply (MvPolynomial.continuous_eval q).comp
    apply continuous_pi
    intro j
    apply continuous_finset_sum
    intro b _
    exact continuous_const.mul (hξ.comp (continuous_apply b))
  have hsumdiff : diff p = ∑ d∈p.support, p.coeff d * diff (monomial d 1) := by
    have he (u : K → ℝ) : eval u p = ∑ d∈p.support, p.coeff d*eval u (monomial d 1) := by
      conv_lhs => rw [p.as_sum]
      rw [eval_sum]
      apply Finset.sum_congr rfl
      intro d _
      simp [eval_monomial]
    unfold diff
    simp_rw [he]
    -- The same expansion is used for every polynomial; restore the monomial terms.
    simp_rw [Finset.mul_sum]
    rw [integral_finsetSum,integral_finsetSum]
    · rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro d _
      simp_rw [← mul_assoc, mul_comm _ (p.coeff d), mul_assoc]
      rw [integral_const_mul,integral_const_mul]
      ring
    · intro d _
      exact (hint (monomial d 1)).const_mul _
    · intro d _
      exact integrable_continuous_iid μ _ (hF.mul (continuous_const.mul (heval (monomial d 1))))
  change |diff p|≤Err
  rw [hsumdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul]
  refine (Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (hmon d hd) (abs_nonneg _)).trans ?_
  rw [← Finset.sum_mul]
  simpa using mul_le_mul_of_nonneg_right hcoeff herr


theorem abs_variance_streamEnergy_polynomial_comparison_linear_residual {n : ℕ} (hn : 1≤n)
    (ξ : X → ℝ) (hξ : Continuous ξ) (hb : ∀ x, |ξ x|≤1)
    (hmean : ∫ x, ξ x ∂μ=0) (hthird : ∫ x, ξ x^3 ∂μ=0)
    (V : Fin n → Submodule ℝ H) (x : Fin n → H)
    (L : Fin n → B → H →L[ℝ] H) (hL : ∀ j b c z, L j b (L j c z)=0)
    (A : K → B → ℝ) (p : MvPolynomial K ℝ) (m : ℕ) (hm : 1≤m)
    (hp : p.totalDegree≤m) (hcoeff : ∑ d∈p.support, |p.coeff d|≤1)
    {C D Q η r : ℝ} (hC : 0≤C) (hD : 0≤D) (hQ : 0≤Q) (hη : 0≤η) (hr : 0≤r)
    (hbound : ∀ j b, ‖L j b‖≤C)
    (hsum : ∀ j y, ∑ b, (‖L j b y‖^2+‖ContinuousLinearMap.adjoint (L j b) y‖^2) ≤ D*‖y‖^2)
    (hcancel : ∀ j k, ‖∑ b, A k b • L j b‖ ≤ r)
    (hmom : ∀ j, (∫ e : B → X, (streamEnergy (V j) (x j) (L j) (ξ ∘ e))^(2*n) ∂(Measure.pi fun _ : B => μ)) ≤ Q)
    (hA : ∀ k b, |A k b|≤η) (hA₂ : ∀ k, ∑ b, (A k b)^2≤1) :
    let F := streamEnergyProduct (List.finRange n) V x L
    |(∫ e : B → X, F (ξ ∘ e)*eval (coarseForms A (ξ ∘ e)) p ∂(Measure.pi fun _ : B => μ)) -
      (∫ e : B → X, F (ξ ∘ e) ∂(Measure.pi fun _ : B => μ)) *
        (∫ z, eval (fun j => ∑ b, (Real.sqrt (∫ x, ξ x^2 ∂μ)*A j b)*z b) p ∂standardGaussianLaw B)| ≤
      (η*((2/3)*((m:ℝ)+3*m^2+3*m^3+m^4)*affineComparisonMoment m 1 m (streamProductMoment C D Q n)) + (m:ℝ)*(2*n*r)*affineComparisonMoment m 1 m (streamProductMoment C D Q n)) := by
  dsimp only
  have hA' (k : K) (b : B) : |A k b|≤min η 1 := by
    apply le_min (hA k b)
    have h := (Finset.single_le_sum (f:=fun c => (A k c)^2) (fun _ _ => sq_nonneg _) (mem_univ b)).trans (hA₂ k)
    nlinarith [sq_abs (A k b),abs_nonneg (A k b)]
  refine (abs_variance_streamEnergy_polynomial_comparison_residual μ hn ξ hξ hb hmean hthird V x L hL A p m hm hp hcoeff
    hC hD hQ (le_min hη (by norm_num)) (min_le_right _ _) hr hbound hsum hcancel hmom hA' hA₂).trans ?_
  apply add_le_add_left
  apply mul_le_mul_of_nonneg_right (min_le_left _ _)
  have h := affineComparisonMoment_nonneg (M:=streamProductMoment C D Q n) (by positivity : 0≤(m:ℝ)) (by norm_num : (0:ℝ)≤1) m
  positivity

end OrientedLines.Analysis
