module

public import OrientedLines.Analysis.VarianceGaussian
public import OrientedLines.Analysis.BoundedProductLaw
public import Mathlib.Analysis.Calculus.ParametricIntegral

/-! # Joint interpolation for bounded iid laws -/

@[expose] public section

set_option maxHeartbeats 2000000
namespace OrientedLines
open MeasureTheory ProbabilityTheory MvPolynomial Finset Set Filter
open scoped Topology
variable {B K X : Type*} [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K]
variable [TopologicalSpace X] [SecondCountableTopology X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]

/-- A continuous function on the compact sample space is integrable. -/
theorem integrable_continuous_iid (f : (B → X) → ℝ) (hf : Continuous f) :
    Integrable f (Measure.pi fun _ : B => μ) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace f)

/-- Continuous interpolation of the joint expectation for a finite iid law. -/
noncomputable def varianceJointMoment (ξ : X → ℝ) (A : K → B → ℝ) (v : ℝ)
    (F : (B → ℝ) → ℝ) (p : MvPolynomial K ℝ) (t : ℝ) : ℝ :=
  ∫ e : B → X, F (ξ ∘ e)*varianceInterpolatedMoment A v (ξ ∘ e) p t ∂(Measure.pi fun _ : B => μ)

theorem continuous_iid_array (ξ : X → ℝ) (hξ : Continuous ξ) :
    Continuous (fun e : B → X => ξ ∘ e) :=
  continuous_pi fun b => hξ.comp (continuous_apply b)

theorem continuous_varianceJointMoment_integrand (ξ : X → ℝ) (hξ : Continuous ξ)
    (A : K → B → ℝ) (v : ℝ) (F : (B → ℝ) → ℝ) (hF : Continuous F) (p : MvPolynomial K ℝ) :
    Continuous (fun q : ℝ × (B → X) => F (ξ ∘ q.2)*varianceInterpolatedMoment A v (ξ ∘ q.2) p q.1) := by
  have h := (continuous_iid_array (B:=B) ξ hξ).comp (continuous_snd : Continuous (Prod.snd : ℝ × (B → X) → B → X))
  have h₁ : Continuous (fun q : ℝ × (B → X) => F (ξ ∘ q.2)) := hF.comp h
  have h₂ : Continuous (fun q : ℝ × (B → X) => (ξ ∘ q.2,q.1)) :=
    h.prodMk (continuous_fst : Continuous (Prod.fst : ℝ × (B → X) → ℝ))
  -- Infer the composition before checking the expected type to avoid unfolding the integral.
  have h₃ := (continuous_varianceInterpolatedMoment A v p).comp h₂
  exact h₁.mul h₃

theorem continuous_varianceJointMoment (ξ : X → ℝ) (hξ : Continuous ξ)
    (A : K → B → ℝ) (v : ℝ) (F : (B → ℝ) → ℝ) (hF : Continuous F) (p : MvPolynomial K ℝ) :
    Continuous (varianceJointMoment μ ξ A v F p) := by
  let G := fun q : ℝ × (B → X) => F (ξ ∘ q.2)*varianceInterpolatedMoment A v (ξ ∘ q.2) p q.1
  have hG := continuous_varianceJointMoment_integrand ξ hξ A v F hF p
  rw [continuous_iff_continuousAt]
  intro t
  have hcompact : IsCompact (Icc (t-1) (t+1) ×ˢ (univ : Set (B → X))) := isCompact_Icc.prod isCompact_univ
  obtain ⟨C,hC⟩ := hcompact.exists_bound_of_continuousOn hG.continuousOn
  change Tendsto (fun u => ∫ e, G (u,e) ∂(Measure.pi fun _ : B => μ)) (𝓝 t)
    (𝓝 (∫ e, G (t,e) ∂(Measure.pi fun _ : B => μ)))
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => C)
  · exact Filter.Eventually.of_forall fun u => (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · filter_upwards [Icc_mem_nhds (show t-1<t by linarith) (show t<t+1 by linarith)] with u hu
    exact Filter.Eventually.of_forall fun e => hC (u,e) ⟨hu,mem_univ _⟩
  · exact integrable_const _
  · exact Filter.Eventually.of_forall fun e => (hG.comp (continuous_id.prodMk continuous_const)).continuousAt

/-- Derivative under the finite iid integral, with domination justified by
compactness away from the two endpoints. -/
theorem hasDerivAt_varianceJointMoment (ξ : X → ℝ) (hξ : Continuous ξ)
    (A : K → B → ℝ) (v : ℝ) (hv : 0≤v) (F : (B → ℝ) → ℝ) (hF : Continuous F)
    (p : MvPolynomial K ℝ) (t : ℝ) (ht : 0<t) (ht' : t<1) :
    HasDerivAt (varianceJointMoment μ ξ A v F p)
      (∫ e : B → X, F (ξ ∘ e)*
        ((1/(2*Real.sqrt t))*(∑ j, coarseForms A (ξ ∘ e) j*varianceInterpolatedMoment A v (ξ ∘ e) (pderiv j p) t) -
        (v/2)*(∑ j, ∑ k, (∑ b, A j b*A k b)*varianceInterpolatedMoment A v (ξ ∘ e) (pderiv k (pderiv j p)) t))
        ∂(Measure.pi fun _ : B => μ)) t := by
  let G := fun q : ℝ × (B → X) => F (ξ ∘ q.2)*varianceInterpolatedMoment A v (ξ ∘ q.2) p q.1
  let D := fun q : ℝ × (B → X) => F (ξ ∘ q.2)*
        ((1/(2*Real.sqrt q.1))*(∑ j, coarseForms A (ξ ∘ q.2) j*varianceInterpolatedMoment A v (ξ ∘ q.2) (pderiv j p) q.1) -
        (v/2)*(∑ j, ∑ k, (∑ b, A j b*A k b)*varianceInterpolatedMoment A v (ξ ∘ q.2) (pderiv k (pderiv j p)) q.1))
  have hG := continuous_varianceJointMoment_integrand ξ hξ A v F hF p
  let s := Icc (t/2) ((t+1)/2)
  have hs : s∈𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hcompact : IsCompact (s ×ˢ (univ : Set (B → X))) := isCompact_Icc.prod isCompact_univ
  have hξ' := (continuous_iid_array (B:=B) ξ hξ).comp (continuous_snd : Continuous (Prod.snd : ℝ × (B → X) → B → X))
  have hV (p : MvPolynomial K ℝ) : Continuous (fun q : ℝ × (B → X) => varianceInterpolatedMoment A v (ξ ∘ q.2) p q.1) := by
    have h := (continuous_varianceInterpolatedMoment A v p).comp
      (hξ'.prodMk (continuous_fst : Continuous (Prod.fst : ℝ × (B → X) → ℝ)))
    exact h
  have hcoarse (j : K) : Continuous (fun q : ℝ × (B → X) => coarseForms A (ξ ∘ q.2) j) := by
    unfold coarseForms
    exact continuous_finsetSum _ fun b _ => continuous_const.mul ((continuous_apply b).comp hξ')
  have hD : ContinuousOn D (s ×ˢ (univ : Set (B → X))) := by
    dsimp only [D]
    apply (hF.comp hξ').continuousOn.mul
    apply ContinuousOn.sub
    · apply ContinuousOn.mul
      · apply continuousOn_const.div
        · exact (continuous_const.mul (Real.continuous_sqrt.comp continuous_fst)).continuousOn
        · intro q hq
          have hq' : 0<q.1 := (show 0<t/2 by linarith).trans_le hq.1.1
          positivity
      · exact (continuous_finsetSum _ fun j _ => (hcoarse j).mul (hV (pderiv j p))).continuousOn
    · exact (continuous_const.mul (continuous_finsetSum _ fun j _ =>
        continuous_finsetSum _ fun k _ => continuous_const.mul (hV (pderiv k (pderiv j p))))).continuousOn
  obtain ⟨C,hC⟩ := hcompact.exists_bound_of_continuousOn hD
  have hDt : Continuous (fun e : B → X => D (t,e)) := by
    apply hD.comp_continuous (continuous_const.prodMk continuous_id)
    intro e
    exact ⟨⟨by dsimp [s]; linarith,by dsimp [s]; linarith⟩,mem_univ _⟩
  have hder (e : B → X) (u : ℝ) (hu : u∈s) : HasDerivAt (fun w => G (w,e)) (D (u,e)) u := by
    have hu₀ : 0<u := (show 0<t/2 by linarith).trans_le hu.1
    have hu₁ : u<1 := hu.2.trans_lt (by linarith)
    exact (hasDerivAt_varianceInterpolatedMoment A v hv (ξ ∘ e) p u hu₀ hu₁).const_mul (F (ξ ∘ e))
  change HasDerivAt (fun u => ∫ e, G (u,e) ∂(Measure.pi fun _ : B => μ)) (∫ e, D (t,e) ∂(Measure.pi fun _ : B => μ)) t
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F:=fun u e => G (u,e)) (F':=fun u e => D (u,e)) hs
    (Filter.Eventually.of_forall fun u => (hG.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
    (integrable_continuous_iid μ _ (hG.comp (continuous_const.prodMk continuous_id)))
    hDt.aestronglyMeasurable
    (Filter.Eventually.of_forall fun e u hu => hC (u,e) ⟨hu,mem_univ _⟩)
    (integrable_const C) (Filter.Eventually.of_forall hder)).2

end OrientedLines

namespace OrientedLines
open MeasureTheory ProbabilityTheory MvPolynomial Finset Set
variable {B K : Type*} [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K]

theorem sum_varianceJointCoordDeriv1_residual (A : K → B → ℝ) (v : ℝ) (F : (B → ℝ) → ℝ)
    (F₁ : B → (B → ℝ) → ℝ) (ξ : B → ℝ) (j : K) (p : MvPolynomial K ℝ) (t : ℝ) :
    (∑ b, A j b*varianceJointCoordDeriv1 A v F F₁ b ξ p t) =
      (∑ b, A j b*F₁ b ξ)*varianceInterpolatedMoment A v ξ p t+
      F ξ*Real.sqrt t*(∑ k, (∑ b, A j b*A k b)*varianceInterpolatedMoment A v ξ (pderiv k p) t) := by
  simp only [varianceJointCoordDeriv1,mul_add,Finset.sum_add_distrib,coarseDerivative,
    varianceInterpolatedMoment_sum,varianceInterpolatedMoment_C_mul]
  have hfirst : (∑ b, A j b*(F₁ b ξ*varianceInterpolatedMoment A v ξ p t)) =
      (∑ b, A j b*F₁ b ξ)*varianceInterpolatedMoment A v ξ p t := by
    simp_rw [← mul_assoc (A j _)]
    rw [← Finset.sum_mul]
  rw [hfirst]
  congr 1
  calc
    _ = ∑ b, ∑ k, F ξ*Real.sqrt t*(A j b*A k b*varianceInterpolatedMoment A v ξ (pderiv k p) t) := by
      apply Finset.sum_congr rfl
      intro b _
      rw [Finset.mul_sum,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k _
      ring
    _ = ∑ k, ∑ b, F ξ*Real.sqrt t*(A j b*A k b*varianceInterpolatedMoment A v ξ (pderiv k p) t) :=
      Finset.sum_comm
    _ = _ := by simp_rw [← Finset.mul_sum,← Finset.sum_mul]

end OrientedLines

namespace OrientedLines
open MeasureTheory ProbabilityTheory MvPolynomial Finset Set
variable {B K : Type*} [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K]

theorem varianceJointInterpolation_residual_identity (A : K → B → ℝ) (v : ℝ)
    (F : (B → ℝ) → ℝ) (F₁ : B → (B → ℝ) → ℝ) (ξ : B → ℝ)
    (p : MvPolynomial K ℝ) (t : ℝ) (ht : 0<t) :
    F ξ*((1/(2*Real.sqrt t))*(∑ j, coarseForms A ξ j*
        varianceInterpolatedMoment A v ξ (pderiv j p) t) -
      (v/2)*(∑ j, ∑ k, (∑ b, A j b*A k b)*
        varianceInterpolatedMoment A v ξ (pderiv k (pderiv j p)) t)) =
      (1/(2*Real.sqrt t))*((∑ j, ∑ b, A j b*(
        ξ b*(F ξ*varianceInterpolatedMoment A v ξ (pderiv j p) t) -
        v*varianceJointCoordDeriv1 A v F F₁ b ξ (pderiv j p) t)) +
        v*(∑ j, (∑ b, A j b*F₁ b ξ)*varianceInterpolatedMoment A v ξ (pderiv j p) t)) := by
  have h1 (j : K) :
      (∑ b, A j b*(ξ b*(F ξ*varianceInterpolatedMoment A v ξ (pderiv j p) t))) =
        F ξ*(coarseForms A ξ j*varianceInterpolatedMoment A v ξ (pderiv j p) t) := by
    unfold coarseForms
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  have h2 (j : K) : (∑ b, A j b*(v*varianceJointCoordDeriv1 A v F F₁ b ξ (pderiv j p) t)) =
      v*((∑ b, A j b*F₁ b ξ)*varianceInterpolatedMoment A v ξ (pderiv j p) t+
      F ξ*Real.sqrt t*(∑ k, (∑ b, A j b*A k b)*varianceInterpolatedMoment A v ξ (pderiv k (pderiv j p)) t)) := by
    rw [← sum_varianceJointCoordDeriv1_residual A v F F₁ ξ j (pderiv j p) t,Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by ring
  simp_rw [mul_sub,Finset.sum_sub_distrib,h1,h2, mul_add,Finset.sum_add_distrib,← Finset.mul_sum]
  have ht0 : Real.sqrt t≠0 := (Real.sqrt_pos.2 ht).ne'
  field_simp
  ring

end OrientedLines

namespace OrientedLines
open MeasureTheory ProbabilityTheory MvPolynomial Finset Set Filter
open scoped Topology
variable {B K X : Type*} [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K]
variable [TopologicalSpace X] [SecondCountableTopology X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]

theorem varianceJointMoment_one (ξ : X → ℝ) (A : K → B → ℝ) (v : ℝ)
    (F : (B → ℝ) → ℝ) (p : MvPolynomial K ℝ) :
    varianceJointMoment μ ξ A v F p 1 =
      ∫ e : B → X, F (ξ ∘ e)*eval (coarseForms A (ξ ∘ e)) p ∂(Measure.pi fun _ : B => μ) := by
  simp [varianceJointMoment,varianceInterpolatedMoment]

theorem varianceJointMoment_zero (ξ : X → ℝ) (A : K → B → ℝ) (v : ℝ)
    (F : (B → ℝ) → ℝ) (p : MvPolynomial K ℝ) :
    varianceJointMoment μ ξ A v F p 0 =
      (∫ e : B → X, F (ξ ∘ e) ∂(Measure.pi fun _ : B => μ))*
        ∫ z, eval (fun j => ∑ b, (Real.sqrt v*A j b)*z b) p ∂standardGaussianLaw B := by
  simp only [varianceJointMoment,varianceInterpolatedMoment,Real.sqrt_zero,zero_mul,sub_zero,
    Real.sqrt_one,one_mul,zero_add]
  rw [integral_mul_const]

theorem continuous_varianceInterpolatedMoment_fixed (A : K → B → ℝ) (v : ℝ) (p : MvPolynomial K ℝ) (t : ℝ) :
    Continuous (fun x : B → ℝ => varianceInterpolatedMoment A v x p t) := by
  have h := (continuous_varianceInterpolatedMoment A v p).comp
    ((continuous_id : Continuous (id : (B → ℝ) → B → ℝ)).prodMk
      (continuous_const : Continuous (fun _ : B → ℝ => t)))
  exact h

theorem continuous_varianceJointCoordDeriv1 (A : K → B → ℝ) (v : ℝ) (F : (B → ℝ) → ℝ)
    (F₁ : B → (B → ℝ) → ℝ) (b : B) (p : MvPolynomial K ℝ) (t : ℝ)
    (hF : Continuous F) (hF₁ : Continuous (F₁ b)) :
    Continuous (fun x => varianceJointCoordDeriv1 A v F F₁ b x p t) := by
  unfold varianceJointCoordDeriv1
  exact (hF₁.mul (continuous_varianceInterpolatedMoment_fixed A v p t)).add
    ((hF.mul continuous_const).mul (continuous_varianceInterpolatedMoment_fixed A v (coarseDerivative A b p) t))

theorem hasDerivAt_varianceJointMoment_residual (ξ : X → ℝ) (hξ : Continuous ξ)
    (A : K → B → ℝ) (v : ℝ) (hv : 0≤v) (F : (B → ℝ) → ℝ) (hF : Continuous F)
    (F₁ : B → (B → ℝ) → ℝ) (hF₁ : ∀ b, Continuous (F₁ b))
    (p : MvPolynomial K ℝ) (t : ℝ) (ht : 0<t) (ht' : t<1) :
    HasDerivAt (varianceJointMoment μ ξ A v F p)
      ((1/(2*Real.sqrt t))*((∑ j, ∑ b, A j b*(
        (∫ e : B → X, ξ (e b)*(F (ξ ∘ e)*varianceInterpolatedMoment A v (ξ ∘ e) (pderiv j p) t) ∂(Measure.pi fun _ : B => μ)) -
        v*(∫ e : B → X, varianceJointCoordDeriv1 A v F F₁ b (ξ ∘ e) (pderiv j p) t ∂(Measure.pi fun _ : B => μ))))+
        v*(∑ j, ∫ e : B → X, (∑ b, A j b*F₁ b (ξ ∘ e))*varianceInterpolatedMoment A v (ξ ∘ e) (pderiv j p) t ∂(Measure.pi fun _ : B => μ)))) t := by
  let ν := Measure.pi fun _ : B => μ
  let X₁ := fun j b (e : B → X) => ξ (e b)*(F (ξ ∘ e)*varianceInterpolatedMoment A v (ξ ∘ e) (pderiv j p) t)
  let X₂ := fun j b (e : B → X) => varianceJointCoordDeriv1 A v F F₁ b (ξ ∘ e) (pderiv j p) t
  let R := fun j (e : B → X) => (∑ b, A j b*F₁ b (ξ ∘ e))*varianceInterpolatedMoment A v (ξ ∘ e) (pderiv j p) t
  have harray := continuous_iid_array (B:=B) ξ hξ
  have hV (p : MvPolynomial K ℝ) : Continuous (fun e : B → X => varianceInterpolatedMoment A v (ξ ∘ e) p t) :=
    (continuous_varianceInterpolatedMoment_fixed A v p t).comp harray
  have hX₁ (j : K) (b : B) : Integrable (X₁ j b) ν :=
    integrable_continuous_iid μ _ ((hξ.comp (continuous_apply b)).mul ((hF.comp harray).mul (hV _)))
  have hX₂ (j : K) (b : B) : Integrable (X₂ j b) ν :=
    integrable_continuous_iid μ _ ((continuous_varianceJointCoordDeriv1 A v F F₁ b (pderiv j p) t hF (hF₁ b)).comp harray)
  have hR (j : K) : Integrable (R j) ν := integrable_continuous_iid μ _
    ((continuous_finsetSum _ fun b _ => continuous_const.mul ((hF₁ b).comp harray)).mul (hV _))
  have hI (j : K) (b : B) : Integrable (fun e => A j b*(X₁ j b e-v*X₂ j b e)) ν :=
    ((hX₁ j b).sub ((hX₂ j b).const_mul v)).const_mul _
  have hI' (j : K) : Integrable (fun e => ∑ b, A j b*(X₁ j b e-v*X₂ j b e)) ν :=
    integrable_finsetSum _ fun b _ => hI j b
  refine (hasDerivAt_varianceJointMoment μ ξ hξ A v hv F hF p t ht ht').congr_deriv ?_
  simp_rw [varianceJointInterpolation_residual_identity A v F F₁ _ p t ht]
  change (∫ e, (1/(2*Real.sqrt t))*((∑ j, ∑ b, A j b*(X₁ j b e-v*X₂ j b e))+v*(∑ j, R j e)) ∂ν) = _
  rw [integral_const_mul,integral_add (integrable_finsetSum _ fun j _ => hI' j)
    ((integrable_finsetSum _ fun j _ => hR j).const_mul v),integral_const_mul,
    integral_finsetSum _ (fun j _ => hI' j),integral_finsetSum _ (fun j _ => hR j)]
  congr 2
  · apply Finset.sum_congr rfl
    intro j _
    rw [integral_finsetSum _ (fun b _ => hI j b)]
    apply Finset.sum_congr rfl
    intro b _
    rw [integral_const_mul,integral_sub (hX₁ j b) ((hX₂ j b).const_mul v),integral_const_mul]

/-- The interpolation comparison for the general bounded iid law, with both
conditional replacement and the Gaussian covariance calculated using the
actual common law. -/
theorem abs_variance_joint_comparison (ξ : X → ℝ) (hξ : Continuous ξ) (hb : ∀ x, |ξ x|≤1)
    (hmean : ∫ y, ξ y ∂μ=0) (hthird : ∫ y, ξ y^3 ∂μ=0)
    (A : K → B → ℝ) (F : (B → ℝ) → ℝ)
    (F₁ F₂ F₃ : B → (B → ℝ) → ℝ) (p : MvPolynomial K ℝ)
    (hFcont : Continuous F) (hF₁cont : ∀ b, Continuous (F₁ b))
    (M : ℝ → K → B → (B → X) → ℝ) (C δ : ℝ) (hC₀ : 0≤C) (hδ : 0≤δ)
    (hF : ∀ b x s, s∈Icc (-1:ℝ) 1 → HasDerivAt (fun u => F (Function.update x b u)) (F₁ b (Function.update x b s)) s)
    (hF₁ : ∀ b x s, s∈Icc (-1:ℝ) 1 → HasDerivAt (fun u => F₁ b (Function.update x b u)) (F₂ b (Function.update x b s)) s)
    (hF₂ : ∀ b x s, s∈Icc (-1:ℝ) 1 → HasDerivAt (fun u => F₂ b (Function.update x b u)) (F₃ b (Function.update x b s)) s)
    (hM : ∀ t∈Ioo (0:ℝ) 1, ∀ j b e s, s∈Icc (-1:ℝ) 1 →
      |varianceJointCoordDeriv3 A (∫ y, ξ y^2 ∂μ) F F₁ F₂ F₃ b (Function.update (ξ ∘ e) b s) (pderiv j p) t|≤M t j b e)
    (hMI : ∀ t∈Ioo (0:ℝ) 1, ∀ j b, Integrable (M t j b) (Measure.pi fun _ : B => μ))
    (hC : ∀ t∈Ioo (0:ℝ) 1, ∑ j, ∑ b, |A j b| *(∫ e, M t j b e ∂(Measure.pi fun _ : B => μ)) ≤ C)
    (hc : ∀ t∈Ioo (0:ℝ) 1, |∑ j, ∫ e : B → X, (∑ b, A j b*F₁ b (ξ ∘ e))*
      varianceInterpolatedMoment A (∫ y, ξ y^2 ∂μ) (ξ ∘ e) (pderiv j p) t ∂(Measure.pi fun _ : B => μ)|≤δ) :
    |(∫ e : B → X, F (ξ ∘ e)*eval (coarseForms A (ξ ∘ e)) p ∂(Measure.pi fun _ : B => μ)) -
      (∫ e : B → X, F (ξ ∘ e) ∂(Measure.pi fun _ : B => μ))*
        (∫ z, eval (fun j => ∑ b, (Real.sqrt (∫ y, ξ y^2 ∂μ)*A j b)*z b) p ∂standardGaussianLaw B)| ≤
      (2/3)*C+δ := by
  let ν := Measure.pi fun _ : B => μ
  let v := ∫ y, ξ y^2 ∂μ
  let w := ∫ y, ξ y^4 ∂μ
  have hv : 0≤v := integral_nonneg fun _ => sq_nonneg _
  have hw : 0≤w := integral_nonneg fun _ => by positivity
  have hv₁ : v≤1 := by
    refine le_trans (integral_mono ?_ (integrable_const 1) fun y => ?_) (by simp)
    · exact (hξ.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · nlinarith [sq_abs (ξ y),hb y,abs_nonneg (ξ y)]
  have hw₁ : w≤1 := by
    refine le_trans (integral_mono ?_ (integrable_const 1) fun y => ?_) (by simp)
    · exact (hξ.pow 4).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    · simpa only [← abs_pow,abs_of_nonneg (show 0≤ξ y^4 by positivity),one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hb y) 4
  rw [← varianceJointMoment_one μ ξ A v F p,← varianceJointMoment_zero μ ξ A v F p]
  have hder (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) :=
    hasDerivAt_varianceJointMoment_residual μ ξ hξ A v hv F hFcont F₁ hF₁cont p t ht.1 ht.2
  have hbound (t : ℝ) (ht : t∈Ioo (0:ℝ) 1) :
      |deriv (varianceJointMoment μ ξ A v F p) t| ≤ (C/3+δ/2)/Real.sqrt t := by
    rw [(hder t ht).deriv,abs_mul,abs_of_nonneg (by positivity : 0≤1/(2*Real.sqrt t))]
    let E := fun j b =>
      (∫ e : B → X, ξ (e b)*(F (ξ ∘ e)*varianceInterpolatedMoment A v (ξ ∘ e) (pderiv j p) t) ∂ν) -
        v*(∫ e : B → X, varianceJointCoordDeriv1 A v F F₁ b (ξ ∘ e) (pderiv j p) t ∂ν)
    have he (j : K) (b : B) : |E j b| ≤ (2/3)*(∫ e, M t j b e ∂ν) := by
      let q := pderiv j p
      let f := fun x => F x*varianceInterpolatedMoment A v x q t
      let f₁ := fun x => varianceJointCoordDeriv1 A v F F₁ b x q t
      let f₂ := fun x => varianceJointCoordDeriv2 A v F F₁ F₂ b x q t
      let f₃ := fun x => varianceJointCoordDeriv3 A v F F₁ F₂ F₃ b x q t
      have harray := continuous_iid_array (B:=B) ξ hξ
      have hfI : Integrable (fun e : B → X => ξ (e b)*f (ξ ∘ e)) ν := integrable_continuous_iid μ _
        ((hξ.comp (continuous_apply b)).mul ((hFcont.mul (continuous_varianceInterpolatedMoment_fixed A v q t)).comp harray))
      have hf₁I : Integrable (fun e : B → X => f₁ (ξ ∘ e)) ν := integrable_continuous_iid μ _
        ((continuous_varianceJointCoordDeriv1 A v F F₁ b q t hFcont (hF₁cont b)).comp harray)
      have hh := abs_integral_iid_coord_ibp μ ξ hξ.measurable hb hmean hthird b f f₁ f₂ f₃ (M t j b)
        (fun x s hs => hasDerivAt_varianceJointCoord A v F F₁ x b q t s (hF b x s hs))
        (fun x s hs => hasDerivAt_varianceJointCoordDeriv1 A v F F₁ F₂ x b q t s (hF b x s hs) (hF₁ b x s hs))
        (fun x s hs => hasDerivAt_varianceJointCoordDeriv2 A v F F₁ F₂ F₃ x b q t s (hF b x s hs) (hF₁ b x s hs) (hF₂ b x s hs))
        (hM t ht j b) hfI hf₁I (hMI t ht j b)
      have hM₀ : 0≤∫ e, M t j b e ∂ν :=
        integral_nonneg fun e => (abs_nonneg _).trans (hM t ht j b e 0 (by norm_num))
      exact hh.trans (by change (2/3)*w*(∫ e, M t j b e ∂ν)≤_; gcongr; linarith)
    have hs : |∑ j, ∑ b, A j b*E j b|≤(2/3)*C := by
      calc
        _ ≤ ∑ j, |∑ b, A j b*E j b| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, ∑ b, |A j b*E j b| := Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j, ∑ b, |A j b| *((2/3)*(∫ e, M t j b e ∂ν)) := by
          apply Finset.sum_le_sum
          intro j _
          apply Finset.sum_le_sum
          intro b _
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (he j b) (abs_nonneg _)
        _ = (2/3)*(∑ j, ∑ b, |A j b| *(∫ e, M t j b e ∂ν)) := by
          simp_rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun b _ => by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (hC t ht) (by norm_num)
    have hres : |v*(∑ j, ∫ e : B → X, (∑ b, A j b*F₁ b (ξ ∘ e))*
      varianceInterpolatedMoment A v (ξ ∘ e) (pderiv j p) t ∂ν)|≤δ := by
      rw [abs_mul,abs_of_nonneg hv]
      exact (mul_le_mul_of_nonneg_left (hc t ht) hv).trans (by nlinarith)
    calc
      _ ≤ (1/(2*Real.sqrt t))*((2/3)*C+δ) :=
        mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add hs hres)) (by positivity)
      _ = _ := by ring
  have h := abs_endpoint_sub_le_of_deriv_inv_sqrt (show 0≤C/3+δ/2 by positivity)
    (continuous_varianceJointMoment μ ξ hξ A v F hFcont p).continuousOn
    (fun t ht => (hder t ht).differentiableAt) hbound
  linarith

end OrientedLines
