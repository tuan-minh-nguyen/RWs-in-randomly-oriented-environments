module

public import OrientedLines.Analysis.CoarseMoments
public import Mathlib.Probability.Independence.InfinitePi

/-! # Finite product laws and conditional replacement -/

@[expose] public section

namespace OrientedLines
open MeasureTheory ProbabilityTheory Finset Set
variable {B X : Type*} [Fintype B] [DecidableEq B] [MeasurableSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]

/-- Replacing one coordinate of a finite iid array by a fresh independent
sample preserves its product distribution. -/
theorem measurePreserving_update_iid (b : B) :
    MeasurePreserving (fun p : (B → X) × X => Function.update p.1 b p.2)
      ((Measure.pi fun _ : B => μ).prod μ) (Measure.pi fun _ : B => μ) := by
  classical
  refine ⟨measurable_update',?_⟩
  symm
  apply Measure.pi_eq
  intro s hs
  rw [Measure.map_apply measurable_update' (MeasurableSet.pi countable_univ fun i _ => hs i)]
  let t : B → Set X := Function.update s b univ
  have he : (fun p : (B → X) × X => Function.update p.1 b p.2) ⁻¹' (univ.pi s) =
      (univ.pi t) ×ˢ s b := by
    ext p
    simp only [Set.mem_preimage,Set.mem_pi,Set.mem_univ,true_implies,Set.mem_prod]
    constructor
    · intro hp
      refine ⟨?_,?_⟩
      · intro i
        by_cases h : i=b
        · subst i; simp [t]
        · simpa [t,Function.update_of_ne h] using hp i
      · simpa using hp b
    · rintro ⟨hp,hb⟩ i
      by_cases h : i=b
      · subst i; simpa using hb
      · simpa [t,Function.update_of_ne h] using hp i
  rw [he,Measure.prod_prod,Measure.pi_pi]
  have hprod : ∏ i, μ (t i) = ∏ i ∈ univ.erase b, μ (s i) := by
    rw [← Finset.prod_erase_mul _ _ (mem_univ b)]
    simp only [t,Function.update_self,measure_univ,mul_one]
    exact Finset.prod_congr rfl fun i hi => by rw [Function.update_of_ne (ne_of_mem_erase hi)]
  rw [hprod,Finset.prod_erase_mul _ _ (mem_univ b)]

/-- Conditional integration in one coordinate, expressed using an independent
replacement sample. -/
theorem integral_update_iid (b : B) (f : (B → X) → ℝ)
    (hf : Integrable f (Measure.pi fun _ : B => μ)) :
    (∫ x, ∫ y, f (Function.update x b y) ∂μ ∂(Measure.pi fun _ : B => μ)) =
      ∫ x, f x ∂(Measure.pi fun _ : B => μ) := by
  let T := fun p : (B → X) × X => Function.update p.1 b p.2
  have hT := measurePreserving_update_iid μ b
  have hi := (hT.integrable_comp hf.aestronglyMeasurable).2 hf
  rw [← integral_prod (fun p => f (T p)) hi]
  change ∫ p, f (T p) ∂((Measure.pi fun _ : B => μ).prod μ) = _
  calc
    _ = ∫ x, f x ∂(Measure.map T ((Measure.pi fun _ : B => μ).prod μ)) :=
      (integral_map hT.measurable.aemeasurable (by rw [show Measure.map T _ = _ from hT.map_eq]; exact hf.aestronglyMeasurable)).symm
    _ = _ := by rw [show Measure.map T _ = _ from hT.map_eq]

end OrientedLines

namespace OrientedLines
open MeasureTheory ProbabilityTheory Finset Set
variable {B X : Type*} [Fintype B] [DecidableEq B] [MeasurableSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]

/-- Conditional replacement for any common bounded centered law with zero
third moment, on a finite iid array. -/
theorem abs_integral_iid_coord_ibp (ξ : X → ℝ) (hξ : Measurable ξ) (hb : ∀ y, |ξ y|≤1)
    (h₁ : ∫ y, ξ y ∂μ=0) (h₃ : ∫ y, ξ y^3 ∂μ=0)
    (b : B) (f f₁ f₂ f₃ : (B → ℝ) → ℝ) (M : (B → X) → ℝ)
    (hf : ∀ x s, s∈Icc (-1:ℝ) 1 → HasDerivAt (fun u => f (Function.update x b u)) (f₁ (Function.update x b s)) s)
    (hf₁ : ∀ x s, s∈Icc (-1:ℝ) 1 → HasDerivAt (fun u => f₁ (Function.update x b u)) (f₂ (Function.update x b s)) s)
    (hf₂ : ∀ x s, s∈Icc (-1:ℝ) 1 → HasDerivAt (fun u => f₂ (Function.update x b u)) (f₃ (Function.update x b s)) s)
    (hM : ∀ e s, s∈Icc (-1:ℝ) 1 → |f₃ (Function.update (ξ ∘ e) b s)|≤M e)
    (hI : Integrable (fun e : B → X => ξ (e b)*f (ξ ∘ e)) (Measure.pi fun _ : B => μ))
    (hI₁ : Integrable (fun e : B → X => f₁ (ξ ∘ e)) (Measure.pi fun _ : B => μ))
    (hIM : Integrable M (Measure.pi fun _ : B => μ)) :
    |(∫ e : B → X, ξ (e b)*f (ξ ∘ e) ∂(Measure.pi fun _ : B => μ)) -
      (∫ y, ξ y^2 ∂μ)*(∫ e : B → X, f₁ (ξ ∘ e) ∂(Measure.pi fun _ : B => μ))| ≤
        (2/3)*(∫ y, ξ y^4 ∂μ)*(∫ e, M e ∂(Measure.pi fun _ : B => μ)) := by
  let ν := Measure.pi fun _ : B => μ
  let v := ∫ y, ξ y^2 ∂μ
  let w := ∫ y, ξ y^4 ∂μ
  let a := fun e : B → X => ∫ y, ξ y*f (Function.update (ξ ∘ e) b (ξ y)) ∂μ
  let c := fun e : B → X => ∫ y, f₁ (Function.update (ξ ∘ e) b (ξ y)) ∂μ
  have hup (e : B → X) (y : X) : ξ ∘ Function.update e b y = Function.update (ξ ∘ e) b (ξ y) := by
    ext i
    by_cases h : i=b
    · subst i; simp
    · simp [Function.update_of_ne h,Function.comp_apply]
  have ha : (∫ e, a e ∂ν) = ∫ e : B → X, ξ (e b)*f (ξ ∘ e) ∂ν := by
    simpa [a,hup] using integral_update_iid μ b _ hI
  have hc : (∫ e, c e ∂ν) = ∫ e : B → X, f₁ (ξ ∘ e) ∂ν := by
    simpa [c,hup] using integral_update_iid μ b _ hI₁
  have hT := measurePreserving_update_iid μ b
  have hIa : Integrable a ν := by
    have hh := (hT.integrable_comp hI.aestronglyMeasurable).2 hI
    simpa [a,Function.comp_apply,hup] using hh.integral_prod_left
  have hIc : Integrable c ν := by
    have hh := (hT.integrable_comp hI₁.aestronglyMeasurable).2 hI₁
    simpa [c,Function.comp_apply,hup] using hh.integral_prod_left
  have hpt (e : B → X) : |a e-v*c e|≤(2/3)*w*M e :=
    abs_integral_mul_sub_le hξ hb h₁ h₃ (hf (ξ ∘ e)) (hf₁ (ξ ∘ e)) (hf₂ (ξ ∘ e)) (hM e)
  change |(∫ e : B → X, ξ (e b)*f (ξ ∘ e) ∂ν) -
    v*(∫ e : B → X, f₁ (ξ ∘ e) ∂ν)|≤(2/3)*w*(∫ e, M e ∂ν)
  rw [← ha,← hc,← integral_const_mul,← integral_sub hIa (hIc.const_mul v),← integral_const_mul]
  exact abs_integral_le_integral_abs.trans
    (integral_mono_ae (hIa.sub (hIc.const_mul v)).abs (hIM.const_mul ((2/3)*w)) (Filter.Eventually.of_forall hpt))

end OrientedLines

namespace OrientedLines
open MeasureTheory ProbabilityTheory Finset Set
open scoped NNReal
variable {B X : Type*} [Fintype B] [DecidableEq B] [MeasurableSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]

omit [DecidableEq B] in
/-- Hoeffding's lemma and independence give the same normalized moment bound
for the general bounded common law as for signs. -/
theorem hasSubgaussianMGF_iid_bounded_sum (ξ : X → ℝ) (hξ : Measurable ξ)
    (hb : ∀ x, |ξ x|≤1) (hmean : ∫ x, ξ x ∂μ=0) (a : B → ℝ) :
    HasSubgaussianMGF (fun e : B → X => ∑ b, a b*ξ (e b))
      (∑ b, ‖a b‖₊^2) (Measure.pi fun _ : B => μ) := by
  have hi : iIndepFun (fun b (e : B → X) => ξ (e b)) (Measure.pi fun _ : B => μ) :=
    iIndepFun_pi (X:=fun _ => ξ) (fun _ => hξ.aemeasurable)
  have hξG : HasSubgaussianMGF ξ 1 μ := by
    have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hξ.aemeasurable
      (Filter.Eventually.of_forall fun x => abs_le.mp (hb x)) hmean
    have he : (‖(1:ℝ)-(-1)‖₊/2)^2=(1:ℝ≥0) := by
      apply NNReal.eq
      norm_num [Real.norm_eq_abs]
    exact he ▸ h
  have hcoord (i : B) : HasSubgaussianMGF (fun e : B → X => ξ (e i)) 1 (Measure.pi fun _ : B => μ) := by
    have h := measurePreserving_eval (μ:=fun _ : B => μ) i
    have h' : HasSubgaussianMGF ξ 1 ((Measure.pi fun _ : B => μ).map (fun e => e i)) := h.map_eq.symm ▸ hξG
    exact HasSubgaussianMGF.of_map h.measurable.aemeasurable h'
  refine HasSubgaussianMGF.sum_of_iIndepFun ?_ ?_
  · exact hi.comp (fun b x => a b*x) fun _ => measurable_const.mul measurable_id
  · intro b hb
    have h := (hcoord b).const_mul (a b)
    have he : (⟨(a b)^2,sq_nonneg (a b)⟩ : ℝ≥0)*1 = ‖a b‖₊^2 := by
      rw [mul_one]
      apply NNReal.eq
      change (a b)^2 = ((‖a b‖₊^2:ℝ≥0):ℝ)
      rw [NNReal.coe_pow,coe_nnnorm,Real.norm_eq_abs,sq_abs]
    exact he ▸ h

omit [DecidableEq B] in
theorem integral_abs_bounded_sum_pow_le (ξ : X → ℝ) (hξ : Measurable ξ)
    (hb : ∀ x, |ξ x|≤1) (hmean : ∫ x, ξ x ∂μ=0)
    (a : B → ℝ) (h : (∑ b, (a b)^2) ≤ 1) (k : ℕ) :
    ∫ e : B → X, |∑ b, a b*ξ (e b)|^k ∂(Measure.pi fun _ : B => μ) ≤
      2*Real.exp (1/2)*(k.factorial:ℝ) := by
  have hG := hasSubgaussianMGF_iid_bounded_sum μ ξ hξ hb hmean a
  have h' := integral_abs_pow_le hG k (t := 1) (by norm_num)
  have he : ((∑ b, ‖a b‖₊^2 : ℝ≥0):ℝ) = ∑ b,(a b)^2 := by
    simp [Real.norm_eq_abs, sq_abs]
  rw [he] at h'
  norm_num at h'
  refine h'.trans ?_
  have hE := Real.exp_le_exp.mpr (show (∑ b,(a b)^2)/2 ≤ 1/2 by linarith)
  calc
    _ ≤ (k.factorial:ℝ)*(2*Real.exp (1/2)) := by gcongr
    _ = _ := by ring
end OrientedLines
