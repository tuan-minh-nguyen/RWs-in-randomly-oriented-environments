module

public import OrientedLines.Model.TrialOscillationMoments

/-! # Quadratic polynomials of normalized line variables on a cell -/

@[expose] public section
open MeasureTheory Finset Filter MvPolynomial
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ}

/-- A linear form divided by an upper bound for its standard deviation.
The identically zero form is allowed even when the bound vanishes. -/
theorem IsLineForm.normalize {f : Environment dfix → ℝ} (hf : IsLineForm f)
    {r : ℝ} (hr : Real.sqrt (∫ ω, f ω ^ 2 ∂environmentLaw dfix) ≤ r) :
    ∃ a : lp (fun _ : LineIndex dfix => ℝ) 2, ‖a‖^2 ≤ 1 ∧ (r = 0 → a = 0) ∧
      ∀ᵐ ω ∂environmentLaw dfix, f ω = r * lineField dfix a ω := by
  obtain ⟨v,hv⟩ := hf
  have h : ‖v‖ ≤ r := by
    rwa [integral_congr_ae (show (fun ω => f ω^2) =ᵐ[environmentLaw dfix]
      fun ω => (lineField dfix v ω)^2 from hv.mono fun ω hω => by simp only [hω]),
      integral_lineField_sq_eq,Real.sqrt_sq (norm_nonneg _)] at hr
  by_cases h₀ : r = 0
  · have he := norm_le_zero_iff.mp (h.trans_eq h₀)
    subst v
    refine ⟨0,by simp,fun _ => rfl,?_⟩
    rw [map_zero] at hv
    filter_upwards [hv] with ω hω
    simp [hω,h₀]
  have hp : 0 < r := lt_of_le_of_ne ((norm_nonneg v).trans h) (Ne.symm h₀)
  refine ⟨r⁻¹ • v,?_,fun h => (h₀ h).elim,?_⟩
  · have hn : ‖r⁻¹ • v‖ ≤ 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_le_iff₀ hp,mul_one]
      exact h
    exact pow_le_one₀ (norm_nonneg _) hn
  · rw [map_smul]
    filter_upwards [hv,Lp.coeFn_smul r⁻¹ (lineField dfix v)] with ω hω hs
    rw [hω,hs,Pi.smul_apply,smul_eq_mul,mul_inv_cancel_left₀ h₀]

namespace LocalQuadratic

local notation "I" => Axis ⊕ Axis

/-- Indices for the centered cell means, the stream values, and the centered
face averages contracted with each of the six test vectors. -/
abbrev Index (J : Type) := (Axis ⊕ Axis) ⊕ (J ⊕ ((Axis ⊕ Axis) × J))

variable {J : Type} [Fintype J]
variable (b : I → ℝ) (w : J → ℝ) (a : I → J → ℝ) (r : Index J → ℝ)

noncomputable def polynomial (i : I) : MvPolynomial (Index J) ℝ :=
  C (b i) + C (r (.inl i)) * X (.inl i) +
    ∑ f, C (w f) * (C (r (.inr (.inl f))) * X (.inr (.inl f))) *
      (C (a i f) + C (r (.inr (.inr (i,f)))) * X (.inr (.inr (i,f))))

noncomputable def coefficientBound (i : I) : ℝ :=
  |b i| + r (.inl i) + ∑ f, |w f| * r (.inr (.inl f)) *
    (|a i f| + r (.inr (.inr (i,f))))

theorem degree (i : I) : (polynomial b w a r i).totalDegree ≤ 2 := by
  have h (k : Index J) : (C (r k) * X k).totalDegree ≤ 1 := by
    apply (totalDegree_mul _ _).trans
    simp
  unfold polynomial
  apply (totalDegree_add _ _).trans
  refine max_le ((totalDegree_add _ _).trans (max_le (by simp) ((h _).trans (by decide)))) ?_
  refine totalDegree_finsetSum_le fun f _ => (totalDegree_mul _ _).trans ?_
  rw [show 2 = 1+1 by rfl]
  refine Nat.add_le_add ?_ ?_
  · apply (totalDegree_mul _ _).trans
    rw [totalDegree_C,zero_add]
    exact h _
  · exact (totalDegree_add _ _).trans (max_le (by simp) (h _))

theorem coeff_le [DecidableEq J] (hr : ∀ k, 0 ≤ r k) (i : I) :
    coeffAbsSum (polynomial b w a r i) ≤ coefficientBound b w a r i := by
  have h (k : Index J) : coeffAbsSum (C (r k) * X k) = r k := by
    rw [coeffAbsSum_C_mul,abs_of_nonneg (hr k),MvPolynomial.X,coeffAbsSum_monomial,abs_one,mul_one]
  have hc (c : ℝ) : coeffAbsSum (C c : MvPolynomial (Index J) ℝ) = |c| := by
    rw [← monomial_zero',coeffAbsSum_monomial]
  unfold polynomial coefficientBound
  refine (coeffAbsSum_add_le _ _).trans (add_le_add ?_ ?_)
  · apply (coeffAbsSum_add_le _ _).trans
    rw [hc,h]
  · refine (coeffAbsSum_sum_le _ _).trans (Finset.sum_le_sum fun f _ => ?_)
    apply (coeffAbsSum_mul_le _ _).trans
    rw [coeffAbsSum_C_mul,h]
    apply mul_le_mul_of_nonneg_left _ (mul_nonneg (abs_nonneg _) (hr _))
    apply (coeffAbsSum_add_le _ _).trans
    rw [hc,h]

/-- One common family of normalized forms works simultaneously for all six entries. -/
theorem realize (T : Index J → Environment dfix → ℝ)
    (hT : ∀ k, IsLineForm (T k))
    (hr : ∀ k, Real.sqrt (∫ ω, T k ω ^ 2 ∂environmentLaw dfix) ≤ r k) :
    ∃ v : Index J → lp (fun _ : LineIndex dfix => ℝ) 2, (∀ k, ‖v k‖^2 ≤ 1) ∧
      (∀ k, (r k = 0 → v k = 0) ∧
        ∀ᵐ ω ∂environmentLaw dfix, T k ω = r k * lineField dfix (v k) ω) ∧
      ∀ᵐ ω ∂environmentLaw dfix, ∀ i,
        eval (fun k => lineField dfix (v k) ω) (polynomial b w a r i) =
          b i + T (.inl i) ω +
            ∑ f, w f * T (.inr (.inl f)) ω * (a i f + T (.inr (.inr (i,f))) ω) := by
  choose v hv hz he using fun k => (hT k).normalize (hr k)
  refine ⟨v,hv,fun k => ⟨hz k,he k⟩,?_⟩
  filter_upwards [ae_all_iff.mpr he] with ω hω
  intro i
  simp only [polynomial,map_add,map_sum,map_mul,eval_C,eval_X,hω]

end LocalQuadratic
end OrientedLines
