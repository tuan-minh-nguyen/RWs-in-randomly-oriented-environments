module

public import OrientedLines.Model.DyadicGauge

/-! # The defect and the effective coefficient after the short step -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

theorem dyadic_diagonal_bounds {l : ℕ} {hν : 0 < ν}
    {m : StreamMultipliers dfix (2*Real.pi)} {a b : Axis → ℝ} {e : ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hc : (dyadicBox l).CanonicalMean (dyadicBox_pos l) hν m b)
    (hu : ∀ x, dyadicEnergy l hν m a x ≤ (1+e)*(∑ i,x i^2)) (i : Axis) :
    |gradientEntry l hν m a i-1| ≤ e ∧ |a i/b i-1| ≤ e ∧ |b i/a i-1| ≤ e := by
  let p := (Pi.single i 1 : Axis → ℝ)
  have h₁ := hu (Sum.elim p 0)
  have h₂ := hu (Sum.elim 0 p)
  rw [dyadicEnergy_single l hν m a ha hc i] at h₁
  rw [dyadicEnergy_flux l hν m a ha hc i] at h₂
  simp [p,Pi.single_apply] at h₁ h₂
  have h₃ := gradientEntry_lower l hν m a ha hc i
  have h₄ : 2 ≤ a i/b i + b i/a i := by
    have ha' := ha i
    have hb' := hb i
    field_simp
    nlinarith [sq_nonneg (a i-b i)]
  exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,abs_le.mpr ⟨by linarith,by linarith⟩,
    abs_le.mpr ⟨by linarith,by linarith⟩⟩

private theorem defect_gauge_error {l : ℕ} {hν : 0 < ν}
    {m m' : StreamMultipliers dfix (2*Real.pi)} {a b : Axis → ℝ} {e z : ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hc : (dyadicBox l).CanonicalMean (dyadicBox_pos l) hν m b)
    (he : e ≤ 1) (hu : ∀ x, dyadicEnergy l hν m a x ≤ (1+e)*(∑ i,x i^2))
    (hg : ∀ i, |gradientEntry l hν m' a i-gradientEntry l hν m a i| ≤ z) :
    (dyadicBox l).meanGradientDefect (dyadicBox_pos l) hν m' b ≤
      adjointSum l hν m a + 3*e^2 + 6*z := by
  rw [defect_eq_sum_gradientEntry l hν m' b hb,adjointSum_eq_trace l hν m a ha hc,
    add_assoc,show 3*e^2+6*z = ∑ _ : Axis, (e^2+2*z) by simp; ring,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  obtain ⟨hG,hr,_⟩ := dyadic_diagonal_bounds ha hb hc hu i
  have hp : (a i/b i-1)*(gradientEntry l hν m a i-1) ≤ e^2 := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,sq]
    exact mul_le_mul hr hG (abs_nonneg _) ((abs_nonneg _).trans hr)
  have hg' : a i/b i*(gradientEntry l hν m' a i-gradientEntry l hν m a i) ≤ 2*z := by
    have ha' := ha i
    have hb' := hb i
    exact (mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hg i)) (by positivity : 0 ≤ a i/b i)).trans
      (mul_le_mul_of_nonneg_right (by linarith [(abs_le.mp hr).2]) ((abs_nonneg _).trans (hg i)))
  rw [gradientEntry_change l hν m' a b ha]
  linarith only [hp,hg']

/-- The change of normalization and Fourier parameter in the short step.
Only the upper estimate on the expected quadratic form is required. -/
theorem exists_short_normalization_constant :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {dfix : ℕ} (hdim : dfix = 2 ∨ dfix = 3) (l : ℕ)
      (S ν e : ℝ) (hν : 1 ≤ ν) (hs : ν ≤ S),
      let hd : 0 < dfix := by omega
      let hν₀ : 0 < ν := zero_lt_one.trans_le hν
      let T := dyadicDiffusivity hd hν₀ l
      let a := lineWeights dfix S ν
      let m := dyadicMultipliers dfix (hν₀.trans_le hs) hν₀ l
      0 ≤ e → e ≤ 1 →
      (∀ x, dyadicEnergy l hν₀ m a x ≤ (1+e)*(∑ i,x i^2)) →
      |T/S-1| ≤ e ∧ dyadicDefect hd hν₀ l ≤ adjointSum l hν₀ m a + 3*e^2 + C*e/ν := by
  obtain ⟨C,hC,hg⟩ := exists_dyadic_gradient_change
  refine ⟨6*C,by positivity,?_⟩
  intro dfix hdim l S ν e hν hs hd hν₀ T a m he he' hu
  have hs₀ := hν₀.trans_le hs
  have ht := dyadicDiffusivity_pos hd hν₀ l
  let b := lineWeights dfix T ν
  let m' := dyadicMultipliers dfix ht hν₀ l
  have ha := lineWeights_pos dfix hs₀ hν₀
  have hb := lineWeights_pos dfix ht hν₀
  have hc := dyadic_canonical hd hν₀ l hs₀
  have hdiag := dyadic_diagonal_bounds ha hb hc hu
  have h0 : |S/T-1| ≤ e ∧ |T/S-1| ≤ e := by
    simpa [lineWeights,hd,T] using (hdiag 0).2
  refine ⟨h0.2,?_⟩
  have hchange := hg hdim l S T ν e hν hs ht he he'
    (by linarith [(abs_le.mp h0.2).2]) (by linarith [(abs_le.mp h0.1).2])
  have hΔ (i : Axis) : |gradientEntry l hν₀ m' a i-gradientEntry l hν₀ m a i| ≤ C*e*ν⁻¹ := by
    refine (hchange i (by linarith [(abs_le.mp (hdiag i).1).2])).trans ?_
    split
    · exact mul_le_mul_of_nonneg_left (meanStepT_sqrt_le _ hν₀ hs) (by positivity)
    · positivity
  exact (defect_gauge_error ha hb hc he' hu hΔ).trans_eq (by ring)

end OrientedLines
