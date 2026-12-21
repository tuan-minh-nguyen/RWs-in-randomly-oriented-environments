module

public import OrientedLines.Model.RestrictionStability

/-! # Moment estimates on an exceptional event -/

@[expose] public section
open MeasureTheory Filter
open scoped ENNReal NNReal
namespace OrientedLines

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]


theorem lpNorm_mono_ae_real {f g : Ω → ℝ} {r : ℝ≥0∞}
    (hf : AEStronglyMeasurable f μ) (hg : MemLp g r μ)
    (h : ∀ᵐ ω ∂μ, ‖f ω‖ ≤ g ω) :
    MemLp f r μ ∧ lpNorm f r μ ≤ lpNorm g r μ := by
  refine ⟨hg.mono' hf h,?_⟩
  rw [← toReal_eLpNorm hf,← toReal_eLpNorm hg.aestronglyMeasurable]
  exact ENNReal.toReal_mono hg.eLpNorm_ne_top (eLpNorm_mono_ae_real h)

theorem lpNorm_sqrt_nonneg_nat {f : Ω → ℝ} {k : ℕ} (hk : 0<k)
    (hf : MemLp f k μ) (h0 : ∀ ω, 0 ≤ f ω) :
    MemLp (fun ω => Real.sqrt (f ω)) ((2*k:ℕ):ℝ≥0∞) μ ∧
      lpNorm (fun ω => Real.sqrt (f ω)) ((2*k:ℕ):ℝ≥0∞) μ =
        Real.sqrt (lpNorm f k μ) := by
  have hm := hf.norm_rpow_div (1/2:ℝ≥0∞)
  have he : (k:ℝ≥0∞)/(1/2) = ((2*k:ℕ):ℝ≥0∞) := by
    rw [div_eq_mul_inv,ENNReal.inv_div (Or.inl (by simp)) (Or.inl (by simp)),Nat.cast_mul]
    norm_num [mul_comm]
  rw [he] at hm
  have hm' : MemLp (fun ω => Real.sqrt (f ω)) ((2*k:ℕ):ℝ≥0∞) μ := by
    simpa only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat,
      Real.norm_eq_abs, abs_of_nonneg (h0 _),Real.sqrt_eq_rpow] using hm
  refine ⟨hm',?_⟩
  have hs := (lpNorm_sq_eq_double hk hm').2
  simp only [Real.sq_sqrt (h0 _)] at hs
  change lpNorm f k μ = _ at hs
  rw [hs,Real.sqrt_sq lpNorm_nonneg]


theorem lpNorm_indicator_one_nat (A : Set Ω) (hA : MeasurableSet A) {n : ℕ} (hn : 0<n) :
    MemLp (A.indicator (fun _ => (1:ℝ))) n μ ∧
    lpNorm (A.indicator (fun _ => (1:ℝ))) n μ=(μ.real A)^(1/(n:ℝ)) := by
  have hm := memLp_indicator_const (μ:=μ) (n:ℝ≥0∞) hA (1:ℝ) (Or.inr (measure_ne_top _ _))
  refine ⟨hm,?_⟩
  rw [← toReal_eLpNorm hm.aestronglyMeasurable,
    eLpNorm_indicator_const hA (by exact_mod_cast hn.ne') (by simp),
    ENNReal.toReal_mul,← ENNReal.toReal_rpow,measureReal_def]
  simp

/-- Hölder's inequality for a random variable restricted to an event. -/
theorem lpNorm_indicator_le_double {f : Ω → ℝ} {k : ℕ} (hk : 0<k)
    (hf : MemLp f ((2*k:ℕ):ℝ≥0∞) μ) (A : Set Ω) (hA : MeasurableSet A) :
    MemLp (A.indicator f) k μ ∧
      lpNorm (A.indicator f) k μ ≤
        lpNorm f ((2*k:ℕ):ℝ≥0∞) μ * (μ.real A)^(1/(2*(k:ℝ))) := by
  have hi := lpNorm_indicator_one_nat (μ:=μ) A hA (show 0<2*k by omega)
  have h := lpNorm_product_le_of_double hk hf hi.1
  have he : (fun ω => f ω * A.indicator (fun _ => (1:ℝ)) ω) = A.indicator f := by
    funext ω
    by_cases hw : ω∈A <;> simp [Set.indicator_of_mem,Set.indicator_of_notMem,hw]
  rw [he,hi.2] at h
  push_cast only [Nat.cast_mul,Nat.cast_ofNat] at h ⊢
  exact h

/-- A uniform moment bound from a better estimate off an exceptional event. -/
theorem lpNorm_exceptional_le {M X Y : Ω → ℝ} {k : ℕ} (hk : 0<k)
    (hM : AEStronglyMeasurable M μ) (hM0 : ∀ ω, 0≤M ω)
    (hX : MemLp X k μ) (hX0 : ∀ ω, 0≤X ω)
    (hY : MemLp Y ((2*k:ℕ):ℝ≥0∞) μ) (_hY0 : ∀ ω, 0≤Y ω)
    (A : Set Ω) (hA : MeasurableSet A)
    (hgood : ∀ᵐ ω ∂μ, ω∉A → M ω≤X ω)
    (hbad : ∀ᵐ ω ∂μ, ω∈A → M ω≤Y ω) :
    MemLp M k μ ∧ lpNorm M k μ≤lpNorm X k μ +
      lpNorm Y ((2*k:ℕ):ℝ≥0∞) μ*(μ.real A)^(1/(2*(k:ℝ))) := by
  have hi := lpNorm_indicator_le_double hk hY A hA
  have hsum : MemLp (X+A.indicator Y) k μ := hX.add hi.1
  have hle : ∀ᵐ ω ∂μ, ‖M ω‖≤(X+A.indicator Y) ω := by
    filter_upwards [hgood,hbad] with ω hg hb
    rw [Real.norm_eq_abs,abs_of_nonneg (hM0 ω),Pi.add_apply]
    by_cases hw : ω∈A
    · rw [Set.indicator_of_mem hw]
      exact (hb hw).trans (le_add_of_nonneg_left (hX0 ω))
    · rw [Set.indicator_of_notMem hw,add_zero]
      exact hg hw
  have h := lpNorm_mono_ae_real hM hsum hle
  exact ⟨h.1,h.2.trans ((lpNorm_add_le hX (by exact_mod_cast hk)).trans (add_le_add_right hi.2 _))⟩

end OrientedLines
