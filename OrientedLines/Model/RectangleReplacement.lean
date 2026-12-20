module

public import OrientedLines.Model.RectangleConcentration
public import OrientedLines.Model.LineCenteredComparison
public import OrientedLines.Analysis.PolynomialMoments

/-! # Dependent polynomial weights in rectangle concentration -/

@[expose] public section
namespace OrientedLines
open MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal
variable {Ω Ξ J : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
  [Fintype J] [Nonempty J] {μ : Measure Ω} {ρ : Measure Ξ}
  [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ]

noncomputable def dependentCenteredAverage (X W : J→Ω→ℝ) (μ : Measure Ω) (ω : Ω) : ℝ :=
  (Fintype.card J : ℝ)⁻¹ * ∑ j, (X j ω-∫ e,X j e ∂μ)*W j ω

omit [IsProbabilityMeasure μ] in
theorem integral_prod_of_memLp_nat {n : ℕ} (hn : 0<n) (f : Fin n→Ω→ℝ)
    (hf : ∀ j, MemLp (f j) (↑n:ℝ≥0∞) μ) :
    Integrable (fun ω => ∏ j,f j ω) μ := by
  have h := MemLp.prod' (s := (Finset.univ : Finset (Fin n)))
    (p := fun _ => (n : ℝ≥0∞)) (f := f) fun i _ => hf i
  have hexp : (∑ i : Fin n, (n : ℝ≥0∞)⁻¹)⁻¹ = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ENNReal.mul_inv_cancel]
    · simp
    · exact_mod_cast hn.ne'
    · simp
  rw [hexp, memLp_one_iff_integrable] at h
  exact h

/-- Uniform comparison of the moments of each tuple gives the same
comparison of the even moments of the two normalized spatial averages. -/
theorem abs_integral_average_pow_sub_le {n : ℕ} (hn : 0<n)
    (X W : J→Ω→ℝ) (W' : J→Ξ→ℝ)
    (hX : ∀ j,MemLp (X j) (↑(2*n):ℝ≥0∞) μ)
    (hW : ∀ j,MemLp (W j) (↑(2*n):ℝ≥0∞) μ)
    (hW' : ∀ j,MemLp (W' j) (↑n:ℝ≥0∞) ρ)
    {δ : ℝ} (_hδ : 0≤δ)
    (hcomp : ∀ f : Fin n→J,
      |(∫ ω, (∏ i,(X (f i) ω-∫ e,X (f i) e ∂μ))*∏ i,W (f i) ω ∂μ)-
        (∫ ω, ∏ i,(X (f i) ω-∫ e,X (f i) e ∂μ) ∂μ)*(∫ z,∏ i,W' (f i) z ∂ρ)|≤δ) :
    |(∫ ω,(dependentCenteredAverage X W μ ω)^n ∂μ)-
      (∫ z,(centeredWeightedAverage X W' μ z)^n ∂(μ.prod ρ))|≤δ := by
  classical
  let Y := fun j ω => X j ω-∫ e,X j e ∂μ
  let A := fun j ω => Y j ω*W j ω
  let A' := fun j (z : Ω×Ξ) => Y j z.1*W' j z.2
  have hy (j : J) : MemLp (Y j) (↑(2*n):ℝ≥0∞) μ := (hX j).sub (memLp_const _)
  have hy' (j : J) : MemLp (Y j) (↑n:ℝ≥0∞) μ :=
    (hy j).mono_exponent (by exact_mod_cast (show n≤2*n by omega))
  have hm (j : J) : MemLp (A j) (↑n:ℝ≥0∞) μ :=
    (lpNorm_product_le_of_double hn (hy j) (hW j)).1
  have hm' (j : J) : MemLp (A' j) (↑n:ℝ≥0∞) (μ.prod ρ) :=
    (memLp_lpNorm_mul_prod hn (hy' j) (hW' j)).1
  have hi (f : Fin n→J) : Integrable (fun ω => ∏ i,A (f i) ω) μ :=
    integral_prod_of_memLp_nat hn _ fun i => hm (f i)
  have hi' (f : Fin n→J) : Integrable (fun z => ∏ i,A' (f i) z) (μ.prod ρ) :=
    integral_prod_of_memLp_nat hn _ fun i => hm' (f i)
  have he (f : Fin n→J) : |(∫ ω,∏ i,A (f i) ω ∂μ)-
      (∫ z,∏ i,A' (f i) z ∂(μ.prod ρ))|≤δ := by
    simp only [A,A',prod_mul_distrib]
    rw [integral_prod_mul (μ:=μ) (ν:=ρ) (fun ω => ∏ i,Y (f i) ω) (fun z => ∏ i,W' (f i) z)]
    exact hcomp f
  let M := (Fintype.card J : ℝ)
  have hM : 0<M := by dsimp [M]; exact_mod_cast Fintype.card_pos
  have hde : (fun ω => (dependentCenteredAverage X W μ ω)^n) =
      fun ω => M⁻¹^n * ∑ f : Fin n→J,∏ i,A (f i) ω := by
    funext ω
    simp only [dependentCenteredAverage,M,mul_pow,Fintype.sum_pow]
    rfl
  have hinde : (fun z => (centeredWeightedAverage X W' μ z)^n) =
      fun z => M⁻¹^n * ∑ f : Fin n→J,∏ i,A' (f i) z := by
    funext z
    simp only [centeredWeightedAverage,M,mul_pow,Fintype.sum_pow]
    rfl
  rw [hde,hinde,integral_const_mul,integral_const_mul,
    integral_finsetSum _ (fun f _ => hi f),integral_finsetSum _ (fun f _ => hi' f),
    ← mul_sub,← sum_sub_distrib,abs_mul,abs_of_nonneg (by positivity)]
  calc
    _ ≤ M⁻¹^n * ∑ f : Fin n→J,|(∫ ω,∏ i,A (f i) ω ∂μ)-
      (∫ z,∏ i,A' (f i) z ∂(μ.prod ρ))| := mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ M⁻¹^n*∑ _ : Fin n→J,δ := mul_le_mul_of_nonneg_left (sum_le_sum fun f _ => he f) (by positivity)
    _ = δ := by
      simp only [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,nsmul_eq_mul,Nat.cast_pow]
      change M⁻¹^n*(M^n*δ)=δ
      rw [← mul_assoc,← mul_pow,inv_mul_cancel₀ hM.ne',one_pow,one_mul]
end OrientedLines

namespace OrientedLines
open scoped NNReal ENNReal
/-- The lower cutoff estimate absorbs an arbitrary polynomial error in
logarithmic moment orders. -/
theorem rectangle_replacement_absorb (K c : ℝ) (hK : 0<K) (hc : 0<c)
    (a b : ℕ) :
    ∃ S₀ : ℝ, 2≤S₀ ∧ ∀ (S R : ℝ) (hS : S₀≤S) (hR : 1≤R)
      (hRange : c*S^(3/2:ℝ)≤1+Real.log R) (n : ℕ) (hn : 1≤n)
      (hnS : (n:ℝ)≤K*Real.log S),
      S^(a*n)*R^(-(1:ℝ)/(n+1))≤1/S^(b*n) := by
  let C := 1+64*(a+b:ℝ)*K*(K+1)
  let S₀ := max 2 ((2*C/c)^2)
  refine ⟨S₀,le_max_left _ _,?_⟩
  intro S R hS hR hRange n hn hnS
  have hS2 : 2≤S := (le_max_left _ _).trans hS
  have hS₁ : 1≤S := by linarith
  have hS₀ : 0<S := by linarith
  have hL : 0≤Real.log S := Real.log_nonneg hS₁
  have hR₀ : 0<R := by linarith
  have hC : 1≤C := by dsimp [C]; linarith [show 0≤64*(a+b:ℝ)*K*(K+1) by positivity]
  have hCd : 2*C/c≤Real.sqrt S := by
    have hh : (2*C/c)^2≤S := (le_max_right _ _).trans hS
    exact Real.le_sqrt_of_sq_le hh
  let t := S^(1/4:ℝ)
  have ht : 1≤t := Real.one_le_rpow hS₁ (by norm_num)
  have ht₀ : 0<t := by linarith
  have ht4 : t^4=S := by
    dsimp [t]
    rw [← Real.rpow_natCast,← Real.rpow_mul hS₀.le]
    norm_num
  have ht2 : t^2=Real.sqrt S := by
    dsimp [t]
    rw [← Real.rpow_natCast,← Real.rpow_mul hS₀.le,Real.sqrt_eq_rpow]
    norm_num
  have ht6 : t^6=S^(3/2:ℝ) := by
    dsimp [t]
    rw [← Real.rpow_natCast,← Real.rpow_mul hS₀.le]
    norm_num
  have hlog : Real.log S≤4*t := by
    have hh := Real.log_le_sub_one_of_pos ht₀
    dsimp [t] at hh
    rw [Real.log_rpow hS₀] at hh
    linarith
  have hn' : (n:ℝ)≤(4*K)*t := by
    have hh := mul_le_mul_of_nonneg_left hlog hK.le
    linarith
  have hn'' : (n:ℝ)+1≤(4*(K+1))*t := by
    nlinarith
  have hsum : (a+b:ℝ)*(n:ℝ)*((n:ℝ)+1)*Real.log S≤(C-1)*t^3 := by
    calc
      _ ≤ (a+b:ℝ)*((4*K)*t)*((4*(K+1))*t)*(4*t) := by gcongr
      _ = _ := by dsimp [C]; ring
  have hcT : 2*C≤c*t^2 := by
    rw [ht2]
    simpa only [mul_comm c] using (div_le_iff₀ hc).mp hCd
  have ht3 : 1≤t^3 := one_le_pow₀ ht
  have hct : 2*C*t^3≤c*t^6 := by
    calc
      _ ≤ c*t^2*t^3 := mul_le_mul_of_nonneg_right hcT (by positivity)
      _ ≤ c*t^6 := by
        rw [mul_assoc,← pow_add]
        norm_num
        gcongr
        omega
  have hbudget : (a+b:ℝ)*(n:ℝ)*((n:ℝ)+1)*Real.log S≤Real.log R := by
    rw [← ht6] at hRange
    nlinarith only [hsum,hct,hRange,ht3,hC,mul_nonneg (sub_nonneg.mpr hC) (sub_nonneg.mpr ht3)]
  have hn₀ : 0<(n:ℝ)+1 := by positivity
  have hExp : ((a:ℝ)*(n:ℝ))*Real.log S + (-(1:ℝ)/((n:ℝ)+1))*Real.log R ≤
      -((b:ℝ)*(n:ℝ))*Real.log S := by
    apply (le_of_mul_le_mul_right _ hn₀)
    field_simp
    linarith only [hbudget]
  calc
    _ = Real.exp (((a:ℝ)*(n:ℝ))*Real.log S + (-(1:ℝ)/((n:ℝ)+1))*Real.log R) := by
      rw [Real.exp_add,← Real.rpow_natCast,Real.rpow_def_of_pos hS₀,Real.rpow_def_of_pos hR₀]
      push_cast
      congr 1 <;> congr 1 <;> ring
    _ ≤ Real.exp (-((b:ℝ)*(n:ℝ))*Real.log S) := Real.exp_le_exp.mpr hExp
    _ = _ := by
      rw [one_div,← Real.rpow_natCast,← Real.rpow_neg hS₀.le,Real.rpow_def_of_pos hS₀]
      push_cast
      congr 1
      ring

end OrientedLines

namespace OrientedLines
open scoped ENNReal NNReal
/-- A polynomial coefficient bound and the cell-centering normalization
can be absorbed into a single power at each tuple length. -/
theorem rectangle_comparison_prefactor_le (S : ℝ) (hS : 100000000≤S)
    (a b d n : ℕ) (hn : 1≤n) (hd : 1≤d)
    (hdS : (d:ℝ)+2≤S) (hnS : (n:ℝ)≤S^2) :
    S^((a+b)*n)*(100000000*(n+d*n+1:ℝ)^2*S^4)^(300*(n+d*n+1)) ≤
      S^((a+b+3300*(d+2))*n) := by
  have hS₁ : 1≤S := by linarith
  have hS₀ : 0≤S := by linarith
  have hW : (n+d*n+1:ℝ)≤S^3 := by
    have hnr : (1:ℝ)≤n := by exact_mod_cast hn
    calc
      _ ≤ ((d:ℝ)+2)*n := by nlinarith
      _ ≤ S*S^2 := mul_le_mul hdS hnS (by positivity) hS₀
      _ = _ := by ring
  have hU : 100000000*(n+d*n+1:ℝ)^2*S^4≤S^11 := by
    calc
      _ ≤ S*(S^3)^2*S^4 := by gcongr
      _ = _ := by ring
  have hE : 11*(300*(n+d*n+1))≤3300*(d+2)*n := by
    have h : 1≤n := hn
    nlinarith
  calc
    _ ≤ S^((a+b)*n)*(S^11)^(300*(n+d*n+1)) := by gcongr
    _ = S^((a+b)*n+11*(300*(n+d*n+1))) := by rw [← pow_mul,← pow_add]
    _ ≤ S^((a+b)*n+3300*(d+2)*n) := pow_le_pow_right₀ hS₁ (Nat.add_le_add_left hE _)
    _ = _ := by congr 1; ring

end OrientedLines
