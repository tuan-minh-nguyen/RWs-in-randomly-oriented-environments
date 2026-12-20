module

public import OrientedLines.Analysis.PolynomialCoefficients
public import OrientedLines.Analysis.BoundedSeriesMoments
public import OrientedLines.Analysis.IndependentMoments

/-! # Dimension-independent moments of polynomials of sub-Gaussian variables -/

@[expose] public section
namespace OrientedLines.Analysis
open MeasureTheory ProbabilityTheory Finset MvPolynomial
open scoped ENNReal NNReal Topology
variable {Ω K : Type*} [MeasurableSpace Ω] [Fintype K] [DecidableEq K] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [Fintype K] in
theorem coeffAbsSum_pow_le (p : MvPolynomial K ℝ) (n : ℕ) :
    coeffAbsSum (p^n)≤coeffAbsSum p^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact (coeffAbsSum_mul_le _ _).trans (mul_le_mul_of_nonneg_right ih (coeffAbsSum_nonneg _))

theorem lpNorm_polynomial_le_of_subgaussian (Z : Ω→K→ℝ) (hZ : ∀ j,HasSubgaussianMGF (fun ω => Z ω j) 1 μ)
    (p : MvPolynomial K ℝ) (d a k : ℕ) (hd : 1≤d) (hp : p.totalDegree≤d)
    (hk : 1≤k) {S : ℝ} (hS : 2≤S) (hdS : (d:ℝ)≤S) (hkS : (k:ℝ)≤S^2)
    (hES : Real.exp 2≤S) (hcoeff : coeffAbsSum p≤S^a) :
    MemLp (fun ω => eval (Z ω) p) (↑k:ℝ≥0∞) μ ∧
      lpNorm (fun ω => eval (Z ω) p) (↑k:ℝ≥0∞) μ≤S^(a+7*d) := by
  have hS₀ : 0<S := by linarith
  have hS₁ : 1≤S := by linarith
  let P := C (S^a)⁻¹*p
  have hP : P.totalDegree≤d := by
    have hh := totalDegree_mul (C ((S^a)⁻¹)) p
    simpa only [P,totalDegree_C,zero_add] using hh.trans (by simpa only [totalDegree_C,zero_add] using hp)
  have hPcoeff : coeffAbsSum P≤1 := by
    dsimp [P]
    rw [coeffAbsSum_C_mul,abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hcoeff (by positivity)).trans_eq (inv_mul_cancel₀ (by positivity))
  let m := d*k
  have hm : 1≤m := Nat.one_le_iff_ne_zero.mpr (by dsimp [m]; positivity)
  have hmS : (m:ℝ)≤S^3 := by
    dsimp [m]
    push_cast
    calc
      _ ≤ S*S^2 := mul_le_mul hdS hkS (by positivity) hS₀.le
      _ = _ := by ring
  have hdg : (P^k).totalDegree≤m := by
    calc
      _ ≤ k*P.totalDegree := totalDegree_pow P k
      _ ≤ _ := by dsimp [m]; rw [mul_comm d k]; exact Nat.mul_le_mul_left k hP
  have hpg : coeffAbsSum (P^k)≤1 :=
    (coeffAbsSum_pow_le P k).trans (by simpa using pow_le_pow_left₀ (coeffAbsSum_nonneg _) hPcoeff k)
  have hZm (j : K) : MemLp (fun ω => Z ω j) (↑(2*m):ℝ≥0∞) μ := by
    exact_mod_cast (hZ j).memLp ((2*m:ℕ):ℝ≥0)
  have hZa : AEStronglyMeasurable Z μ :=
    (aemeasurable_pi_lambda _ (fun j => (hZ j).aemeasurable)).aestronglyMeasurable
  have hM (j : K) : lpNorm (fun ω => Z ω j) (↑(2*m):ℝ≥0∞) μ≤S^3 := by
    have h := lpNorm_subgaussian_nat_le (hZ j) (k:=2*m) (by omega)
    refine h.trans ?_
    have h2m : (2*m:ℕ)≤S^4 := by
      push_cast
      nlinarith [mul_nonneg (show 0≤S^3 by positivity) (sub_nonneg.mpr hS)]
    have hsqrt : Real.sqrt ((1:ℝ≥0)*(2*m:ℕ):ℝ)≤S^2 := by
      apply Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
      push_cast
      rw [← pow_mul]
      convert h2m using 1 <;> norm_num
    calc
      _ ≤ S*S^2 := mul_le_mul hES hsqrt (by positivity) hS₀.le
      _ = _ := by ring
  have hI (j : K) : Integrable (fun ω => |Z ω j|^(2*m)) μ := by
    simpa only [Real.norm_eq_abs] using (hZm j).integrable_norm_pow (by omega)
  have hR (j : K) : ∫ ω,|Z ω j|^(2*m) ∂μ≤S^(6*m) := by
    have hh := pow_le_pow_left₀ lpNorm_nonneg (hM j) (2*m)
    rw [lpNorm_natCast_eq_integral_pow (by omega) (hZm j),← pow_mul] at hh
    convert hh using 1 <;> congr 1 <;> omega
  have hpoly := integral_sq_polynomial_le Z hZa (P^k) m hm hdg hpg (S^(6*m))
    (by positivity) hI hR
  have hpow : (fun ω => (eval (Z ω) (P^k))^2) = fun ω => |eval (Z ω) P|^(2*k) := by
    funext ω
    rw [map_pow,← pow_mul,show k*2=2*k by omega,(show Even (2*k) from even_two.mul_right k).pow_abs]
  rw [hpow] at hpoly
  have hmem : MemLp (fun ω => eval (Z ω) P) (↑(2*k):ℝ≥0∞) μ := by
    rw [← integrable_norm_rpow_iff ((MvPolynomial.continuous_eval P).comp_aestronglyMeasurable hZa)
      (by positivity) (by finiteness)]
    simpa only [Real.norm_eq_abs,ENNReal.toReal_natCast,Real.rpow_natCast] using hpoly.1
  have hm1 : (m:ℝ)+1≤S^4 := by
    nlinarith [mul_nonneg (show 0≤S^3 by positivity) (sub_nonneg.mpr hS),one_le_pow₀ hS₁ (n:=3)]
  have hnum : (m+1:ℝ)^(2*m-1)*(1+m*S^(6*m))≤S^(14*m) := by
    have hh : 1+(m:ℝ)*S^(6*m)≤S^(6*m+4) := by
      have hsn : 1≤S^(6*m) := one_le_pow₀ hS₁
      rw [pow_add]
      nlinarith [mul_le_mul_of_nonneg_right hm1 (show 0≤S^(6*m) by positivity),
        mul_nonneg (sub_nonneg.mpr hsn) (show 0≤(m:ℝ) by positivity)]
    calc
      _ ≤ (S^4)^(2*m-1)*S^(6*m+4) := by gcongr
      _ = S^(4*(2*m-1)+(6*m+4)) := by rw [← pow_mul,← pow_add]
      _ = _ := by congr 1; omega
  have hN : lpNorm (fun ω => eval (Z ω) P) (↑(2*k):ℝ≥0∞) μ≤S^(7*d) := by
    apply (pow_le_pow_iff_left₀ lpNorm_nonneg (by positivity) (by omega : 2*k≠0)).mp
    rw [lpNorm_natCast_eq_integral_pow (by omega) hmem,← pow_mul]
    exact (hpoly.2.trans hnum).trans_eq (by dsimp [m]; congr 1; ring)
  have hmem' : MemLp (fun ω => eval (Z ω) P) (↑k:ℝ≥0∞) μ :=
    hmem.mono_exponent (by exact_mod_cast (show k≤2*k by omega))
  have hN' : lpNorm (fun ω => eval (Z ω) P) (↑k:ℝ≥0∞) μ≤S^(7*d) := by
    rw [← toReal_eLpNorm hmem'.aestronglyMeasurable]
    refine (ENNReal.toReal_mono hmem.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (by exact_mod_cast (show k≤2*k by omega)) hmem'.aestronglyMeasurable)).trans ?_
    rw [toReal_eLpNorm hmem.aestronglyMeasurable]
    exact hN
  have heq : (fun ω => eval (Z ω) p)= (S^a) • (fun ω => eval (Z ω) P) := by
    funext ω
    simp only [P,map_mul,eval_C,Pi.smul_apply,smul_eq_mul]
    field_simp
  rw [heq]
  refine ⟨hmem'.const_smul _,?_⟩
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg (by positivity),pow_add]
  exact mul_le_mul_of_nonneg_left hN' (by positivity)
end OrientedLines.Analysis
