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

namespace OrientedLines
open MeasureTheory ProbabilityTheory Filter Finset
open scoped NNReal ENNReal Topology
variable {dfix : ℕ} {K : Type*} [Fintype K] [DecidableEq K]
theorem hasSubgaussianMGF_lineField_unit (a : lp (fun _ : LineIndex dfix => ℝ) 2)
    (ha : ‖a‖^2≤1) : HasSubgaussianMGF (lineField dfix a) 1 (environmentLaw dfix) := by
  have h := hasSubgaussianMGF_lineField a
  refine ⟨h.integrable_exp_mul,fun t => (h.mgf_le t).trans (Real.exp_le_exp.mpr ?_)⟩
  change ‖a‖^2*t^2/2≤1*t^2/2
  nlinarith [mul_le_mul_of_nonneg_right ha (sq_nonneg t)]

omit [DecidableEq K] in
theorem hasSubgaussianMGF_gaussian_line_coarse
    (e : ℕ ≃ LineIndex dfix) (a : K → lp (fun _ : LineIndex dfix => ℝ) 2)
    (ha : ∀ k,‖a k‖^2≤1) (G : (ℕ→ℝ)→K→ℝ)
    (hGt : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
        (fun N z k => ∑ b∈range N,a k (e b)*z b) atTop G)
    (hLaw : HasGaussianLaw G (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)) (j : K) :
    HasSubgaussianMGF (fun z => G z j) 1 (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1) := by
  let ρ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
  let X := fun b (z : ℕ→ℝ) => z b
  have hI : iIndepFun X ρ := iIndepFun_infinitePi (X:=fun _ => id) fun _ => measurable_id
  have hX (b : ℕ) : HasSubgaussianMGF (X b) 1 ρ :=
    hasSubgaussianMGF_infinite_iid_coord (gaussianReal 0 1) id measurable_id hasSubgaussianMGF_standard_gaussian b
  let A := fun k b => a k (e b)
  have hN (N : ℕ) (k : K) : HasSubgaussianMGF (fun z => ∑ b∈range N,A k b*X b z) 1 ρ := by
    have h := hasSubgaussianMGF_weighted_partial X hI hX (A k) N
    have hle := ((hasSum_sq_lineCoeffs_nat e (a k)).summable.sum_le_tsum (range N) fun b _ => sq_nonneg (A k b)).trans
      ((hasSum_sq_lineCoeffs_nat e (a k)).tsum_eq.le.trans (ha k))
    refine ⟨h.integrable_exp_mul,fun t => (h.mgf_le t).trans (Real.exp_le_exp.mpr ?_)⟩
    push_cast
    simp only [Real.norm_eq_abs,sq_abs]
    change (∑ b∈range N,(A k b)^2)*t^2/2≤1*t^2/2
    nlinarith [mul_le_mul_of_nonneg_right hle (sq_nonneg t)]
  have hmeas (N : ℕ) : AEStronglyMeasurable (fun z => fun k => ∑ b∈range N,A k b*X b z) ρ :=
    (aemeasurable_pi_lambda _ (fun k => (hN N k).aemeasurable)).aestronglyMeasurable
  have ht := tendstoInMeasure_continuous_comp hmeas hGt (fun z => z j) (continuous_apply j)
  exact hasSubgaussianMGF_of_tendstoInMeasure_uniform
    ((continuous_apply j).comp_aestronglyMeasurable hLaw.aemeasurable.aestronglyMeasurable) (fun N => hN N j) ht
end OrientedLines

namespace OrientedLines
open Analysis Discrete MeasureTheory Finset
open scoped ENNReal NNReal
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
theorem norm_sq_cutoff_multipliers_coarse_le
    {dfix : ℕ} {S ν H r : ℝ}
    (hν : 1≤ν) (hS : ν≤S) (hH : 0≤H) (hr : 0<r) (hr1 : r≤1)
    (hRange : if dfix=2 then Real.log (5/r)≤H*Real.sqrt ν*S*Real.sqrt S
      else Real.log (5/r)≤H*S^2) :
    let a := fun j : Axis => if j.val<dfix then S else ν
    let K := fun i : OrientedAxis dfix => ballComplCutoff (T:=2*Real.pi)
      (σ:=fun j : {j : Axis // j≠i.1} => a j.val)
      (fun j => by change 0 < (if j.val.val<dfix then S else ν); split <;> linarith) hr
    let m : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
    ∀ i j, ‖m i j‖^2≤Real.pi*H*S^3/8 := by
  dsimp only
  let a := fun j : Axis => if j.val<dfix then S else ν
  let σ := fun (i : OrientedAxis dfix) (j : {j : Axis // j≠i.1}) => a j.val
  have hσ (i : OrientedAxis dfix) (j : {j : Axis // j≠i.1}) : 0<σ i j := by dsimp [σ,a]; split <;> linarith
  let K := fun i => ballComplCutoff (T:=2*Real.pi) (hσ i) hr
  let m : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
  have hν0 : 0<ν := by linarith
  have hS0 : 0<S := by linarith
  have ha (j : Axis) : 0<a j := by dsimp [a]; split <;> linarith
  intro i j
  have h := norm_sq_ballComplCutLp_anisotropic_le (card_transverse_axes i.1) (hσ i) hr (by linarith : r≤5) j
  change ‖m i j‖^2≤_ at h
  have hσ₁ (k : {j : Axis // j ≠ i.1}) : 1≤σ i k := by dsimp [σ,a]; split <;> linarith
  have hσS (k : {j : Axis // j ≠ i.1}) : σ i k≤S := by dsimp [σ,a]; split <;> linarith
  have hprod : 1≤∏ k,σ i k := by
    simpa using (Finset.prod_le_prod (s:=univ) (f:=fun _ : {j : Axis // j≠i.1} => (1:ℝ)) (g:=σ i) (fun _ _ => zero_le_one) (fun k _ => hσ₁ k))
  have hsqrt : 1≤Real.sqrt (∏ k,σ i k) := by
    apply (Real.le_sqrt (by norm_num) (by linarith)).mpr
    simpa using hprod
  have hlog : Real.log (5/r)≤H*S^2 := by
    split at hRange
    · refine hRange.trans ?_
      have hs : Real.sqrt ν≤Real.sqrt S := Real.sqrt_le_sqrt hS
      calc
        _ ≤ H*Real.sqrt S*S*Real.sqrt S := by gcongr
        _ = _ := by rw [show H*Real.sqrt S*S*Real.sqrt S=H*S*(Real.sqrt S)^2 by ring,Real.sq_sqrt hS0.le]; ring
    · exact hRange
  have hlog₀ : 0≤Real.log (5/r) := Real.log_nonneg (by rw [le_div_iff₀ hr]; linarith)
  have hpi : 0<Real.pi := Real.pi_pos
  refine h.trans ?_
  calc
    _ ≤ (S/(8*Real.pi*1))*Real.pi^2*(H*S^2) := by
      gcongr
      exact hσS j
    _ = _ := by field_simp
end OrientedLines

namespace OrientedLines
open MeasureTheory
open scoped ENNReal
variable {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] {μ : Measure Ω} {ρ : Measure Ξ}
/-- A stronger independent bound and an equally small moment error
give the desired even-order norm bound. -/
theorem lpNorm_le_of_even_comparison (f : Ω→ℝ) (g : Ξ→ℝ)
    (n N : ℕ) (hn : 1≤n) (heven : Even n)
    (hf : MemLp f (↑n:ℝ≥0∞) μ) (hg : MemLp g (↑n:ℝ≥0∞) ρ)
    {S : ℝ} (hS : 2≤S) (hind : lpNorm g (↑n:ℝ≥0∞) ρ≤1/S^(N+1))
    (hcomp : |(∫ ω,f ω^n ∂μ)-(∫ z,g z^n ∂ρ)|≤1/S^((N+1)*n)) :
    lpNorm f (↑n:ℝ≥0∞) μ≤1/S^N := by
  have hS0 : 0<S := by linarith
  have hS1 : 1≤S := by linarith
  have hF := lpNorm_natCast_eq_integral_pow hn hf
  have hG := lpNorm_natCast_eq_integral_pow hn hg
  simp_rw [heven.pow_abs] at hF hG
  rw [← hF,← hG] at hcomp
  apply (pow_le_pow_iff_left₀ lpNorm_nonneg (by positivity) (by omega : n≠0)).mp
  have hi := pow_le_pow_left₀ lpNorm_nonneg hind n
  rw [div_pow,one_pow,← pow_mul] at hi
  have hd := le_trans (le_abs_self _) hcomp
  calc
    _ ≤ 2*(1/S^((N+1)*n)) := by linarith
    _ ≤ (1/S^N)^n := by
      rw [div_pow,one_pow,← pow_mul]
      -- use the stronger bound with one more power of S
      have hh : 2≤S^n := hS.trans (by simpa only [pow_one] using pow_le_pow_right₀ hS1 hn)
      have he : S^((N+1)*n)=S^(N*n)*S^n := by rw [←pow_add]; congr 1; ring
      rw [he]
      have hP : 0<S^(N*n) := by positivity
      have hQ : 0<S^n := by positivity
      apply (le_div_iff₀ hP).2
      field_simp
      nlinarith only [hh]
end OrientedLines

namespace OrientedLines
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial
open scoped ENNReal NNReal Topology RealInnerProductSpace
open Analysis Discrete
variable {dfix : ℕ} {T : ℝ} [Fact (0<T)] {K : Type*} [Fintype K] [DecidableEq K]
variable {J : Type*}
set_option maxHeartbeats 2000000
/-- Comparison of one product of centered cell observables and polynomial
weights, with the centering and polynomial normalization restored. -/
theorem abs_line_tuple_replacement
    {n : ℕ} (hn : 1≤n) (e : ℕ ≃ LineIndex dfix) (m₀ : StreamMultipliers dfix T)
    (U : J→Box 3) (hU : ∀ j,0<(U j).volume) {ν : ℝ} (hν : 1≤ν)
    {V : ℝ} (hV : 0≤V) (hm₀ : ∀ i j,‖m₀ i j‖^2≤V)
    {I : J→Type} [∀ j,Fintype (I j)] [∀ j,DecidableEq (I j)]
    (a₀ : Axis→ℝ) (p₀ q₀ : (j : J)→I j→Axis→ℝ)
    (hc : ∀ j,∑ l,((∑ i,p₀ j l i^2)+(∑ i,q₀ j l i^2))≤1)
    (a : K → lp (fun _ : LineIndex dfix => ℝ) 2)
    (hA₂ : ∀ k,‖a k‖^2≤1) {η : ℝ} (hη : 0≤η)
    (hA : ∀ k b,|a k b|≤η) (hcancel : ∀ k x i j,⟪a k,streamLineCoeffs m₀ x i j⟫=0)
    (p : J→MvPolynomial K ℝ) (d b₀ b₁ : ℕ) (hd : 1≤d) (hp : ∀ j,(p j).totalDegree≤d)
    (B : (j : J) → ResponseDirectSum (fun _ : I j => (U j).ResponseSpace) →L[ℝ]
      ResponseDirectSum (fun _ : I j => (U j).ResponseSpace))
    (hB : ∀ j,‖B j‖≤1) (hsym : ∀ j x y,⟪B j x,y⟫=⟪x,B j y⟫)
    (R₀ A₀ S : ℝ) (hR₀ : 1≤R₀) (hA₀ : 0≤A₀) (hηR : η≤A₀/R₀)
    (hS : 100000000≤S) (hνS : ν≤S) (hVS : V≤S) (hAS : A₀≤S)
    (ha₀ : ∀ i,1≤a₀ i ∧ a₀ i≤S) (hcoeff : ∀ j,coeffAbsSum (p j)≤S^b₀)
    (hdS : (d:ℝ)+2≤S) (hnS : (n:ℝ)≤S^2)
    (c : J→ℝ) (hcS : ∀ j,1+|c j|≤S^b₁)
    (G : (ℕ→ℝ)→K→ℝ)
    (hGt : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
      (fun N z k => ∑ b∈range N,a k (e b)*z b) atTop G)
    (f : Fin n→J) :
    let μ := environmentLaw dfix
    let ρ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
    let Z := fun (ω : Environment dfix) k => lineField dfix (a k) ω
    let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m₀ i j)))
    let P : (j : J)→I j→Datum 3 := fun j l =>
      (fun i => p₀ j l i/Real.sqrt (a₀ i),fun i => Real.sqrt (a₀ i)*q₀ j l i)
    let Y := fun j ω => WithLp.toLp 2 (fun l => transformedMinimizer
      ((U j).responseVariations ν) ((U j).responseBase ν (P j l))
      (1+(U j).responseCoefficient ν (κ ω)))
    let X := fun j ω => ⟪Y j ω,B j (Y j ω)⟫
    |(∫ ω,(∏ i,(X (f i) ω-c (f i)))*∏ i,eval (Z ω) (p (f i)) ∂μ)-
      (∫ ω,∏ i,(X (f i) ω-c (f i)) ∂μ)*(∫ z,∏ i,eval (G z) (p (f i)) ∂ρ)|≤
      S^((b₀+b₁+3300*(d+2))*n)*R₀^(-(1:ℝ)/(n+1)) := by
  classical
  dsimp only
  let μ := environmentLaw dfix
  let ρ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
  let Z := fun (ω : Environment dfix) k => lineField dfix (a k) ω
  let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m₀ i j)))
  let P : (j : J)→I j→Datum 3 := fun j l =>
    (fun i => p₀ j l i/Real.sqrt (a₀ i),fun i => Real.sqrt (a₀ i)*q₀ j l i)
  let Y := fun j ω => WithLp.toLp 2 (fun l => transformedMinimizer
    ((U j).responseVariations ν) ((U j).responseBase ν (P j l))
    (1+(U j).responseCoefficient ν (κ ω)))
  let X := fun j ω => ⟪Y j ω,B j (Y j ω)⟫
  have hS₀ : 0<S := by linarith
  let pprod := ∏ i,p (f i)
  let L := S^(b₀*n)
  let pnorm := C L⁻¹*pprod
  have hL : 0<L := by dsimp [L]; positivity
  have hdeg : pprod.totalDegree≤d*n := by
    calc
      _ ≤ ∑ i,(p (f i)).totalDegree := totalDegree_prod_le univ _
      _ ≤ ∑ _ : Fin n,d := sum_le_sum fun i _ => hp (f i)
      _ = _ := by simp [mul_comm]
  have hnormdeg : pnorm.totalDegree≤d*n := by
    have h := totalDegree_mul (C L⁻¹) pprod
    simpa only [pnorm,totalDegree_C,zero_add] using h.trans (by simpa only [totalDegree_C,zero_add] using hdeg)
  have hpc : coeffAbsSum pprod≤L := by
    calc
      _ ≤ ∏ i,coeffAbsSum (p (f i)) := coeffAbsSum_prod_le univ _
      _ ≤ ∏ _ : Fin n,S^b₀ := prod_le_prod (fun _ _ => coeffAbsSum_nonneg _) fun i _ => hcoeff (f i)
      _ = L := by simp [L,← pow_mul]
  have hpn : coeffAbsSum pnorm≤1 := by
    dsimp [pnorm]
    rw [coeffAbsSum_C_mul,abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hpc (by positivity)).trans_eq (inv_mul_cancel₀ hL.ne')
  have hY (j : J) (ω : Environment dfix) :
      transformedMinimizer (responseBlockVariations (fun _ : I j => (U j).ResponseSpace)
        (fun _ => (U j).responseVariations ν)) (WithLp.toLp 2 fun l => (U j).responseBase ν (P j l))
        (1+responseBlockOp (fun _ : I j => (U j).ResponseSpace) (fun _ => (U j).responseCoefficient ν (κ ω))) = Y j ω := by
    ext l
    rw [transformedMinimizer_responseBlock]
  have h := abs_joint_line_block_normalized_centered_response_rate_power hn e m₀ (fun i (_ : I (f i)) => U (f i))
    (fun i _ => hU (f i)) hν hV hm₀ a₀ (fun i => p₀ (f i)) (fun i => q₀ (f i)) (fun i => hc (f i))
    a hA₂ hη hA hcancel pnorm (d*n) (Nat.one_le_iff_ne_zero.mpr (by positivity)) hnormdeg hpn
    (fun i => B (f i)) (fun i => hB (f i)) (fun i => hsym (f i))
    R₀ A₀ S hR₀ hA₀ hηR (by linarith) hνS hVS hAS ha₀ (c ∘ f) G hGt
  dsimp only at h
  let F := fun ω => ∏ i,(X (f i) ω-c (f i))
  let Fnorm := fun ω => ∏ i,(X (f i) ω-c (f i))/(1+|c (f i)|)
  let T₀ := ∏ i : Fin n,(1+|c (f i)|)
  have hT : 0<T₀ := prod_pos fun _ _ => by positivity
  have hTS : T₀≤S^(b₁*n) := by
    calc
      _ ≤ ∏ _ : Fin n,S^b₁ := prod_le_prod (fun _ _ => by positivity) fun i _ => hcS (f i)
      _ = _ := by simp [← pow_mul]
  have hfNorm (ω : Environment dfix) : F ω = T₀*Fnorm ω := by
    dsimp [F,Fnorm,T₀]
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    field_simp
  have hcomp : |jointMomentDifference μ (fun ω => eval (Z ω) pnorm)
      (∫ z,eval (G z) pnorm ∂ρ) Fnorm|≤
      (100000000*(n+d*n+1:ℝ)^2*S^4)^(300*(n+d*n+1))*R₀^(-(1:ℝ)/(n+1)) := by
    have he : (fun ω : Environment dfix => ∏ j,
      (⟪transformedMinimizer (responseBlockVariations (fun _ : I (f j) => (U (f j)).ResponseSpace)
          (fun _ => (U (f j)).responseVariations ν)) (WithLp.toLp 2 fun l => (U (f j)).responseBase ν (P (f j) l))
          (1+responseBlockOp (fun _ : I (f j) => (U (f j)).ResponseSpace) (fun _ => (U (f j)).responseCoefficient ν (κ ω))),
        B (f j) (transformedMinimizer (responseBlockVariations (fun _ : I (f j) => (U (f j)).ResponseSpace)
          (fun _ => (U (f j)).responseVariations ν)) (WithLp.toLp 2 fun l => (U (f j)).responseBase ν (P (f j) l))
          (1+responseBlockOp (fun _ : I (f j) => (U (f j)).ResponseSpace) (fun _ => (U (f j)).responseCoefficient ν (κ ω))))⟫-c (f j))/(1+|c (f j)|)) =
      Fnorm := by
      funext ω
      simp only [hY,Fnorm,X]
    rw [← he]
    simpa only [Nat.cast_mul,Function.comp_apply] using h
  have hev (z : K→ℝ) : ∏ i,eval z (p (f i)) = L*eval z pnorm := by
    rw [show (∏ i,eval z (p (f i)))=eval z pprod from (map_prod (eval z) _ _).symm]
    simp only [pnorm,map_mul,eval_C]
    field_simp
  change |(∫ ω,F ω*∏ i,eval (Z ω) (p (f i)) ∂μ)-
    (∫ ω,F ω ∂μ)*(∫ z,∏ i,eval (G z) (p (f i)) ∂ρ)|≤_
  simp_rw [hfNorm,hev]
  have he : (∫ ω,T₀*Fnorm ω*(L*eval (Z ω) pnorm) ∂μ) =
      T₀*L*(∫ ω,Fnorm ω*eval (Z ω) pnorm ∂μ) := by
    simp_rw [show ∀ ω, T₀*Fnorm ω*(L*eval (Z ω) pnorm)=T₀*L*(Fnorm ω*eval (Z ω) pnorm) by intro ω; ring]
    rw [integral_const_mul]
  rw [he,integral_const_mul,integral_const_mul,
    show T₀*L*(∫ ω,Fnorm ω*eval (Z ω) pnorm ∂μ)-(T₀*(∫ ω,Fnorm ω ∂μ))*(L*(∫ z,eval (G z) pnorm ∂ρ))=
      T₀*L*jointMomentDifference μ (fun ω => eval (Z ω) pnorm) (∫ z,eval (G z) pnorm ∂ρ) Fnorm by
        unfold jointMomentDifference; ring,
    abs_mul,abs_of_pos (mul_pos hT hL)]
  calc
    _ ≤ T₀*L*((100000000*(n+d*n+1:ℝ)^2*S^4)^(300*(n+d*n+1))*R₀^(-(1:ℝ)/(n+1))) :=
      mul_le_mul_of_nonneg_left hcomp (by positivity)
    _ ≤ S^((b₀+b₁)*n)*((100000000*(n+d*n+1:ℝ)^2*S^4)^(300*(n+d*n+1))*R₀^(-(1:ℝ)/(n+1))) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc
        _ ≤ S^(b₁*n)*L := mul_le_mul_of_nonneg_right hTS hL.le
        _ = _ := by dsimp [L]; rw [← pow_add]; congr 1; ring
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (rectangle_comparison_prefactor_le S hS b₀ b₁ d n hn hd hdS hnS) (Real.rpow_nonneg (by linarith) _)
end OrientedLines

namespace OrientedLines
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial
open scoped ENNReal NNReal Topology RealInnerProductSpace
open Analysis Discrete
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 3000000
/-- The dependent-weight assertion of Proposition 3.3: polynomial weights in
the original line variables satisfy the same inverse-power bound at real
moment orders as independent Gaussian weights. -/
theorem exists_cutoff_rectangle_dependent_inverse_power
    (C₀ c₀ : ℝ) (hC₀ : 0<C₀) (hc₀ : 0<c₀)
    (d b₀ bη N₀ : ℕ) (hd : 1≤d) (K₁ : ℝ) (hK₁ : 0<K₁) :
    ∃ S₀ : ℝ, 2≤S₀ ∧ ∀ {K : Type*} [Fintype K] [DecidableEq K]
      {dfix : ℕ} (hdim : dfix=2 ∨ dfix=3) (e : ℕ ≃ LineIndex dfix)
      {U : Box 3} (P : Partition U) (M N R : ℕ) (hR : 2≤R)
      (hsize : ∀ k j,(P.cell k).size j=R)
      (hcorner : ∀ k j,(P.cell k).corner j=U.corner j+(R:ℤ)*(k j).val)
      (h0 : (P.grid 0).m=M) (h1 : (P.grid 1).m=M) (h2 : (P.grid 2).m=N)
      (β : ℝ) (hβ : 1≤β) (hrel : (N:ℝ)*β=M)
      (S ν : ℝ) (hν : 1≤ν) (hS : ν≤S) (hlarge : S₀≤S) (hβs : β≤2*Real.sqrt S)
      (hℓ : (R:ℝ)*S^(2*(b₀+7*d+17+(N₀+1)+2)+(b₀+7*d+17)+(N₀+1)+3)≤(M:ℝ)*R)
      (hRange : if dfix=2 then 1+Real.log (R:ℝ)≤C₀*Real.sqrt ν*S^(3/2:ℝ)
        else 1+Real.log (R:ℝ)≤C₀*S^2)
      (hRangeLower : c₀*S^(3/2:ℝ)≤1+Real.log (R:ℝ))
      (hr : 0<1/(R:ℝ)) (k₀ : ℝ) (hk₀ : 2≤k₀) (hk₁ : k₀≤K₁*Real.log S)
      {J : P.Index → Type} [∀ k,Fintype (J k)] [∀ k,DecidableEq (J k)]
      (p q : (k : P.Index) → J k → Axis→ℝ)
      (hc : ∀ k, ∑ j, ((∑ i,p k j i^2)+(∑ i,q k j i^2))≤1)
      (B : (k : P.Index) → ResponseDirectSum (fun _ : J k => (P.cell k).ResponseSpace) →L[ℝ]
        ResponseDirectSum (fun _ : J k => (P.cell k).ResponseSpace)) (hB : ∀ k, ‖B k‖≤1)
      (hsym : ∀ k x y,⟪B k x,y⟫=⟪x,B k y⟫)
      (ζ : K→lp (fun _ : LineIndex dfix => ℝ) 2)
      (hζ₂ : ∀ k,‖ζ k‖^2≤1) (hζ : ∀ k b,|ζ k b|≤S^bη/(R:ℝ))
      (poly : P.Index→MvPolynomial K ℝ) (hpoly : ∀ k,(poly k).totalDegree≤d)
      (hcoeff : ∀ k,coeffAbsSum (poly k)≤S^b₀),
      let a := fun j : Axis => if j.val<dfix then S else ν
      let K := fun i : OrientedAxis dfix => ballComplCutoff (T:=2*Real.pi)
        (σ:=fun j : {j : Axis // j≠i.1} => a j.val)
        (fun j => by change 0 < (if j.val.val<dfix then S else ν); split <;> linarith) hr
      let K₀ : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
      (∀ k x i j,⟪ζ k,streamLineCoeffs K₀ x i j⟫=0) →
      let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (K₀ i j)))
      let data : (k : P.Index) → J k → Datum 3 := fun k j =>
        (fun i => p k j i/Real.sqrt (a i),fun i => Real.sqrt (a i)*q k j i)
      let Y := fun k ω => WithLp.toLp 2 (fun j => transformedMinimizer
        ((P.cell k).responseVariations ν) ((P.cell k).responseBase ν (data k j))
        (1+(P.cell k).responseCoefficient ν (κ ω)))
      let X := fun k ω => ⟪Y k ω,B k (Y k ω)⟫
      let W := fun k (ω : Environment dfix) => eval (fun j => lineField dfix (ζ j) ω) (poly k)
      MemLp (dependentCenteredAverage X W (environmentLaw dfix)) (ENNReal.ofReal k₀) (environmentLaw dfix) ∧
      lpNorm (dependentCenteredAverage X W (environmentLaw dfix)) (ENNReal.ofReal k₀) (environmentLaw dfix)≤1/S^N₀ := by
  classical
  let L₀ := bη+4
  let a₁ := L₀*(b₀+4+3300*(d+2))
  obtain ⟨S₁,hS₁,hind⟩ := exists_cutoff_rectangle_inverse_power C₀ hC₀ (b₀+7*d) (N₀+1)
    (2*K₁) (by positivity)
  obtain ⟨S₂,hS₂,habsorb⟩ := rectangle_replacement_absorb (2*K₁) c₀ (by positivity) hc₀ a₁ (N₀+1)
  obtain ⟨C,L,hC,hL,hbounds⟩ := exists_cutoff_directSum_moment_bounds C₀ hC₀
  let S₀ := S₁+S₂+100000000+(d:ℝ)+2+Real.exp 2+Real.pi*(5*C₀)/8+L^2+4*K₁+2
  have hS₀ : 2≤S₀ := by dsimp [S₀]; linarith [Real.exp_nonneg (2:ℝ),Real.pi_pos,mul_nonneg Real.pi_pos.le hC₀.le,sq_nonneg L]
  refine ⟨S₀,hS₀,?_⟩
  intro K instK instK' dfix hdim e U P M N R hR hsize hcorner h0 h1 h2 β hβ hrel
    S ν hν hS hlarge hβs hℓ hRange hRangeLower hr k₀ hk₀ hk₁ J instJ instJ'
    p q hc B hB hsym ζ hζ₂ hζ poly hpoly hcoeff
  dsimp only
  intro hcancel
  let a := fun j : Axis => if j.val<dfix then S else ν
  let K₀' := fun i : OrientedAxis dfix => ballComplCutoff (T:=2*Real.pi)
    (σ:=fun j : {j : Axis // j≠i.1} => a j.val)
    (fun j => by change 0 < (if j.val.val<dfix then S else ν); split <;> linarith) hr
  let m : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K₀' i) j
  let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m i j)))
  let data : (k : P.Index) → J k → Datum 3 := fun k j =>
    (fun i => p k j i/Real.sqrt (a i),fun i => Real.sqrt (a i)*q k j i)
  let Y := fun k ω => WithLp.toLp 2 (fun j => transformedMinimizer
    ((P.cell k).responseVariations ν) ((P.cell k).responseBase ν (data k j))
    (1+(P.cell k).responseCoefficient ν (κ ω)))
  let X := fun k ω => ⟪Y k ω,B k (Y k ω)⟫
  let μ := environmentLaw dfix
  let ρ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
  let Z := fun (ω : Environment dfix) k => lineField dfix (ζ k) ω
  let W := fun k (ω : Environment dfix) => eval (Z ω) (poly k)
  have hS2 : 2≤S := hS₀.trans hlarge
  have hSpos : 0<S := by linarith
  have hSone : 1≤S := by linarith
  have hbig : 100000000≤S := by dsimp [S₀] at hlarge; linarith [Real.exp_nonneg (2:ℝ),mul_nonneg Real.pi_pos.le hC₀.le,sq_nonneg L]
  have hS₁' : S₁≤S := by dsimp [S₀] at hlarge; linarith [Real.exp_nonneg (2:ℝ),mul_nonneg Real.pi_pos.le hC₀.le,sq_nonneg L]
  have hS₂' : S₂≤S := by dsimp [S₀] at hlarge; linarith [Real.exp_nonneg (2:ℝ),mul_nonneg Real.pi_pos.le hC₀.le,sq_nonneg L]
  have hES : Real.exp 2≤S := by dsimp [S₀] at hlarge; linarith [mul_nonneg Real.pi_pos.le hC₀.le,sq_nonneg L]
  have hdS : (d:ℝ)+2≤S := by dsimp [S₀] at hlarge; linarith [Real.exp_nonneg (2:ℝ),mul_nonneg Real.pi_pos.le hC₀.le,sq_nonneg L]
  have hVS : Real.pi*(5*C₀)/8≤S := by dsimp [S₀] at hlarge; linarith [Real.exp_nonneg (2:ℝ),sq_nonneg L]
  have hLS : L^2≤S := by dsimp [S₀] at hlarge; linarith [Real.exp_nonneg (2:ℝ),mul_nonneg Real.pi_pos.le hC₀.le]
  have hKS : 4*K₁≤S := by dsimp [S₀] at hlarge; linarith [Real.exp_nonneg (2:ℝ),mul_nonneg Real.pi_pos.le hC₀.le,sq_nonneg L]
  let n := 2*⌈k₀/2⌉₊
  have hn : 2≤n := by
    have h : (1:ℝ)≤⌈k₀/2⌉₊ := (show (1:ℝ)≤k₀/2 by linarith).trans (Nat.le_ceil _)
    have hh : 1≤⌈k₀/2⌉₊ := by exact_mod_cast h
    dsimp [n]; omega
  have hn₀ : 0<n := by omega
  have hkN : k₀≤(n:ℝ) := by dsimp [n]; push_cast; linarith [Nat.le_ceil (k₀/2)]
  have hnK : (n:ℝ)≤2*K₁*Real.log S := by
    have hh := Nat.ceil_lt_add_one (show 0≤k₀/2 by linarith)
    dsimp [n]; push_cast
    linarith
  have hnS : ((2*n:ℕ):ℝ)≤S^2 := by
    have hlog : Real.log S≤S := by linarith [Real.log_le_sub_one_of_pos hSpos]
    push_cast
    calc
      _ ≤ (4*K₁)*S := by nlinarith only [hnK,mul_le_mul_of_nonneg_left hlog (show 0≤2*K₁ by positivity)]
      _ ≤ S^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hKS hSpos.le
  have hnS' : (n:ℝ)≤S^2 := by push_cast at hnS; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hRr : (1:ℝ)≤R := by exact_mod_cast (show 1≤R by omega)
  have hRpos : 0<(R:ℝ) := by linarith
  have hr1 : 1/(R:ℝ)≤1 := (div_le_one hRpos).2 hRr
  have hcut := log_cutoff_range hν hS hRr hC₀.le hRange
  let V := Real.pi*(5*C₀)*S^3/8
  have hV : 0≤V := by dsimp [V]; positivity
  have hm (i : OrientedAxis dfix) (j : {j : Axis // j≠i.1}) : ‖m i j‖^2≤V :=
    norm_sq_cutoff_multipliers_coarse_le hν hS (show 0≤5*C₀ by positivity) hr hr1 hcut i j
  let S' := S^L₀
  have hS'S : S≤S' := by dsimp [S',L₀]; simpa only [pow_one] using pow_le_pow_right₀ hSone (by omega : 1≤bη+4)
  have hS'₁ : 1≤S' := hSone.trans hS'S
  have hV' : V≤S' := by
    calc
      _ ≤ S^4 := by
        dsimp [V]
        calc
          _ = (Real.pi*(5*C₀)/8)*S^3 := by ring
          _ ≤ S*S^3 := mul_le_mul_of_nonneg_right hVS (by positivity)
          _ = S^4 := by ring
      _ ≤ S' := by dsimp [S',L₀]; exact pow_le_pow_right₀ hSone (by omega)
  have hη' : S^bη≤S' := by dsimp [S',L₀]; exact pow_le_pow_right₀ hSone (by omega)
  have hU (k : P.Index) : 0<(P.cell k).volume :=
    (P.cell k).volume_pos_iff.mpr fun j => by rw [hsize]; omega
  have hκ x i j : AEStronglyMeasurable (fun ω => κ ω x i j) μ :=
    (Lp.aestronglyMeasurable (lineField dfix (streamLineCoeffs m x i j))).congr (ae_lineField_streamLineCoeffs m x i j)
  have hY (k : P.Index) : AEStronglyMeasurable (Y k) μ :=
    aestronglyMeasurable_responseDirectSum (P.cell k) (hU k) ν (data k) hκ
  have hX (k : P.Index) (r : ℕ) (hr : 1≤r) :
      MemLp (X k) (↑r:ℝ≥0∞) μ ∧ lpNorm (X k) (↑r:ℝ≥0∞) μ≤(L*S*r)^2 := by
    have hb := hbounds hdim (P.cell k) R hR (hsize k)
      ((P.cell k).plaquettes_nonempty_of_size_pos (fun j => by rw [hsize]; omega))
      S ν (4*R) hν hS le_rfl hRange (by positivity : 0<1/(R:ℝ)) r hr (p k) (q k) (hc k)
    have h := lpNorm_quadratic_le_sq (B k) (hB k) hr (hY k) hb.1
    exact ⟨h.1,h.2.trans (pow_le_pow_left₀ lpNorm_nonneg hb.2.2.2.1 2)⟩
  let c := fun k => ∫ ω,X k ω ∂μ
  have hc' (k : P.Index) : 1+|c k|≤S'^4 := by
    have h := (hX k 1 (by omega))
    have hc₁ : |c k|≤(L*S)^2 := by
      calc
        _ ≤ ∫ ω,‖X k ω‖ ∂μ := norm_integral_le_integral_norm (f:=X k) (μ:=μ)
        _ = lpNorm (X k) 1 μ := (lpNorm_one_eq_integral_norm h.1.aestronglyMeasurable).symm
        _ ≤ _ := by simpa using h.2
    calc
      _ ≤ 1+(L*S)^2 := by linarith
      _ ≤ 1+S^3 := by
        rw [mul_pow, show S^3=S*S^2 by ring]
        exact add_le_add (le_refl 1) (mul_le_mul_of_nonneg_right hLS (sq_nonneg S))
      _ ≤ S^4 := by nlinarith [one_le_pow₀ hSone (n:=3),mul_nonneg (show 0≤S^3 by positivity) (sub_nonneg.mpr hS2)]
      _ ≤ _ := pow_le_pow_left₀ hSpos.le hS'S 4
  obtain ⟨G,hGt,hLaw,hmean,hcov⟩ := exists_gaussian_line_coarse e ζ
  let W' := fun k z => eval (G z) (poly k)
  have hZ (j : K) : HasSubgaussianMGF (fun ω => Z ω j) 1 μ := hasSubgaussianMGF_lineField_unit (ζ j) (hζ₂ j)
  have hG (j : K) : HasSubgaussianMGF (fun z => G z j) 1 ρ :=
    hasSubgaussianMGF_gaussian_line_coarse e ζ hζ₂ G hGt hLaw j
  have hW (k : P.Index) (r : ℕ) (hr : 1≤r) (hrS : (r:ℝ)≤S^2) :
      MemLp (W k) (↑r:ℝ≥0∞) μ ∧ lpNorm (W k) (↑r:ℝ≥0∞) μ≤S^(b₀+7*d) :=
    lpNorm_polynomial_le_of_subgaussian Z hZ (poly k) d b₀ r hd (hpoly k) hr hS2 (by linarith) hrS hES (hcoeff k)
  have hW' (k : P.Index) (r : ℕ) (hr : 1≤r) (hrS : (r:ℝ)≤S^2) :
      MemLp (W' k) (↑r:ℝ≥0∞) ρ ∧ lpNorm (W' k) (↑r:ℝ≥0∞) ρ≤S^(b₀+7*d) :=
    lpNorm_polynomial_le_of_subgaussian G hG (poly k) d b₀ r hd (hpoly k) hr hS2 (by linarith) hrS hES (hcoeff k)
  have hind' := hind ρ hdim P M N R hR hsize hcorner h0 h1 h2 β hβ hrel S ν hν hS hS₁' hβs hℓ hRange hr
    (n:ℝ) (by exact_mod_cast hn) hnK p q hc B hB W' (fun k r hr hrS => hW' k r (by omega) hrS)
  dsimp only at hind'
  rw [ENNReal.ofReal_natCast] at hind'
  have hMpos : 0<M := by rw [← h0]; exact P.pos 0
  have hNpos : 0<N := by rw [← h2]; exact P.pos 2
  have hcard := card_rectangle_partition P M N h0 h1 h2
  have hPpos : 0<Fintype.card P.Index := by rw [hcard]; positivity
  let : Nonempty P.Index := Fintype.card_pos_iff.mp hPpos
  have htuple (f : Fin n→P.Index) :
      |(∫ ω,(∏ i,(X (f i) ω-c (f i)))*∏ i,W (f i) ω ∂μ)-
        (∫ ω,∏ i,(X (f i) ω-c (f i)) ∂μ)*(∫ z,∏ i,W' (f i) z ∂ρ)|≤1/S^((N₀+1)*n) := by
    have h := abs_line_tuple_replacement (show 1≤n by omega) e m P.cell hU hν hV hm
      a p q hc ζ hζ₂ (show 0≤S^bη/(R:ℝ) by positivity) hζ hcancel
      poly d b₀ 4 hd hpoly B hB hsym R (S^bη) S' hRr (by positivity) le_rfl
      (hbig.trans hS'S) (hS.trans hS'S) hV' hη' (fun i => by dsimp [a]; split <;> constructor <;> linarith)
      (fun k => (hcoeff k).trans (pow_le_pow_left₀ hSpos.le hS'S _))
      (hdS.trans hS'S) (hnS'.trans (pow_le_pow_left₀ hSpos.le hS'S _)) c hc' G hGt f
    refine h.trans ?_
    have hh := habsorb S R hS₂' hRr hRangeLower n (by omega) hnK
    dsimp only [a₁,S',L₀] at hh ⊢
    rw [← pow_mul]
    convert hh using 2 <;> congr 1 <;> ring
  have hdiff := abs_integral_average_pow_sub_le hn₀ X W W'
    (fun k => (hX k (2*n) (by omega)).1) (fun k => (hW k (2*n) (by omega) hnS).1)
    (fun k => (hW' k n (by omega) hnS').1) (by positivity) htuple
  have hmdep : MemLp (dependentCenteredAverage X W μ) (↑n:ℝ≥0∞) μ := by
    have hsum : MemLp (fun ω => ∑ k,(X k ω-c k)*W k ω) (↑n:ℝ≥0∞) μ := by
      convert memLp_finsetSum (univ : Finset P.Index) (fun k _ =>
        (lpNorm_product_le_of_double hn₀ ((hX k (2*n) (by omega)).1.sub (memLp_const (c k))) (hW k (2*n) (by omega) hnS).1).1) using 1
      funext ω
      simp
    exact hsum.const_mul _
  have heven : Even n := ⟨⌈k₀/2⌉₊,by dsimp [n]; omega⟩
  have hN := lpNorm_le_of_even_comparison (dependentCenteredAverage X W μ)
    (centeredWeightedAverage X W' μ) n N₀ (by omega) heven hmdep hind'.1 hS2 hind'.2 hdiff
  have hcast : ENNReal.ofReal k₀≤(n:ℝ≥0∞) := ENNReal.ofReal_le_natCast.2 hkN
  refine ⟨hmdep.mono_exponent hcast,?_⟩
  rw [← toReal_eLpNorm hmdep.aestronglyMeasurable]
  exact (ENNReal.toReal_mono hmdep.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le hcast hmdep.aestronglyMeasurable)).trans_eq
      (toReal_eLpNorm hmdep.aestronglyMeasurable) |>.trans hN
end OrientedLines

namespace OrientedLines
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial
open scoped ENNReal NNReal Topology RealInnerProductSpace
open Analysis Discrete
variable {dfix : ℕ} {T : ℝ} [Fact (0<T)] {K : Type*} [Fintype K] [DecidableEq K]
variable {J : Type*}
set_option maxHeartbeats 2000000
/-- Comparison of one product of centered cell observables and polynomial
weights, with the centering and polynomial normalization restored. -/
theorem abs_augmented_line_tuple_replacement
    {n : ℕ} (hn : 1≤n) (e : ℕ ≃ LineIndex dfix) (m₀ : StreamMultipliers dfix T)
    (U : J→Box 3) (hU : ∀ j,0<(U j).volume) {ν : ℝ} (hν : 1≤ν)
    {V : ℝ} (hV : 0≤V) (hm₀ : ∀ i j,‖m₀ i j‖^2≤V)
    {I : J→Type} [∀ j,Fintype (I j)] [∀ j,DecidableEq (I j)]
    (a₀ : Axis→ℝ) (p₀ q₀ : (j : J)→I j→Axis→ℝ)
    (hc : ∀ j,∑ l,((∑ i,p₀ j l i^2)+(∑ i,q₀ j l i^2))≤1)
    (a : K → lp (fun _ : LineIndex dfix => ℝ) 2)
    (hA₂ : ∀ k,‖a k‖^2≤1) {η : ℝ} (hη : 0≤η)
    (hA : ∀ k b,|a k b|≤η) (hcancel : ∀ j k (p : ↥(U j).plaquettes),⟪a k,streamLineCoeffs m₀ p.val.1 p.val.2.1 p.val.2.2⟫=0)
    (p : J→MvPolynomial K ℝ) (d b₀ b₁ : ℕ) (hd : 1≤d) (hp : ∀ j,(p j).totalDegree≤d)
    (B : (j : J) → ConstantResponseSpace (ResponseDirectSum (fun _ : I j => (U j).ResponseSpace)) →L[ℝ]
      ConstantResponseSpace (ResponseDirectSum (fun _ : I j => (U j).ResponseSpace)))
    (hB : ∀ j,‖B j‖≤1) (hsym : ∀ j x y,⟪B j x,y⟫=⟪x,B j y⟫)
    (R₀ A₀ S : ℝ) (hR₀ : 1≤R₀) (hA₀ : 0≤A₀) (hηR : η≤A₀/R₀)
    (hS : 100000000≤S) (hνS : ν≤S) (hVS : V≤S) (hAS : A₀≤S)
    (ha₀ : ∀ i,1≤a₀ i ∧ a₀ i≤S) (hcoeff : ∀ j,coeffAbsSum (p j)≤S^b₀)
    (hdS : (d:ℝ)+2≤S) (hnS : (n:ℝ)≤S^2)
    (c : J→ℝ) (hcS : ∀ j,1+|c j|≤S^b₁)
    (G : (ℕ→ℝ)→K→ℝ)
    (hGt : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
      (fun N z k => ∑ b∈range N,a k (e b)*z b) atTop G)
    (f : Fin n→J) :
    let μ := environmentLaw dfix
    let ρ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
    let Z := fun (ω : Environment dfix) k => lineField dfix (a k) ω
    let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m₀ i j)))
    let P : (j : J)→I j→Datum 3 := fun j l =>
      (fun i => p₀ j l i/Real.sqrt (a₀ i),fun i => Real.sqrt (a₀ i)*q₀ j l i)
    let Y := fun j ω => WithLp.toLp 2 (fun l => transformedMinimizer
      ((U j).responseVariations ν) ((U j).responseBase ν (P j l))
      (1+(U j).responseCoefficient ν (κ ω)))
    let X := fun j ω => ⟪constantResponseDatum (Y j ω),B j (constantResponseDatum (Y j ω))⟫
    |(∫ ω,(∏ i,(X (f i) ω-c (f i)))*∏ i,eval (Z ω) (p (f i)) ∂μ)-
      (∫ ω,∏ i,(X (f i) ω-c (f i)) ∂μ)*(∫ z,∏ i,eval (G z) (p (f i)) ∂ρ)|≤
      S^((b₀+b₁+3300*(d+2))*n)*R₀^(-(1:ℝ)/(n+1)) := by
  classical
  dsimp only
  let μ := environmentLaw dfix
  let ρ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
  let Z := fun (ω : Environment dfix) k => lineField dfix (a k) ω
  let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m₀ i j)))
  let P : (j : J)→I j→Datum 3 := fun j l =>
    (fun i => p₀ j l i/Real.sqrt (a₀ i),fun i => Real.sqrt (a₀ i)*q₀ j l i)
  let Y := fun j ω => WithLp.toLp 2 (fun l => transformedMinimizer
    ((U j).responseVariations ν) ((U j).responseBase ν (P j l))
    (1+(U j).responseCoefficient ν (κ ω)))
  let X := fun j ω => ⟪constantResponseDatum (Y j ω),B j (constantResponseDatum (Y j ω))⟫
  have hS₀ : 0<S := by linarith
  let pprod := ∏ i,p (f i)
  let L := S^(b₀*n)
  let pnorm := C L⁻¹*pprod
  have hL : 0<L := by dsimp [L]; positivity
  have hdeg : pprod.totalDegree≤d*n := by
    calc
      _ ≤ ∑ i,(p (f i)).totalDegree := totalDegree_prod_le univ _
      _ ≤ ∑ _ : Fin n,d := sum_le_sum fun i _ => hp (f i)
      _ = _ := by simp [mul_comm]
  have hnormdeg : pnorm.totalDegree≤d*n := by
    have h := totalDegree_mul (C L⁻¹) pprod
    simpa only [pnorm,totalDegree_C,zero_add] using h.trans (by simpa only [totalDegree_C,zero_add] using hdeg)
  have hpc : coeffAbsSum pprod≤L := by
    calc
      _ ≤ ∏ i,coeffAbsSum (p (f i)) := coeffAbsSum_prod_le univ _
      _ ≤ ∏ _ : Fin n,S^b₀ := prod_le_prod (fun _ _ => coeffAbsSum_nonneg _) fun i _ => hcoeff (f i)
      _ = L := by simp [L,← pow_mul]
  have hpn : coeffAbsSum pnorm≤1 := by
    dsimp [pnorm]
    rw [coeffAbsSum_C_mul,abs_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left hpc (by positivity)).trans_eq (inv_mul_cancel₀ hL.ne')
  have hY (j : J) (ω : Environment dfix) :
      transformedMinimizer (responseBlockVariations (fun _ : I j => (U j).ResponseSpace)
        (fun _ => (U j).responseVariations ν)) (WithLp.toLp 2 fun l => (U j).responseBase ν (P j l))
        (1+responseBlockOp (fun _ : I j => (U j).ResponseSpace) (fun _ => (U j).responseCoefficient ν (κ ω))) = Y j ω := by
    ext l
    rw [transformedMinimizer_responseBlock]
  have h := abs_joint_line_block_normalized_augmented_response_rate_power hn e m₀ (fun i (_ : I (f i)) => U (f i))
    (fun i _ => hU (f i)) hν hV hm₀ a₀ (fun i => p₀ (f i)) (fun i => q₀ (f i)) (fun i => hc (f i))
    a hA₂ hη hA (fun i _ k p => hcancel (f i) k p) pnorm (d*n) (Nat.one_le_iff_ne_zero.mpr (by positivity)) hnormdeg hpn
    (fun i => B (f i)) (fun i => hB (f i)) (fun i => hsym (f i))
    R₀ A₀ S hR₀ hA₀ hηR (by linarith) hνS hVS hAS ha₀ (c ∘ f) G hGt
  dsimp only at h
  let F := fun ω => ∏ i,(X (f i) ω-c (f i))
  let Fnorm := fun ω => ∏ i,(X (f i) ω-c (f i))/(1+|c (f i)|)
  let T₀ := ∏ i : Fin n,(1+|c (f i)|)
  have hT : 0<T₀ := prod_pos fun _ _ => by positivity
  have hTS : T₀≤S^(b₁*n) := by
    calc
      _ ≤ ∏ _ : Fin n,S^b₁ := prod_le_prod (fun _ _ => by positivity) fun i _ => hcS (f i)
      _ = _ := by simp [← pow_mul]
  have hfNorm (ω : Environment dfix) : F ω = T₀*Fnorm ω := by
    dsimp [F,Fnorm,T₀]
    rw [←prod_mul_distrib]
    apply prod_congr rfl
    intro i _
    field_simp
  have hcomp : |jointMomentDifference μ (fun ω => eval (Z ω) pnorm)
      (∫ z,eval (G z) pnorm ∂ρ) Fnorm|≤
      (100000000*(n+d*n+1:ℝ)^2*S^4)^(300*(n+d*n+1))*R₀^(-(1:ℝ)/(n+1)) := by
    have he : (fun ω : Environment dfix => ∏ j,
      (⟪constantResponseDatum (transformedMinimizer (responseBlockVariations (fun _ : I (f j) => (U (f j)).ResponseSpace)
          (fun _ => (U (f j)).responseVariations ν)) (WithLp.toLp 2 fun l => (U (f j)).responseBase ν (P (f j) l))
          (1+responseBlockOp (fun _ : I (f j) => (U (f j)).ResponseSpace) (fun _ => (U (f j)).responseCoefficient ν (κ ω)))),
        B (f j) (constantResponseDatum (transformedMinimizer (responseBlockVariations (fun _ : I (f j) => (U (f j)).ResponseSpace)
          (fun _ => (U (f j)).responseVariations ν)) (WithLp.toLp 2 fun l => (U (f j)).responseBase ν (P (f j) l))
          (1+responseBlockOp (fun _ : I (f j) => (U (f j)).ResponseSpace) (fun _ => (U (f j)).responseCoefficient ν (κ ω)))))⟫-c (f j))/(1+|c (f j)|)) =
      Fnorm := by
      funext ω
      simp only [hY,Fnorm,X]
    rw [← he]
    simpa only [Nat.cast_mul,Function.comp_apply] using h
  have hev (z : K→ℝ) : ∏ i,eval z (p (f i)) = L*eval z pnorm := by
    rw [show (∏ i,eval z (p (f i)))=eval z pprod from (map_prod (eval z) _ _).symm]
    simp only [pnorm,map_mul,eval_C]
    field_simp
  change |(∫ ω,F ω*∏ i,eval (Z ω) (p (f i)) ∂μ)-
    (∫ ω,F ω ∂μ)*(∫ z,∏ i,eval (G z) (p (f i)) ∂ρ)|≤_
  simp_rw [hfNorm,hev]
  have he : (∫ ω,T₀*Fnorm ω*(L*eval (Z ω) pnorm) ∂μ) =
      T₀*L*(∫ ω,Fnorm ω*eval (Z ω) pnorm ∂μ) := by
    simp_rw [show ∀ ω, T₀*Fnorm ω*(L*eval (Z ω) pnorm)=T₀*L*(Fnorm ω*eval (Z ω) pnorm) by intro ω; ring]
    rw [integral_const_mul]
  rw [he,integral_const_mul,integral_const_mul,
    show T₀*L*(∫ ω,Fnorm ω*eval (Z ω) pnorm ∂μ)-(T₀*(∫ ω,Fnorm ω ∂μ))*(L*(∫ z,eval (G z) pnorm ∂ρ))=
      T₀*L*jointMomentDifference μ (fun ω => eval (Z ω) pnorm) (∫ z,eval (G z) pnorm ∂ρ) Fnorm by
        unfold jointMomentDifference; ring,
    abs_mul,abs_of_pos (mul_pos hT hL)]
  calc
    _ ≤ T₀*L*((100000000*(n+d*n+1:ℝ)^2*S^4)^(300*(n+d*n+1))*R₀^(-(1:ℝ)/(n+1))) :=
      mul_le_mul_of_nonneg_left hcomp (by positivity)
    _ ≤ S^((b₀+b₁)*n)*((100000000*(n+d*n+1:ℝ)^2*S^4)^(300*(n+d*n+1))*R₀^(-(1:ℝ)/(n+1))) := by
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      calc
        _ ≤ S^(b₁*n)*L := mul_le_mul_of_nonneg_right hTS hL.le
        _ = _ := by dsimp [L]; rw [← pow_add]; congr 1; ring
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (rectangle_comparison_prefactor_le S hS b₀ b₁ d n hn hd hdS hnS) (Real.rpow_nonneg (by linarith) _)
end OrientedLines

namespace OrientedLines
open scoped ENNReal
theorem rectangle_weight_polynomial_absorb (C : ℝ) (hC : 0<C) :
    ∃ a : ℕ, ∀ S k : ℝ, 1≤S → C≤S → 0≤k → k≤S^2 →
      (C*k*S)^C≤S^a := by
  refine ⟨4*⌈C⌉₊,?_⟩
  intro S k hS hCS hk hkS
  have hS₀ : 0≤S := by linarith
  have hbase : C*k*S≤S^4 := by
    calc
      _ ≤ S*S^2*S := by gcongr
      _ = _ := by ring
  calc
    _ ≤ (S^4)^C := Real.rpow_le_rpow (by positivity) hbase hC.le
    _ = S^(4*C) := by rw [← Real.rpow_natCast,← Real.rpow_mul hS₀]; norm_num
    _ ≤ S^((4*⌈C⌉₊:ℕ):ℝ) := by
      apply Real.rpow_le_rpow_of_exponent_le hS
      push_cast
      linarith [Nat.le_ceil C]
    _ = S^(4*⌈C⌉₊) := Real.rpow_natCast _ _
theorem rectangle_inverse_power_real (S N : ℝ) (hS : 1≤S) :
    1/S^⌈N⌉₊≤S^(-N) := by
  have hS₀ : 0<S := by linarith
  rw [one_div,← Real.rpow_natCast,← Real.rpow_neg hS₀.le]
  exact Real.rpow_le_rpow_of_exponent_le hS (by linarith [Nat.le_ceil N])
end OrientedLines

namespace OrientedLines
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial
open scoped ENNReal NNReal Topology RealInnerProductSpace
open Analysis Discrete
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 3000000
/-- The dependent-weight assertion of Proposition 3.3: polynomial weights in
the original line variables satisfy the same inverse-power bound at real
moment orders as independent Gaussian weights. -/
theorem exists_cutoff_rectangle_augmented_dependent_inverse_power
    (C₀ c₀ : ℝ) (hC₀ : 0<C₀) (hc₀ : 0<c₀)
    (d b₀ bη N₀ : ℕ) (hd : 1≤d) (K₁ : ℝ) (hK₁ : 0<K₁) :
    ∃ S₀ : ℝ, 2≤S₀ ∧ ∀ {K : Type*} [Fintype K] [DecidableEq K]
      {dfix : ℕ} (hdim : dfix=2 ∨ dfix=3) (e : ℕ ≃ LineIndex dfix)
      {U : Box 3} (P : Partition U) (M N R : ℕ) (hR : 2≤R)
      (hsize : ∀ k j,(P.cell k).size j=R)
      (hcorner : ∀ k j,(P.cell k).corner j=U.corner j+(R:ℤ)*(k j).val)
      (h0 : (P.grid 0).m=M) (h1 : (P.grid 1).m=M) (h2 : (P.grid 2).m=N)
      (β : ℝ) (hβ : 1≤β) (hrel : (N:ℝ)*β=M)
      (S ν : ℝ) (hν : 1≤ν) (hS : ν≤S) (hlarge : S₀≤S) (hβs : β≤2*Real.sqrt S)
      (hℓ : (R:ℝ)*S^(2*(b₀+7*d+17+(N₀+1)+2)+(b₀+7*d+17)+(N₀+1)+3)≤(M:ℝ)*R)
      (hRange : if dfix=2 then 1+Real.log (R:ℝ)≤C₀*Real.sqrt ν*S^(3/2:ℝ)
        else 1+Real.log (R:ℝ)≤C₀*S^2)
      (hRangeLower : c₀*S^(3/2:ℝ)≤1+Real.log (R:ℝ))
      (hr : 0<1/(R:ℝ)) (k₀ : ℝ) (hk₀ : 2≤k₀) (hk₁ : k₀≤K₁*Real.log S)
      {J : P.Index → Type} [∀ k,Fintype (J k)] [∀ k,DecidableEq (J k)]
      (p q : (k : P.Index) → J k → Axis→ℝ)
      (hc : ∀ k, ∑ j, ((∑ i,p k j i^2)+(∑ i,q k j i^2))≤1)
      (B : (k : P.Index) → ConstantResponseSpace (ResponseDirectSum (fun _ : J k => (P.cell k).ResponseSpace)) →L[ℝ]
        ConstantResponseSpace (ResponseDirectSum (fun _ : J k => (P.cell k).ResponseSpace))) (hB : ∀ k, ‖B k‖≤1)
      (hsym : ∀ k x y,⟪B k x,y⟫=⟪x,B k y⟫)
      (ζ : K→lp (fun _ : LineIndex dfix => ℝ) 2)
      (hζ₂ : ∀ k,‖ζ k‖^2≤1) (hζ : ∀ k b,|ζ k b|≤S^bη/(R:ℝ))
      (poly : P.Index→MvPolynomial K ℝ) (hpoly : ∀ k,(poly k).totalDegree≤d)
      (hcoeff : ∀ k,coeffAbsSum (poly k)≤S^b₀),
      let a := fun j : Axis => if j.val<dfix then S else ν
      let K := fun i : OrientedAxis dfix => ballComplCutoff (T:=2*Real.pi)
        (σ:=fun j : {j : Axis // j≠i.1} => a j.val)
        (fun j => by change 0 < (if j.val.val<dfix then S else ν); split <;> linarith) hr
      let K₀ : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
      (∀ l k (p : ↥(P.cell l).plaquettes),⟪ζ k,streamLineCoeffs K₀ p.val.1 p.val.2.1 p.val.2.2⟫=0) →
      let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (K₀ i j)))
      let data : (k : P.Index) → J k → Datum 3 := fun k j =>
        (fun i => p k j i/Real.sqrt (a i),fun i => Real.sqrt (a i)*q k j i)
      let Y := fun k ω => WithLp.toLp 2 (fun j => transformedMinimizer
        ((P.cell k).responseVariations ν) ((P.cell k).responseBase ν (data k j))
        (1+(P.cell k).responseCoefficient ν (κ ω)))
      let X := fun k ω => ⟪constantResponseDatum (Y k ω),B k (constantResponseDatum (Y k ω))⟫
      let W := fun k (ω : Environment dfix) => eval (fun j => lineField dfix (ζ j) ω) (poly k)
      MemLp (dependentCenteredAverage X W (environmentLaw dfix)) (ENNReal.ofReal k₀) (environmentLaw dfix) ∧
      lpNorm (dependentCenteredAverage X W (environmentLaw dfix)) (ENNReal.ofReal k₀) (environmentLaw dfix)≤1/S^N₀ := by
  classical
  let L₀ := bη+4
  let a₁ := L₀*(b₀+4+3300*(d+2))
  obtain ⟨S₁,hS₁,hind⟩ := exists_cutoff_rectangle_augmented_inverse_power C₀ hC₀ (b₀+7*d) (N₀+1)
    (2*K₁) (by positivity)
  obtain ⟨S₂,hS₂,habsorb⟩ := rectangle_replacement_absorb (2*K₁) c₀ (by positivity) hc₀ a₁ (N₀+1)
  obtain ⟨C,L,hC,hL,hbounds⟩ := exists_cutoff_directSum_moment_bounds C₀ hC₀
  let S₀ := S₁+S₂+100000000+(d:ℝ)+2+Real.exp 2+Real.pi*(5*C₀)/8+(L+1)^2+4*K₁+2
  have hS₀ : 2≤S₀ := by dsimp [S₀]; linarith [Real.exp_nonneg (2:ℝ),Real.pi_pos,mul_nonneg Real.pi_pos.le hC₀.le,sq_nonneg (L+1)]
  refine ⟨S₀,hS₀,?_⟩
  intro K instK instK' dfix hdim e U P M N R hR hsize hcorner h0 h1 h2 β hβ hrel
    S ν hν hS hlarge hβs hℓ hRange hRangeLower hr k₀ hk₀ hk₁ J instJ instJ'
    p q hc B hB hsym ζ hζ₂ hζ poly hpoly hcoeff
  dsimp only
  intro hcancel
  let a := fun j : Axis => if j.val<dfix then S else ν
  let K₀' := fun i : OrientedAxis dfix => ballComplCutoff (T:=2*Real.pi)
    (σ:=fun j : {j : Axis // j≠i.1} => a j.val)
    (fun j => by change 0 < (if j.val.val<dfix then S else ν); split <;> linarith) hr
  let m : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K₀' i) j
  let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m i j)))
  let data : (k : P.Index) → J k → Datum 3 := fun k j =>
    (fun i => p k j i/Real.sqrt (a i),fun i => Real.sqrt (a i)*q k j i)
  let Y := fun k ω => WithLp.toLp 2 (fun j => transformedMinimizer
    ((P.cell k).responseVariations ν) ((P.cell k).responseBase ν (data k j))
    (1+(P.cell k).responseCoefficient ν (κ ω)))
  let X := fun k ω => ⟪constantResponseDatum (Y k ω),B k (constantResponseDatum (Y k ω))⟫
  let μ := environmentLaw dfix
  let ρ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
  let Z := fun (ω : Environment dfix) k => lineField dfix (ζ k) ω
  let W := fun k (ω : Environment dfix) => eval (Z ω) (poly k)
  have hS2 : 2≤S := hS₀.trans hlarge
  have hSpos : 0<S := by linarith
  have hSone : 1≤S := by linarith
  have hbig : 100000000≤S := by dsimp [S₀] at hlarge; linarith [Real.exp_nonneg (2:ℝ),mul_nonneg Real.pi_pos.le hC₀.le,sq_nonneg (L+1)]
  have hS₁' : S₁≤S := by dsimp [S₀] at hlarge; linarith [Real.exp_nonneg (2:ℝ),mul_nonneg Real.pi_pos.le hC₀.le,sq_nonneg (L+1)]
  have hS₂' : S₂≤S := by dsimp [S₀] at hlarge; linarith [Real.exp_nonneg (2:ℝ),mul_nonneg Real.pi_pos.le hC₀.le,sq_nonneg (L+1)]
  have hES : Real.exp 2≤S := by dsimp [S₀] at hlarge; linarith [mul_nonneg Real.pi_pos.le hC₀.le,sq_nonneg (L+1)]
  have hdS : (d:ℝ)+2≤S := by dsimp [S₀] at hlarge; linarith [Real.exp_nonneg (2:ℝ),mul_nonneg Real.pi_pos.le hC₀.le,sq_nonneg (L+1)]
  have hVS : Real.pi*(5*C₀)/8≤S := by dsimp [S₀] at hlarge; linarith [Real.exp_nonneg (2:ℝ),sq_nonneg (L+1)]
  have hLS : (L+1)^2≤S := by dsimp [S₀] at hlarge; linarith [Real.exp_nonneg (2:ℝ),mul_nonneg Real.pi_pos.le hC₀.le]
  have hKS : 4*K₁≤S := by dsimp [S₀] at hlarge; linarith [Real.exp_nonneg (2:ℝ),mul_nonneg Real.pi_pos.le hC₀.le,sq_nonneg (L+1)]
  let n := 2*⌈k₀/2⌉₊
  have hn : 2≤n := by
    have h : (1:ℝ)≤⌈k₀/2⌉₊ := (show (1:ℝ)≤k₀/2 by linarith).trans (Nat.le_ceil _)
    have hh : 1≤⌈k₀/2⌉₊ := by exact_mod_cast h
    dsimp [n]; omega
  have hn₀ : 0<n := by omega
  have hkN : k₀≤(n:ℝ) := by dsimp [n]; push_cast; linarith [Nat.le_ceil (k₀/2)]
  have hnK : (n:ℝ)≤2*K₁*Real.log S := by
    have hh := Nat.ceil_lt_add_one (show 0≤k₀/2 by linarith)
    dsimp [n]; push_cast
    linarith
  have hnS : ((2*n:ℕ):ℝ)≤S^2 := by
    have hlog : Real.log S≤S := by linarith [Real.log_le_sub_one_of_pos hSpos]
    push_cast
    calc
      _ ≤ (4*K₁)*S := by nlinarith only [hnK,mul_le_mul_of_nonneg_left hlog (show 0≤2*K₁ by positivity)]
      _ ≤ S^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hKS hSpos.le
  have hnS' : (n:ℝ)≤S^2 := by push_cast at hnS; linarith [Nat.cast_nonneg (α:=ℝ) n]
  have hRr : (1:ℝ)≤R := by exact_mod_cast (show 1≤R by omega)
  have hRpos : 0<(R:ℝ) := by linarith
  have hr1 : 1/(R:ℝ)≤1 := (div_le_one hRpos).2 hRr
  have hcut := log_cutoff_range hν hS hRr hC₀.le hRange
  let V := Real.pi*(5*C₀)*S^3/8
  have hV : 0≤V := by dsimp [V]; positivity
  have hm (i : OrientedAxis dfix) (j : {j : Axis // j≠i.1}) : ‖m i j‖^2≤V :=
    norm_sq_cutoff_multipliers_coarse_le hν hS (show 0≤5*C₀ by positivity) hr hr1 hcut i j
  let S' := S^L₀
  have hS'S : S≤S' := by dsimp [S',L₀]; simpa only [pow_one] using pow_le_pow_right₀ hSone (by omega : 1≤bη+4)
  have hS'₁ : 1≤S' := hSone.trans hS'S
  have hV' : V≤S' := by
    calc
      _ ≤ S^4 := by
        dsimp [V]
        calc
          _ = (Real.pi*(5*C₀)/8)*S^3 := by ring
          _ ≤ S*S^3 := mul_le_mul_of_nonneg_right hVS (by positivity)
          _ = S^4 := by ring
      _ ≤ S' := by dsimp [S',L₀]; exact pow_le_pow_right₀ hSone (by omega)
  have hη' : S^bη≤S' := by dsimp [S',L₀]; exact pow_le_pow_right₀ hSone (by omega)
  have hU (k : P.Index) : 0<(P.cell k).volume :=
    (P.cell k).volume_pos_iff.mpr fun j => by rw [hsize]; omega
  have hκ x i j : AEStronglyMeasurable (fun ω => κ ω x i j) μ :=
    (Lp.aestronglyMeasurable (lineField dfix (streamLineCoeffs m x i j))).congr (ae_lineField_streamLineCoeffs m x i j)
  have hY (k : P.Index) : AEStronglyMeasurable (Y k) μ :=
    aestronglyMeasurable_responseDirectSum (P.cell k) (hU k) ν (data k) hκ
  have hX (k : P.Index) (r : ℕ) (hr : 1≤r) :
      MemLp (X k) (↑r:ℝ≥0∞) μ ∧ lpNorm (X k) (↑r:ℝ≥0∞) μ≤((L+1)*S*r)^2 := by
    have hb := hbounds hdim (P.cell k) R hR (hsize k)
      ((P.cell k).plaquettes_nonempty_of_size_pos (fun j => by rw [hsize]; omega))
      S ν (4*R) hν hS le_rfl hRange (by positivity : 0<1/(R:ℝ)) r hr (p k) (q k) (hc k)
    have hN := lpNorm_constantResponseDatum_le (show 0<2*r by omega) (hY k) hb.1
    have hZ := continuous_constantResponseDatum.comp_aestronglyMeasurable (hY k)
    have h := lpNorm_quadratic_le_sq (B k) (hB k) hr hZ hN.1
    have hSr : 1≤S*(r:ℝ) := one_le_mul_of_one_le_of_one_le hSone (by exact_mod_cast hr)
    have hb' := hb.2.2.2.1
    have hbd : lpNorm (fun ω => ‖constantResponseDatum (Y k ω)‖) (↑(2*r):ℝ≥0∞) μ≤(L+1)*S*r :=
      hN.2.trans (by nlinarith only [hb',hSr])
    exact ⟨h.1,h.2.trans (pow_le_pow_left₀ lpNorm_nonneg hbd 2)⟩
  let c := fun k => ∫ ω,X k ω ∂μ
  have hc' (k : P.Index) : 1+|c k|≤S'^4 := by
    have h := (hX k 1 (by omega))
    have hc₁ : |c k|≤((L+1)*S)^2 := by
      calc
        _ ≤ ∫ ω,‖X k ω‖ ∂μ := norm_integral_le_integral_norm (f:=X k) (μ:=μ)
        _ = lpNorm (X k) 1 μ := (lpNorm_one_eq_integral_norm h.1.aestronglyMeasurable).symm
        _ ≤ _ := by simpa using h.2
    calc
      _ ≤ 1+((L+1)*S)^2 := by linarith
      _ ≤ 1+S^3 := by
        rw [mul_pow, show S^3=S*S^2 by ring]
        exact add_le_add (le_refl 1) (mul_le_mul_of_nonneg_right hLS (sq_nonneg S))
      _ ≤ S^4 := by nlinarith [one_le_pow₀ hSone (n:=3),mul_nonneg (show 0≤S^3 by positivity) (sub_nonneg.mpr hS2)]
      _ ≤ _ := pow_le_pow_left₀ hSpos.le hS'S 4
  obtain ⟨G,hGt,hLaw,hmean,hcov⟩ := exists_gaussian_line_coarse e ζ
  let W' := fun k z => eval (G z) (poly k)
  have hZ (j : K) : HasSubgaussianMGF (fun ω => Z ω j) 1 μ := hasSubgaussianMGF_lineField_unit (ζ j) (hζ₂ j)
  have hG (j : K) : HasSubgaussianMGF (fun z => G z j) 1 ρ :=
    hasSubgaussianMGF_gaussian_line_coarse e ζ hζ₂ G hGt hLaw j
  have hW (k : P.Index) (r : ℕ) (hr : 1≤r) (hrS : (r:ℝ)≤S^2) :
      MemLp (W k) (↑r:ℝ≥0∞) μ ∧ lpNorm (W k) (↑r:ℝ≥0∞) μ≤S^(b₀+7*d) :=
    lpNorm_polynomial_le_of_subgaussian Z hZ (poly k) d b₀ r hd (hpoly k) hr hS2 (by linarith) hrS hES (hcoeff k)
  have hW' (k : P.Index) (r : ℕ) (hr : 1≤r) (hrS : (r:ℝ)≤S^2) :
      MemLp (W' k) (↑r:ℝ≥0∞) ρ ∧ lpNorm (W' k) (↑r:ℝ≥0∞) ρ≤S^(b₀+7*d) :=
    lpNorm_polynomial_le_of_subgaussian G hG (poly k) d b₀ r hd (hpoly k) hr hS2 (by linarith) hrS hES (hcoeff k)
  have hind' := hind ρ hdim P M N R hR hsize hcorner h0 h1 h2 β hβ hrel S ν hν hS hS₁' hβs hℓ hRange hr
    (n:ℝ) (by exact_mod_cast hn) hnK p q hc B hB W' (fun k r hr hrS => hW' k r (by omega) hrS)
  dsimp only at hind'
  rw [ENNReal.ofReal_natCast] at hind'
  have hMpos : 0<M := by rw [← h0]; exact P.pos 0
  have hNpos : 0<N := by rw [← h2]; exact P.pos 2
  have hcard := card_rectangle_partition P M N h0 h1 h2
  have hPpos : 0<Fintype.card P.Index := by rw [hcard]; positivity
  let : Nonempty P.Index := Fintype.card_pos_iff.mp hPpos
  have htuple (f : Fin n→P.Index) :
      |(∫ ω,(∏ i,(X (f i) ω-c (f i)))*∏ i,W (f i) ω ∂μ)-
        (∫ ω,∏ i,(X (f i) ω-c (f i)) ∂μ)*(∫ z,∏ i,W' (f i) z ∂ρ)|≤1/S^((N₀+1)*n) := by
    have h := abs_augmented_line_tuple_replacement (show 1≤n by omega) e m P.cell hU hν hV hm
      a p q hc ζ hζ₂ (show 0≤S^bη/(R:ℝ) by positivity) hζ hcancel
      poly d b₀ 4 hd hpoly B hB hsym R (S^bη) S' hRr (by positivity) le_rfl
      (hbig.trans hS'S) (hS.trans hS'S) hV' hη' (fun i => by dsimp [a]; split <;> constructor <;> linarith)
      (fun k => (hcoeff k).trans (pow_le_pow_left₀ hSpos.le hS'S _))
      (hdS.trans hS'S) (hnS'.trans (pow_le_pow_left₀ hSpos.le hS'S _)) c hc' G hGt f
    refine h.trans ?_
    have hh := habsorb S R hS₂' hRr hRangeLower n (by omega) hnK
    dsimp only [a₁,S',L₀] at hh ⊢
    rw [← pow_mul]
    convert hh using 2 <;> congr 1 <;> ring
  have hdiff := abs_integral_average_pow_sub_le hn₀ X W W'
    (fun k => (hX k (2*n) (by omega)).1) (fun k => (hW k (2*n) (by omega) hnS).1)
    (fun k => (hW' k n (by omega) hnS').1) (by positivity) htuple
  have hmdep : MemLp (dependentCenteredAverage X W μ) (↑n:ℝ≥0∞) μ := by
    have hsum : MemLp (fun ω => ∑ k,(X k ω-c k)*W k ω) (↑n:ℝ≥0∞) μ := by
      convert memLp_finsetSum (univ : Finset P.Index) (fun k _ =>
        (lpNorm_product_le_of_double hn₀ ((hX k (2*n) (by omega)).1.sub (memLp_const (c k))) (hW k (2*n) (by omega) hnS).1).1) using 1
      funext ω
      simp
    exact hsum.const_mul _
  have heven : Even n := ⟨⌈k₀/2⌉₊,by dsimp [n]; omega⟩
  have hN := lpNorm_le_of_even_comparison (dependentCenteredAverage X W μ)
    (centeredWeightedAverage X W' μ) n N₀ (by omega) heven hmdep hind'.1 hS2 hind'.2 hdiff
  have hcast : ENNReal.ofReal k₀≤(n:ℝ≥0∞) := ENNReal.ofReal_le_natCast.2 hkN
  refine ⟨hmdep.mono_exponent hcast,?_⟩
  rw [← toReal_eLpNorm hmdep.aestronglyMeasurable]
  exact (ENNReal.toReal_mono hmdep.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le hcast hmdep.aestronglyMeasurable)).trans_eq
      (toReal_eLpNorm hmdep.aestronglyMeasurable) |>.trans hN
end OrientedLines
