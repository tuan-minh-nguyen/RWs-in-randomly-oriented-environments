module

public import OrientedLines.Analysis.BoundedSeriesMoments
public import OrientedLines.Analysis.CountableStreamEnergy

/-! # Uniform vector and affine minimum energy moments -/

@[expose] public section

namespace OrientedLines
open MeasureTheory ProbabilityTheory Filter Finset Analysis
open scoped NNReal ENNReal Topology RealInnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Squared scalar moments at half the order. -/
theorem lpNorm_sq_eq_nat_double {f : Ω→ℝ} {k : ℕ} (hk : 0<k)
    (hf : MemLp f (↑(2*k):ℝ≥0∞) μ) :
    MemLp (fun ω => f ω^2) (↑k:ℝ≥0∞) μ ∧
      lpNorm (fun ω => f ω^2) (↑k:ℝ≥0∞) μ=(lpNorm f (↑(2*k):ℝ≥0∞) μ)^2 := by
  have hm := hf.norm_rpow_div (2:ℝ≥0∞)
  rw [show ((2*k:ℕ):ℝ≥0∞)/2=(k:ℝ≥0∞) by
    rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm,ENNReal.mul_div_cancel_right (by norm_num) (by simp)]] at hm
  have hm' : MemLp (fun ω => f ω^2) (↑k:ℝ≥0∞) μ := by
    simpa [Real.norm_eq_abs,Real.rpow_two,sq_abs] using hm
  refine ⟨hm',?_⟩
  have h1 := lpNorm_natCast_eq_integral_pow (p:=2*k) (by omega) hf
  have h2 := lpNorm_natCast_eq_integral_pow (p:=k) hk hm'
  apply (pow_left_inj₀ lpNorm_nonneg (sq_nonneg _) hk.ne').mp
  rw [h2,← pow_mul,h1]
  congr 1
  funext ω
  rw [abs_of_nonneg (sq_nonneg _),pow_mul,sq_abs]

/-- A dimension-independent bound on the squared norm of a vector-valued
linear form in independent sub-Gaussian variables. -/
theorem lpNorm_weighted_vector_norm_sq_le [IsProbabilityMeasure μ]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]
    (X : ℕ→Ω→ℝ) (hi : iIndepFun X μ) (hG : ∀ b,HasSubgaussianMGF (X b) 1 μ)
    (v : ℕ→H) (N k : ℕ) (hk : 0<k) :
    let Z := fun ω => ∑ b∈range N,X b ω • v b
    MemLp (fun ω => ‖Z ω‖^2) (↑k:ℝ≥0∞) μ ∧
      lpNorm (fun ω => ‖Z ω‖^2) (↑k:ℝ≥0∞) μ ≤
        2*(Real.exp 2)^2*k*(∑ b∈range N,‖v b‖^2) := by
  classical
  dsimp only
  let Z := fun ω => ∑ b∈range N,X b ω • v b
  let e := stdOrthonormalBasis ℝ H
  let a := fun j b => ⟪e j,v b⟫
  let W := fun j ω => ∑ b∈range N,a j b*X b ω
  have hW (j : Fin (Module.finrank ℝ H)) (ω : Ω) : W j ω=⟪e j,Z ω⟫ := by
    simp [W,Z,a,inner_sum,real_inner_smul_right,mul_comm]
  have hsg (j : Fin (Module.finrank ℝ H)) := hasSubgaussianMGF_weighted_partial X hi hG (a j) N
  have hm (j : Fin (Module.finrank ℝ H)) : MemLp (W j) (↑(2*k):ℝ≥0∞) μ := by
    exact_mod_cast (hsg j).memLp ((2*k:ℕ):ℝ≥0)
  have hq (j : Fin (Module.finrank ℝ H)) := lpNorm_sq_eq_nat_double hk (hm j)
  have heq (ω : Ω) : ‖Z ω‖^2=∑ j,W j ω^2 := by
    simp_rw [hW]
    exact (e.sum_sq_inner_right _).symm
  have hmeq : (fun ω => ‖Z ω‖^2) = ∑ j,fun ω => W j ω^2 := by
    funext ω
    simpa only [Finset.sum_apply] using heq ω
  have hbound (j : Fin (Module.finrank ℝ H)) :
      lpNorm (fun ω => W j ω^2) (↑k:ℝ≥0∞) μ≤
        2*(Real.exp 2)^2*k*(∑ b∈range N,(a j b)^2) := by
    have hh := lpNorm_subgaussian_nat_le (hsg j) (k:=2*k) (by omega)
    rw [(hq j).2]
    refine (pow_le_pow_left₀ lpNorm_nonneg hh 2).trans_eq ?_
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    push_cast
    simp only [Real.norm_eq_abs,sq_abs]
    ring
  rw [hmeq]
  have hms : MemLp (∑ j,fun ω => W j ω^2) (↑k:ℝ≥0∞) μ := by
    convert memLp_finsetSum (univ : Finset (Fin (Module.finrank ℝ H))) (fun j _ => (hq j).1) using 1
    funext ω
    simp [Finset.sum_apply]
  refine ⟨hms,?_⟩
  calc
    _ ≤ ∑ j, lpNorm (fun ω => W j ω^2) (↑k:ℝ≥0∞) μ :=
      lpNorm_sum_le (fun j _ => (hq j).1) (by exact_mod_cast hk)
    _ ≤ ∑ j,2*(Real.exp 2)^2*k*(∑ b∈range N,(a j b)^2) := Finset.sum_le_sum fun j _ => hbound j
    _ = _ := by
      rw [← Finset.mul_sum,Finset.sum_comm]
      congr 1
      apply Finset.sum_congr rfl
      intro b _
      exact e.sum_sq_inner_right _
end OrientedLines

namespace OrientedLines
open MeasureTheory ProbabilityTheory Filter Finset Analysis
open scoped NNReal ENNReal Topology RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

theorem transformedMinimizer_norm_sq_le_trial (V : Submodule ℝ H) (x : H)
    (L : ℕ→H→L[ℝ]H) (a : ℕ→ℝ) (N : ℕ) :
    ‖transformedMinimizer V x (1+∑ b∈range N,a b • L b)‖^2 ≤
      2*‖x‖^2+2*‖∑ b∈range N,a b • L b x‖^2 := by
  have he := transformedMinimizer_norm_le V x (1+∑ b∈range N,a b • L b) 0
  simp only [Submodule.coe_zero,add_zero] at he
  refine he.trans ?_
  have ht : (1+∑ b∈range N,a b • L b) x=x+∑ b∈range N,a b • L b x := by
    simp only [_root_.add_apply,one_apply_eq_self,_root_.sum_apply,
      _root_.smul_apply]
  rw [ht]
  calc
    _ ≤ (‖x‖+‖∑ b∈range N,a b • L b x‖)^2 := pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
    _ ≤ _ := by nlinarith only [sq_nonneg (‖x‖-‖∑ b∈range N,a b • L b x‖)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem lpNorm_trial_bound {F G : Ω→ℝ} {C M : ℝ} (hC : 0≤C) {k : ℕ} (hk : 1≤k)
    (hG : MemLp G (↑k:ℝ≥0∞) μ)
    (hpoint : ∀ ω, ‖F ω‖≤C+2*G ω)
    (hb : lpNorm G (↑k:ℝ≥0∞) μ≤M) :
    lpNorm F (↑k:ℝ≥0∞) μ ≤ C+2*M := by
  let Z := fun ω => C+2*G ω
  have hZ : MemLp Z (↑k:ℝ≥0∞) μ := (memLp_const C).add (hG.const_mul 2)
  refine (lpNorm_mono_real hZ hpoint).trans ?_
  have hsum := lpNorm_add_le (f := fun _ : Ω => C) (g := fun ω => 2*G ω)
    (μ := μ) (memLp_const C) (show 1≤(k:ℝ≥0∞) by exact_mod_cast hk)
  change lpNorm Z (↑k:ℝ≥0∞) μ ≤ _ at hsum
  rw [lpNorm_const' (by positivity) (by finiteness),Real.norm_eq_abs,abs_of_nonneg hC,
    probReal_univ,Real.one_rpow,mul_one] at hsum
  change lpNorm Z (↑k:ℝ≥0∞) μ ≤ C + lpNorm ((2:ℝ) • G) (↑k:ℝ≥0∞) μ at hsum
  rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(2:ℝ))] at hsum
  exact hsum.trans (by linarith)

omit [IsProbabilityMeasure μ] in
theorem integral_nonneg_pow_le_of_lpNorm {F : Ω→ℝ} {k : ℕ} (hk : 1≤k)
    (hF : MemLp F (↑k:ℝ≥0∞) μ) (hF₀ : ∀ ω,0≤F ω)
    {C : ℝ} (hC : lpNorm F (↑k:ℝ≥0∞) μ≤C) :
    (∫ ω,F ω^k ∂μ)≤C^k := by
  have he := pow_le_pow_left₀ lpNorm_nonneg hC k
  rw [lpNorm_natCast_eq_integral_pow hk hF] at he
  simp_rw [abs_of_nonneg (hF₀ _)] at he
  exact he

end OrientedLines

namespace OrientedLines
open MeasureTheory ProbabilityTheory Filter Finset Analysis
open scoped NNReal ENNReal Topology RealInnerProductSpace
variable {X : Type*} [TopologicalSpace X] [SecondCountableTopology X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [CompleteSpace H]
/-- Uniform energy moments under the operator square-sum assumption of
Proposition 3.1, for any bounded centered law. -/
theorem integral_partialStreamEnergy_pow_le_uniform
    (ξ : X → ℝ) (hξ : Continuous ξ) (hb : ∀ x,|ξ x|≤1) (hc : ∫ x,ξ x ∂μ=0)
    (V : Submodule ℝ H) (x : H) (L : ℕ→H→L[ℝ]H)
    (hL : ∀ b c z,L b (L c z)=0)
    {D : ℝ} (_hD : 0≤D)
    (hsum : ∀ I : Finset ℕ, ∀ z : H, ∑ b∈I,‖L b z‖^2≤D*‖z‖^2)
    (N k : ℕ) (hk : 1≤k) :
    (∫ ω, (partialStreamEnergy V x L ξ N ω)^k ∂(Measure.infinitePi fun _ : ℕ => μ))≤
      ((2+4*(Real.exp 2)^2*k*D)*‖x‖^2)^k := by
  let ν := Measure.infinitePi fun _ : ℕ => μ
  let Xf := fun b (e : ℕ→X) => ξ (e b)
  let F := partialStreamEnergy V x L ξ N
  let Z := fun ω => ‖∑ b∈range N,Xf b ω • L b x‖^2
  have hI : iIndepFun Xf ν :=
    iIndepFun_infinitePi (X:=fun _ => ξ) (fun _ => hξ.measurable)
  have hG (b : ℕ) : HasSubgaussianMGF (Xf b) 1 ν :=
    hasSubgaussianMGF_infinite_iid_coord μ ξ hξ.measurable
      (hasSubgaussianMGF_bounded_centered μ ξ hξ.measurable hb hc) b
  have hv : MemLp Z (↑k:ℝ≥0∞) ν ∧
      lpNorm Z (↑k:ℝ≥0∞) ν ≤ 2*(Real.exp 2)^2*k*(∑ b∈range N,‖L b x‖^2) :=
    lpNorm_weighted_vector_norm_sq_le Xf hI hG (fun b => L b x) N k hk
  have hm := memLp_partialStreamEnergy μ V x L hL ξ hξ N (k:ℝ≥0∞)
  have hFn (ω : ℕ→X) : 0≤F ω := by
    change 0≤partialStreamEnergy V x L ξ N ω
    rw [partialStreamEnergy_eq]
    positivity
  have hpoint (ω : ℕ→X) : ‖F ω‖≤2*‖x‖^2+2*Z ω := by
    rw [Real.norm_eq_abs,abs_of_nonneg (hFn ω)]
    change partialStreamEnergy V x L ξ N ω ≤ _
    rw [partialStreamEnergy_eq]
    exact transformedMinimizer_norm_sq_le_trial V x L (fun b => ξ (ω b)) N
  apply integral_nonneg_pow_le_of_lpNorm hk hm hFn
  calc
    _ ≤ 2*‖x‖^2+2*(2*(Real.exp 2)^2*k*(∑ b∈range N,‖L b x‖^2)) :=
      lpNorm_trial_bound (by positivity) hk hv.1 hpoint hv.2
    _ ≤ _ := by
      have h := mul_le_mul_of_nonneg_left (hsum (range N) x) (show 0≤4*(Real.exp 2)^2*k by positivity)
      nlinarith only [h]
end OrientedLines
