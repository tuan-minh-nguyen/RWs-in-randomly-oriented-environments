module

public import OrientedLines.Model.UpperMeanTrial
public import OrientedLines.Model.CutoffSymmetry
public import OrientedLines.Model.NormalizedStream
/-! # Mean fine-response energies with the shifted datum -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial Matrix
open scoped RealInnerProductSpace ENNReal NNReal Topology
namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

/-- The minimizing response as a linear map of the physical datum. -/
noncomputable def Discrete.Box.fineResponse (U : Box 3) (hU : 0<U.volume)
    {ν : ℝ} (hν : 0<ν) (κ : Site 3→Axis→Axis→ℝ) : Datum 3→ₗ[ℝ] U.ResponseSpace :=
  ((1+U.responseCoefficient ν κ).toLinearMap.comp (U.responseRestrict ν)).comp
    (U.minimiser hU (fun _ _=>hν) κ)

theorem Discrete.Box.fineResponse_eq (U : Box 3) (hU : 0<U.volume)
    {ν : ℝ} (hν : 0<ν) (κ : Site 3→Axis→Axis→ℝ) (P : Datum 3) :
    U.fineResponse hU hν κ P=transformedMinimizer (U.responseVariations ν) (U.responseBase ν P)
      (1+U.responseCoefficient ν κ) := by
  rw [U.transformedMinimizer_eq_response hU hν]
  rfl

/-- The squared fine response has exactly the normalized coarse energy. -/
theorem Discrete.Box.fineResponse_norm_sq_eq (U : Box 3) (hU : 0<U.volume)
    {ν : ℝ} (hν : 0<ν) (κ : Site 3→Axis→Axis→ℝ) (s : Axis→ℝ) (c : Axis⊕Axis→ℝ) :
    ‖U.fineResponse hU hν κ (datumEquiv 3 (Box.normalizationWeight s*c))‖^2 =
      c ⬝ᵥ (U.normalizedCoarseMatrix hU hν κ s *ᵥ c) := by
  rw [U.fineResponse_eq,Box.dot_normalizedCoarseMatrix_eq_coarseForm U hU hν,
    U.coarseForm_eq_response_norm_sq hU hν]

theorem memLp_fineResponse_four (U : Box 3) (hU : 0<U.volume) {ν : ℝ} (hν : 0<ν)
    (m : StreamMultipliers dfix (2*Real.pi)) (P : Datum 3) :
    MemLp (fun ω=>U.fineResponse hU hν (multiplierPlaquette m ω) P) 4 (environmentLaw dfix) := by
  let Y := fun ω=>U.fineResponse hU hν (multiplierPlaquette m ω) P
  have hY : AEStronglyMeasurable Y (environmentLaw dfix) := by
    simp_rw [Y,U.fineResponse_eq]
    exact U.aestronglyMeasurable_responseMinimizer hU ν P (fun x i j=>(measurable_multiplierPlaquette m x i j).aestronglyMeasurable)
  apply (memLp_norm_rpow_iff (p:=4) (q:=2) hY (by norm_num) (by norm_num)).1
  have h := U.memLp_coarseForm_two (fun _ _=>hν.le) (measurable_multiplierPlaquette m) (memLp_multiplierPlaquette_four m) P
  simp_rw [U.coarseForm_eq_response_norm_sq hU hν,←U.fineResponse_eq hU hν] at h
  simpa only [ENNReal.toReal_ofNat,Real.rpow_two,show (4:ℝ≥0∞)/2=2 by rw [show (4:ℝ≥0∞)=2*2 by norm_num,ENNReal.mul_div_cancel_right (by norm_num) (by simp)],Y] using h

theorem memLp_fineResponse_normalized_two (U : Box 3) (hU : 0<U.volume) {ν : ℝ} (hν : 0<ν)
    (m : StreamMultipliers dfix (2*Real.pi)) (s : Axis→ℝ) (c : Environment dfix→(Axis⊕Axis)→ℝ)
    (hc : ∀ i,MemLp (fun ω=>c ω i) 4 (environmentLaw dfix)) :
    MemLp (fun ω=>U.fineResponse hU hν (multiplierPlaquette m ω)
      (datumEquiv 3 (Box.normalizationWeight s*c ω))) 2 (environmentLaw dfix) := by
  let Y := fun ω i=>U.fineResponse hU hν (multiplierPlaquette m ω) (normalizedBasisP s i)
  have hY (i) : MemLp (fun ω=>Y ω i) 4 (environmentLaw dfix) := memLp_fineResponse_four U hU hν m _
  have he (ω : Environment dfix) : U.fineResponse hU hν (multiplierPlaquette m ω)
        (datumEquiv 3 (Box.normalizationWeight s*c ω))=∑ i,(3*c ω i) • Y ω i := by
    rw [←sum_normalizedBasisP s (c ω),map_sum]
    simp [Y]
  simp_rw [he]
  apply memLp_finsetSum
  intro i _
  let : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<4), ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  exact (hY i).smul ((hc i).const_mul (3:ℝ))

theorem integrable_normalizedCoarseMatrix_entry (U : Box 3) (hU : 0<U.volume)
    {ν : ℝ} (hν : 0<ν) (m : StreamMultipliers dfix (2*Real.pi)) (s : Axis→ℝ)
    (i j : Axis⊕Axis) :
    Integrable (fun ω=>U.normalizedCoarseMatrix hU hν (multiplierPlaquette m ω) s i j) (environmentLaw dfix) := by
  simp_rw [normalizedCoarseMatrix_apply_eq_coarseBil_basis]
  exact (U.integrable_coarseBil hU (fun _ _=>hν) (measurable_multiplierPlaquette m) (memLp_multiplierPlaquette m)
    (normalizedBasisP s i) (normalizedBasisP s j)).const_mul 9

theorem dot_expected_normalizedCoarseMatrix (U : Box 3) (hU : 0<U.volume)
    {ν : ℝ} (hν : 0<ν) (m : StreamMultipliers dfix (2*Real.pi)) (s : Axis→ℝ)
    (c : Axis⊕Axis→ℝ) :
    let M := fun ω=>U.normalizedCoarseMatrix hU hν (multiplierPlaquette m ω) s
    let N : Matrix (Axis⊕Axis) (Axis⊕Axis) ℝ := fun i j=>∫ ω,M ω i j ∂environmentLaw dfix
    c ⬝ᵥ (N *ᵥ c)=∫ ω,c ⬝ᵥ (M ω *ᵥ c) ∂environmentLaw dfix := by
  dsimp only
  let μ := environmentLaw dfix
  let M := fun ω=>U.normalizedCoarseMatrix hU hν (multiplierPlaquette m ω) s
  let N : Matrix (Axis⊕Axis) (Axis⊕Axis) ℝ := fun i j=>∫ ω,M ω i j ∂μ
  have hI i j := integrable_normalizedCoarseMatrix_entry U hU hν m s i j
  change c ⬝ᵥ (N *ᵥ c)=∫ ω,c ⬝ᵥ (M ω *ᵥ c) ∂μ
  simp only [dotProduct,Matrix.mulVec]
  simp_rw [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _=>integrable_finsetSum _ fun j _=>((hI i j).mul_const _).const_mul _)]
  simp_rw [integral_finsetSum _ (fun j _=>((hI _ j).mul_const _).const_mul _),integral_const_mul,integral_mul_const]
  rfl

end OrientedLines

namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem normalizedDatum_eq (s p q : Axis→ℝ) :
    datumEquiv 3 (Box.normalizationWeight s*Sum.elim p q)=
      (fun i=>p i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q i) := by
  apply Prod.ext <;> funext i
  · change (Real.sqrt (s i))⁻¹*p i=p i/Real.sqrt (s i)
    ring
  · rfl

/-- In the canonical normalization the pure flux part of the expected
quadratic form is the Euclidean norm, with no mixed block. -/
theorem dot_expected_normalizedCoarseMatrix_split (U : Box 3) (hU : 0<U.volume)
    {ν : ℝ} (hν : 0<ν) (m : StreamMultipliers dfix (2*Real.pi)) (s : Axis→ℝ)
    (hs : ∀ i,0<s i)
    (hcanon : ∀ P Q : Datum 3,U.meanCoarseBil (environmentLaw dfix) hU (fun _ _=>hν) (multiplierPlaquette m) P Q=
      U.meanCoarseBil (environmentLaw dfix) hU (fun _ _=>hν) (multiplierPlaquette m) (P.1,0) (Q.1,0)+
      ∑ i,(s i)⁻¹*(P.2 i*Q.2 i)) (p q : Axis→ℝ) :
    let N : Matrix (Axis⊕Axis) (Axis⊕Axis) ℝ := fun i j=>
      ∫ ω,U.normalizedCoarseMatrix hU hν (multiplierPlaquette m ω) s i j ∂environmentLaw dfix
    (Sum.elim p q) ⬝ᵥ (N *ᵥ Sum.elim p q)=
      (Sum.elim p 0) ⬝ᵥ (N *ᵥ Sum.elim p 0)+∑ i,q i^2 := by
  let μ := environmentLaw dfix
  let N : Matrix (Axis⊕Axis) (Axis⊕Axis) ℝ := fun i j=>
    ∫ ω,U.normalizedCoarseMatrix hU hν (multiplierPlaquette m ω) s i j ∂μ
  change (Sum.elim p q) ⬝ᵥ (N *ᵥ Sum.elim p q)=
      (Sum.elim p 0) ⬝ᵥ (N *ᵥ Sum.elim p 0)+∑ i,q i^2
  rw [dot_expected_normalizedCoarseMatrix U hU hν m s (Sum.elim p q),
    dot_expected_normalizedCoarseMatrix U hU hν m s (Sum.elim p 0)]
  simp_rw [Box.dot_normalizedCoarseMatrix_eq_coarseForm,normalizedDatum_eq]
  let P := (fun i=>p i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q i)
  let P₀ : Datum 3 := (fun i=>p i/Real.sqrt (s i),0)
  have hP : (fun i : Axis=>Real.sqrt (s i)*(0 : Axis→ℝ) i)=0 := by funext i; simp
  simp_rw [hP]
  change (∫ ω,U.coarseForm (fun _ _=>ν) (multiplierPlaquette m ω) P.1 P.2 ∂μ)=
    (∫ ω,U.coarseForm (fun _ _=>ν) (multiplierPlaquette m ω) P₀.1 P₀.2 ∂μ)+∑ i,q i^2
  simp_rw [U.coarseForm_eq_coarseBil hU (fun _ _=>hν)]
  change U.meanCoarseBil μ hU (fun _ _=>hν) (multiplierPlaquette m) P P=
    U.meanCoarseBil μ hU (fun _ _=>hν) (multiplierPlaquette m) P₀ P₀+∑ i,q i^2
  rw [hcanon P P]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change (s i)⁻¹*(Real.sqrt (s i)*q i*(Real.sqrt (s i)*q i))=q i^2
  calc
    _ = (s i)⁻¹*((Real.sqrt (s i))^2*q i^2) := by ring
    _ = _ := by rw [Real.sq_sqrt (hs i).le,←mul_assoc,inv_mul_cancel₀ (hs i).ne',one_mul]
end OrientedLines

namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem integral_sum_shift_sq (a : Axis→lp (fun _ : LineIndex dfix=>ℝ) 2) (T : ℝ) (q : Axis→ℝ) :
    (∫ ω,∑ i,(q i-T*lineField dfix (a i) ω)^2 ∂environmentLaw dfix)=
      (∑ i,q i^2)+∑ i,∫ ω,(T*lineField dfix (a i) ω)^2 ∂environmentLaw dfix := by
  let μ := environmentLaw dfix
  let H := fun ω i=>T*lineField dfix (a i) ω
  have hH (i : Axis) : MemLp (fun ω=>H ω i) 2 μ := (Lp.memLp (lineField dfix (a i))).const_mul T
  have hH₂ (i : Axis) : Integrable (fun ω=>(H ω i)^2) μ := by
    simpa only [Real.norm_eq_abs,sq_abs] using (hH i).integrable_norm_pow (by norm_num)
  have hI (i : Axis) : Integrable (fun ω=>(q i-H ω i)^2) μ := by
    simpa only [Real.norm_eq_abs,sq_abs,Pi.sub_apply] using ((memLp_const (q i)).sub (hH i)).integrable_norm_pow (by norm_num)
  have hmean (i : Axis) : ∫ ω,H ω i ∂μ=0 := by dsimp [H]; rw [integral_const_mul,integral_lineField_eq_zero,mul_zero]
  change (∫ ω,∑ i,(q i-H ω i)^2 ∂μ)=(∑ i,q i^2)+∑ i,∫ ω,(H ω i)^2 ∂μ
  rw [integral_finsetSum _ (fun i _=>hI i),←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  simp_rw [sub_sq]
  have hA : Integrable (fun ω=>2*q i*H ω i) μ := ((hH i).integrable (by norm_num)).const_mul _
  have hB : Integrable (fun ω=>q i^2-2*q i*H ω i) μ := (integrable_const _).sub hA
  have h₁ := integral_add hB (hH₂ i)
  have h₂ := integral_sub (integrable_const (q i^2)) hA
  rw [h₁,h₂,integral_const,probReal_univ,one_smul,integral_const_mul,hmean,mul_zero,sub_zero]

set_option maxHeartbeats 1500000 in
/-- The exact two fine-response expectations appearing in the proof of
Lemma 4.4, with the error from single-cell replacement. -/
theorem integral_fineResponse_shifted_le (e : ℕ≃LineIndex dfix)
    (m₀ : StreamMultipliers dfix (2*Real.pi)) (U : Box 3) (hU : 0<U.volume)
    {ν V : ℝ} (hν : 1≤ν) (hV : 0≤V) (hm₀ : ∀ i j,‖m₀ i j‖^2≤V)
    (s : Axis→ℝ) (a : Axis→lp (fun _ : LineIndex dfix=>ℝ) 2)
    (hA₂ : ∀ i,‖a i‖^2≤1) (R S : ℝ) (hR : 1≤R)
    (hA : ∀ i b,|a i b|≤1/R)
    (hcancel : ∀ i (f : ↥U.plaquettes),⟪a i,streamLineCoeffs m₀ f.val.1 f.val.2.1 f.val.2.2⟫=0)
    (hS : 100000000≤S) (hνS : ν≤S) (hVS : V≤S) (hs : ∀ i,1≤s i ∧ s i≤S)
    (p q : Axis→ℝ) (hc : (∑ i,p i^2)+(∑ i,q i^2)≤1)
    (hcanon : ∀ P Q : Datum 3,U.meanCoarseBil (environmentLaw dfix) hU (fun _ _=>(show 0<ν by linarith)) (multiplierPlaquette m₀) P Q=
      U.meanCoarseBil (environmentLaw dfix) hU (fun _ _=>(show 0<ν by linarith)) (multiplierPlaquette m₀) (P.1,0) (Q.1,0)+
      ∑ i,(s i)⁻¹*(P.2 i*Q.2 i)) (b₁ : ℕ) :
    let μ := environmentLaw dfix
    let hν₀ : 0<ν := by linarith
    let M := fun ω=>U.normalizedCoarseMatrix hU hν₀ (multiplierPlaquette m₀ ω) s
    let N : Matrix (Axis⊕Axis) (Axis⊕Axis) ℝ := fun i j=>∫ ω,M ω i j ∂μ
    let H := fun ω i=>144*S*lineField dfix (a i) ω
    let d := fun ω=>Sum.elim (0 : Axis→ℝ) (fun i=>-H ω i)
    let c := Sum.elim p q
    let cQ := fun ω=>c+d ω
    let Y := fun ω (x : Axis⊕Axis→ℝ)=>U.fineResponse hU hν₀ (multiplierPlaquette m₀ ω)
      (datumEquiv 3 (Box.normalizationWeight s*x))
    let B := ∑ i,∫ ω,(H ω i)^2 ∂μ
    (∀ i j,1+|N i j|≤S^b₁) →
    MemLp (fun ω=>Y ω c) 2 μ ∧ MemLp (fun ω=>Y ω (d ω)) 2 μ ∧
    (∫ ω,‖Y ω (cQ ω)‖^2 ∂μ)≤c ⬝ᵥ (N *ᵥ c)+B+36*S^(4+b₁+19802)*R^(-(1:ℝ)/2) ∧
    (∫ ω,‖Y ω (d ω)‖^2 ∂μ)≤B+36*S^(4+b₁+19802)*R^(-(1:ℝ)/2) := by
  dsimp only
  intro hN
  let μ := environmentLaw dfix
  have hν₀ : 0<ν := by linarith
  let M := fun ω=>U.normalizedCoarseMatrix hU hν₀ (multiplierPlaquette m₀ ω) s
  let N : Matrix (Axis⊕Axis) (Axis⊕Axis) ℝ := fun i j=>∫ ω,M ω i j ∂μ
  let H := fun ω i=>144*S*lineField dfix (a i) ω
  let d := fun ω=>Sum.elim (0 : Axis→ℝ) (fun i=>-H ω i)
  let c := Sum.elim p q
  let cQ := fun ω=>c+d ω
  let Y := fun ω (x : Axis⊕Axis→ℝ)=>U.fineResponse hU hν₀ (multiplierPlaquette m₀ ω)
    (datumEquiv 3 (Box.normalizationWeight s*x))
  let B := ∑ i,∫ ω,(H ω i)^2 ∂μ
  let ε := 36*S^(4+b₁+19802)*R^(-(1:ℝ)/2)
  have hH (i : Axis) : MemLp (fun ω=>H ω i) 4 μ :=
    ((hasSubgaussianMGF_lineField (a i)).memLp 4).const_mul _
  have hd₄ (i : Axis⊕Axis) : MemLp (fun ω=>d ω i) 4 μ := by
    cases i with
    | inl i => exact memLp_const 0
    | inr i => exact (hH i).neg
  have hc₄ (i : Axis⊕Axis) : MemLp (fun (_ : Environment dfix)=>c i) 4 μ := memLp_const _
  have hcQ₄ (i : Axis⊕Axis) : MemLp (fun ω=>cQ ω i) 4 μ := (hc₄ i).add (hd₄ i)
  have hY := memLp_fineResponse_normalized_two U hU hν₀ m₀ s (fun _=>c) hc₄
  have hYd := memLp_fineResponse_normalized_two U hU hν₀ m₀ s d hd₄
  let Z := fun ω i=>lineField dfix (a i) ω
  let pc := shiftedDatumPolynomial S p q
  let pd := meanShiftPolynomial S
  have hpc (i : Axis⊕Axis) : (pc i).totalDegree≤2 := (shiftedDatumPolynomial_degree S p q i).trans (by norm_num)
  have hpd (i : Axis⊕Axis) : (pd i).totalDegree≤2 := (meanShiftPolynomial_degree S i).trans (by norm_num)
  have hc' (i : Axis⊕Axis) : coeffAbsSum (pc i)≤S^2 := coeffAbsSum_shiftedDatumPolynomial_le S hS p q hc i
  have hd' (i : Axis⊕Axis) : coeffAbsSum (pd i)≤S^2 :=
    (coeffAbsSum_meanShiftPolynomial_le S hS i).trans (by nlinarith)
  have hec (ω : Environment dfix) : (fun i=>eval (Z ω) (pc i))=cQ ω := by
    funext i
    cases i <;> simp [pc,shiftedDatumPolynomial,meanShiftPolynomial,Z,cQ,c,d,H]
  have hed (ω : Environment dfix) : (fun i=>eval (Z ω) (pd i))=d ω := by
    funext i
    cases i <;> simp [pd,meanShiftPolynomial,Z,d,H]
  have hh₁ := abs_integral_normalizedCoarseMatrix_polynomial_sub_mean_le e m₀ U hU hν hV hm₀ s a hA₂
    (show 0≤1/R by positivity) hA hcancel R 1 S hR zero_le_one (le_refl _) hS hνS hVS (by linarith)
    hs pc 2 b₁ hpc hc' hN
  have hh₂ := abs_integral_normalizedCoarseMatrix_polynomial_sub_mean_le e m₀ U hU hν hV hm₀ s a hA₂
    (show 0≤1/R by positivity) hA hcancel R 1 S hR zero_le_one (le_refl _) hS hνS hVS (by linarith)
    hs pd 2 b₁ hpd hd' hN
  change |(∫ ω,(fun i=>eval (Z ω) (pc i)) ⬝ᵥ (M ω *ᵥ (fun i=>eval (Z ω) (pc i))) ∂μ)-
      ∫ ω,(fun i=>eval (Z ω) (pc i)) ⬝ᵥ (N *ᵥ (fun i=>eval (Z ω) (pc i))) ∂μ|≤ε at hh₁
  change |(∫ ω,(fun i=>eval (Z ω) (pd i)) ⬝ᵥ (M ω *ᵥ (fun i=>eval (Z ω) (pd i))) ∂μ)-
      ∫ ω,(fun i=>eval (Z ω) (pd i)) ⬝ᵥ (N *ᵥ (fun i=>eval (Z ω) (pd i))) ∂μ|≤ε at hh₂
  have heY (ω : Environment dfix) (x : Axis⊕Axis→ℝ) : x ⬝ᵥ (M ω *ᵥ x)=‖Y ω x‖^2 :=
    (U.fineResponse_norm_sq_eq hU hν₀ (multiplierPlaquette m₀ ω) s x).symm
  have hq₁ : (∫ ω,(fun i=>eval (Z ω) (pc i)) ⬝ᵥ (M ω *ᵥ (fun i=>eval (Z ω) (pc i))) ∂μ)=
      ∫ ω,‖Y ω (cQ ω)‖^2 ∂μ := by
    apply integral_congr_ae
    exact Eventually.of_forall fun ω=>by dsimp only; rw [hec,heY]
  have hq₂ : (∫ ω,(fun i=>eval (Z ω) (pd i)) ⬝ᵥ (M ω *ᵥ (fun i=>eval (Z ω) (pd i))) ∂μ)=
      ∫ ω,‖Y ω (d ω)‖^2 ∂μ := by
    apply integral_congr_ae
    exact Eventually.of_forall fun ω=>by dsimp only; rw [hed,heY]
  rw [hq₁,show (∫ ω,(fun i=>eval (Z ω) (pc i)) ⬝ᵥ (N *ᵥ (fun i=>eval (Z ω) (pc i))) ∂μ)=
    ∫ ω,cQ ω ⬝ᵥ (N *ᵥ cQ ω) ∂μ from integral_congr_ae (Eventually.of_forall fun ω=>by dsimp only; rw [hec ω])] at hh₁
  rw [hq₂,show (∫ ω,(fun i=>eval (Z ω) (pd i)) ⬝ᵥ (N *ᵥ (fun i=>eval (Z ω) (pd i))) ∂μ)=
    ∫ ω,d ω ⬝ᵥ (N *ᵥ d ω) ∂μ from integral_congr_ae (Eventually.of_forall fun ω=>by dsimp only; rw [hed ω])] at hh₂
  have hsplit (p q : Axis→ℝ) : (Sum.elim p q) ⬝ᵥ (N *ᵥ Sum.elim p q)=
      (Sum.elim p (0:Axis→ℝ)) ⬝ᵥ (N *ᵥ Sum.elim p (0:Axis→ℝ))+∑ i,q i^2 :=
    dot_expected_normalizedCoarseMatrix_split U hU hν₀ m₀ s (fun i=>by linarith [(hs i).1]) hcanon p q
  have he₁ : (∫ ω,cQ ω ⬝ᵥ (N *ᵥ cQ ω) ∂μ)=c ⬝ᵥ (N *ᵥ c)+B := by
    have he (ω : Environment dfix) : cQ ω=Sum.elim p (fun i=>q i-H ω i) := by
      funext i; cases i <;> simp [cQ,c,d,H,sub_eq_add_neg]
    have hsplitQ : (∫ ω,cQ ω ⬝ᵥ (N *ᵥ cQ ω) ∂μ)=
      ∫ ω,(Sum.elim p (0:Axis→ℝ)) ⬝ᵥ (N *ᵥ Sum.elim p (0:Axis→ℝ))+∑ i,(q i-H ω i)^2 ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun ω=>by dsimp only; rw [he ω,hsplit]
    rw [hsplitQ]
    have hI : Integrable (fun ω=>∑ i,(q i-H ω i)^2) μ :=
      integrable_finsetSum _ fun i _=>by
        have hh := ((memLp_const (q i)).sub ((hH i).mono_exponent (by norm_num : (2:ℝ≥0∞)≤4))).integrable_norm_pow (by norm_num)
        simpa only [Real.norm_eq_abs,sq_abs,Pi.sub_apply] using hh
    rw [integral_add (integrable_const _) hI,integral_const,probReal_univ,one_smul,integral_sum_shift_sq a (144*S) q]
    change _=Sum.elim p q ⬝ᵥ (N *ᵥ Sum.elim p q)+B
    rw [hsplit p q]
    simp only [←add_assoc,B,H]; rfl
  have he₂ : (∫ ω,d ω ⬝ᵥ (N *ᵥ d ω) ∂μ)=B := by
    have hz : (Sum.elim (0:Axis→ℝ) (0:Axis→ℝ))=0 := by funext i; cases i <;> rfl
    have hsplitD : (∫ ω,d ω ⬝ᵥ (N *ᵥ d ω) ∂μ)=∫ ω,∑ i,(H ω i)^2 ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall fun ω=>by
        change (Sum.elim (0:Axis→ℝ) (fun i=>-H ω i)) ⬝ᵥ (N *ᵥ Sum.elim (0:Axis→ℝ) (fun i=>-H ω i))=_
        rw [hsplit]
        simp only [hz,Matrix.mulVec_zero,dotProduct_zero,zero_add,neg_sq]
    rw [hsplitD]
    rw [integral_finsetSum _]
    intro i _
    simpa only [Real.norm_eq_abs,sq_abs] using ((hH i).mono_exponent (by norm_num : (2:ℝ≥0∞)≤4)).integrable_norm_pow (by norm_num)
  rw [he₁] at hh₁
  rw [he₂] at hh₂
  change MemLp (fun ω=>Y ω c) 2 μ ∧ MemLp (fun ω=>Y ω (d ω)) 2 μ ∧
    (∫ ω,‖Y ω (cQ ω)‖^2 ∂μ)≤c ⬝ᵥ (N *ᵥ c)+B+ε ∧ (∫ ω,‖Y ω (d ω)‖^2 ∂μ)≤B+ε
  refine ⟨hY,hYd,?_,?_⟩
  · exact (sub_le_iff_le_add.mp ((abs_le.mp hh₁).2)).trans_eq (by ring)
  · exact (sub_le_iff_le_add.mp ((abs_le.mp hh₂).2)).trans_eq (by ring)
end OrientedLines
