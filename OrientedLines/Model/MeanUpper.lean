module

public import OrientedLines.Model.ResponseCorrections
public import OrientedLines.Model.BandProjection
/-! # Explicit upper mean-energy comparison for two cutoffs -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial Matrix
open scoped RealInnerProductSpace ENNReal NNReal Topology
namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem normalizedDatum_add (s : Axis→ℝ) (c d : Axis⊕Axis→ℝ) :
    datumEquiv 3 (Box.normalizationWeight s*(c+d))=
      datumEquiv 3 (Box.normalizationWeight s*c)+datumEquiv 3 (Box.normalizationWeight s*d) := by
  rw [mul_add,map_add]

set_option maxHeartbeats 1000000 in
/-- Integrate the actual admissible corrected trial, using the five response estimates. -/
theorem integral_coarseForm_upper_of_corrected_estimates (U : Box 3) (hU : 0<U.volume)
    {ν : ℝ} (hν : 0<ν) (m₀ m₁ : StreamMultipliers dfix (2*Real.pi))
    (s : Axis→ℝ) (hs : ∀ i,0<s i) (p q : Axis→ℝ)
    (H : Environment dfix→Axis→ℝ) :
    let μ := environmentLaw dfix
    let P := fun (x : Axis⊕Axis→ℝ)=>datumEquiv 3 (Box.normalizationWeight s*x)
    let c := Sum.elim p q
    let d := fun ω=>Sum.elim (0:Axis→ℝ) (fun i=>-H ω i)
    let F := fun ω=>U.streamOp (multiplierPlaquette (m₁-m₀) ω) (constField (P c).1)
    let Y := fun ω x=>U.fineResponse hU hν (multiplierPlaquette m₀ ω) (P x)
    let E := fun ω=>U.secondResponse (-(Real.sqrt ν)⁻¹ • U.weightedEdgeRestrict
      (F ω-constField (U.edgeMean (F ω))))
    let D := fun ω x=>U.projectedResponse hU hν (multiplierPlaquette m₀ ω) (multiplierPlaquette (m₁-m₀) ω) (P x)
    (∀ᵐ ω ∂μ,∀ i,H ω i=(Real.sqrt (s i))⁻¹*U.edgeMean (F ω) i) →
    MemLp (fun ω=>Y ω c) 2 μ → MemLp (fun ω=>Y ω (d ω)) 2 μ →
    MemLp (fun ω=>D ω c) 2 μ → MemLp (fun ω=>D ω (d ω)) 2 μ →
    ∀ K₀ B T P₀ P₁ : ℝ,
    (∫ ω,‖Y ω c‖^2 ∂μ)≤2 →
    (∫ ω,‖Y ω (d ω)‖^2 ∂μ)≤B →
    (∫ ω,‖E ω‖^2 ∂μ)≤T →
    (∫ ω,‖D ω (c+d ω)‖^2 ∂μ)≤T →
    (∫ ω,‖D ω (d ω)‖^2 ∂μ)≤P₀ →
    (∫ ω,‖Y ω (c+d ω)‖^2 ∂μ)≤K₀ →
    |∫ ω,⟪Y ω c,E ω⟫ ∂μ|≤P₁ →
    |∫ ω,⟪Y ω c,D ω c⟫ ∂μ|≤P₁ →
    (∫ ω,U.coarseForm (fun _ _=>ν) (multiplierPlaquette m₁ ω) (P c).1 (P c).2 ∂μ)≤
      K₀+B+8*T+4*P₁+2*Real.sqrt 2*Real.sqrt P₀ := by
  dsimp only
  intro hH hX hW hD hF K₀ B T P₀ P₁ hK₀ hWb hEb hDb hFb hY hXE hXD
  let μ := environmentLaw dfix
  let P := fun (x : Axis⊕Axis→ℝ)=>datumEquiv 3 (Box.normalizationWeight s*x)
  let c := Sum.elim p q
  let d := fun ω=>Sum.elim (0:Axis→ℝ) (fun i=>-H ω i)
  let F := fun ω=>U.streamOp (multiplierPlaquette (m₁-m₀) ω) (constField (P c).1)
  let Y := fun ω x=>U.fineResponse hU hν (multiplierPlaquette m₀ ω) (P x)
  let E := fun ω=>U.secondResponse (-(Real.sqrt ν)⁻¹ • U.weightedEdgeRestrict
    (F ω-constField (U.edgeMean (F ω))))
  let D := fun ω x=>U.projectedResponse hU hν (multiplierPlaquette m₀ ω) (multiplierPlaquette (m₁-m₀) ω) (P x)
  have hE : MemLp E 2 μ := memLp_secondResponse_oscillation U (m₁-m₀) ν (P c).1
  have hYadd (ω : Environment dfix) : Y ω (c+d ω)=Y ω c+Y ω (d ω) := by
    dsimp only [Y,P]
    rw [normalizedDatum_add,map_add]
  have hDadd (ω : Environment dfix) : D ω (c+d ω)=D ω c+D ω (d ω) := by
    dsimp only [D,P]
    rw [normalizedDatum_add,map_add]
  change (∫ ω,‖D ω (c+d ω)‖^2 ∂μ)≤T at hDb
  change (∫ ω,‖Y ω (c+d ω)‖^2 ∂μ)≤K₀ at hY
  simp_rw [hDadd] at hDb
  simp_rw [hYadd] at hY
  have hh := integral_corrected_response_bound (fun ω=>Y ω c) (fun ω=>Y ω (d ω)) E
    (fun ω=>D ω c) (fun ω=>D ω (d ω)) hX hW hE hD hF
    hK₀ hWb hEb hDb hFb hY hXE hXD
  refine le_trans ?_ hh
  have hI := U.integrable_coarseForm (fun _ _=>hν.le) (measurable_multiplierPlaquette m₁)
    (memLp_multiplierPlaquette m₁) (P c)
  have hR := (memLp_two_iff_integrable_sq_norm (((hX.add hW).add hE).sub (hD.add hF)).1).mp
    (((hX.add hW).add hE).sub (hD.add hF))
  apply integral_mono_ae hI hR
  filter_upwards [hH,ae_multiplierPlaquette_sub m₁ m₀] with ω hω hκ
  have hκ' : multiplierPlaquette m₁ ω=multiplierPlaquette m₀ ω+multiplierPlaquette (m₁-m₀) ω := by
    rw [hκ]; abel
  have hs' (i : Axis) : Real.sqrt (s i)≠0 := (Real.sqrt_pos.2 (hs i)).ne'
  have he : P (c+d ω)=((P c).1,(P c).2-U.edgeMean (F ω)) := by
    have hd : c+d ω=Sum.elim p (fun i=>q i-H ω i) := by
      funext i; cases i <;> simp [c,d,sub_eq_add_neg]
    dsimp only [P]
    rw [hd,normalizedDatum_eq,normalizedDatum_eq]
    congr 1
    funext i
    change Real.sqrt (s i)*(q i-H ω i)=Real.sqrt (s i)*q i-U.edgeMean (F ω) i
    rw [hω i,mul_sub,←mul_assoc,mul_inv_cancel₀ (hs' i),one_mul]
  change U.coarseForm (fun _ _=>ν) (multiplierPlaquette m₁ ω) (P c).1 (P c).2≤
    ‖Y ω c+Y ω (d ω)+E ω-(D ω c+D ω (d ω))‖^2
  rw [←hYadd,←hDadd,hκ']
  dsimp only [Y,D]
  rw [he,U.fineResponse_eq,U.projectedResponse_eq,U.secondResponse_apply]
  exact U.coarseForm_le_corrected_response hU hν _ _ _ _

/-- The sum of squared shifted coordinates, with its exact centered expectation. -/
theorem sum_integral_shifted_polynomial_sq (a : Axis→lp (fun _ : LineIndex dfix=>ℝ) 2)
    (S : ℝ) (p q : Axis→ℝ) :
    let Z := fun ω i=>lineField dfix (a i) ω
    let B := ∑ i,∫ ω,(144*S*Z ω i)^2 ∂environmentLaw dfix
    (∑ i,∫ ω,(eval (Z ω) (shiftedDatumPolynomial S p q i))^2 ∂environmentLaw dfix)=
      (∑ i,p i^2)+(∑ i,q i^2)+B := by
  dsimp only
  rw [Fintype.sum_sum_type]
  simp only [shiftedDatumPolynomial,meanShiftPolynomial,Sum.elim_inl,Sum.elim_inr,map_add,eval_C,map_mul,eval_X,add_zero,integral_const,probReal_univ,one_smul]
  have h (i : Axis) : MemLp (fun ω=>144*S*lineField dfix (a i) ω) 2 (environmentLaw dfix) :=
    (Lp.memLp (lineField dfix (a i))).const_mul _
  have hI (i : Axis) : Integrable (fun ω=>(q i-144*S*lineField dfix (a i) ω)^2) (environmentLaw dfix) := by
    simpa only [Real.norm_eq_abs,sq_abs,Pi.sub_apply] using ((memLp_const (q i)).sub (h i)).integrable_norm_pow (by norm_num)
  have he (ω : Environment dfix) (i : Axis) : q i+ -(144*S)*lineField dfix (a i) ω=q i-144*S*lineField dfix (a i) ω := by ring
  simp_rw [he,←integral_finsetSum _ (fun i _=>hI i),integral_sum_shift_sq]
  ring

theorem sum_integral_meanShift_polynomial_sq (a : Axis→lp (fun _ : LineIndex dfix=>ℝ) 2) (S : ℝ) :
    (∑ i,∫ ω,(eval (fun j=>lineField dfix (a j) ω) (meanShiftPolynomial S i))^2 ∂environmentLaw dfix)=
      ∑ i,∫ ω,(144*S*lineField dfix (a i) ω)^2 ∂environmentLaw dfix := by
  rw [Fintype.sum_sum_type]
  simp only [meanShiftPolynomial,Sum.elim_inl,Sum.elim_inr,map_zero,map_mul,eval_C,eval_X,zero_pow (by norm_num : 2≠0),integral_zero,sum_const_zero,zero_add,neg_mul,neg_sq]

end OrientedLines

namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

set_option maxHeartbeats 4000000 in
/-- Mean-energy comparison for actual cutoffs with explicit finite-scale
remainders. The two stream moments and the canonical mean are the inputs;
all random-data replacements and signed pairings are discharged here. -/
theorem integral_cutoff_mean_upper_explicit (e : ℕ≃LineIndex dfix)
    (U : Box 3) (R : ℕ) (hR : 1≤R) (hsize : ∀ j,U.size j=R) (hU : 0<U.volume)
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    {c s ν V : ℝ} (hc : 0<c) (hσ : ∀ i j,1≤σ i j) (hs : ∀ i j,σ i j≤s)
    (hν : 3≤ν) (hνs : ν≤s) (hV : 0≤V) (hrange : c*s^(3/2:ℝ)≤1+Real.log (R:ℝ))
    (L S : ℝ) (hRL : (R:ℝ)≤L) (hS : 100000000≤S) (hsS : s≤S) (hVS : V≤S)
    (p q : Axis→ℝ) (hpq : (∑ i,p i^2)+(∑ i,q i^2)≤1) (b₁ : ℕ) (B₀ T₀ : ℝ) :
    let μ := environmentLaw dfix
    let a₀ := fun i : Axis=>if (i:ℕ)<dfix then s else ν
    let hσ' := fun i j=>zero_lt_one.trans_le (hσ i j)
    let m₀ := lineCutoffMultipliers σ hσ' (inv_pos.mpr (show 0<(R:ℝ) by exact_mod_cast (show 0<R by omega)))
    let m₁ := lineCutoffMultipliers σ hσ' (inv_pos.mpr (lt_of_lt_of_le (show 0<(R:ℝ) by exact_mod_cast (show 0<R by omega)) hRL))
    let hν' : 0<ν := by linarith
    let N : Matrix (Axis⊕Axis) (Axis⊕Axis) ℝ := fun i j=>∫ ω,U.normalizedCoarseMatrix hU hν' (multiplierPlaquette m₀ ω) a₀ i j ∂μ
    let B : Matrix Axis Axis ℝ := Matrix.of fun i j=>U.meanCoarseBil μ hU (fun _ _=>hν') (multiplierPlaquette m₀)
      (Pi.single i 1,0) (Pi.single j 1,0)
    let Δ := Matrix.diagonal fun i=>(Real.sqrt (a₀ i))⁻¹
    let δ := (Δ*B*Δ-1).trace
    let x := Sum.elim p q
    let P := datumEquiv 3 (Box.normalizationWeight a₀*x)
    let F := fun ω=>U.streamOp (multiplierPlaquette (m₁-m₀) ω) (constField P.1)
    let E := 20*δ/ν+(30+2688*(2/c)*(3*(2/c)+3*(2/c)^2+884736*(2/c)*(2+Real.pi^2)))/s
    let G := fun z : ℝ=>12/ν*
      (405*(Real.exp 3)^2*(9*z+6*S^(4+19802)*(R:ℝ)^(-(1:ℝ)/2))*E+
        (6*Real.exp 3)^2*(4*S^(4+26402)*(R:ℝ)^(-(1:ℝ)/2)))
    let ε := 36*S^(4+b₁+19802)*(R:ℝ)^(-(1:ℝ)/2)
    let ρ := ((2*Real.sqrt V+1)*324+12)/Real.sqrt ν*Real.exp 3*S^9900*(R:ℝ)^(-(1:ℝ)/2)
    (∀ i j,‖m₀ i j‖^2≤V) → (∀ i j,‖m₁ i j‖^2≤V) →
    (∀ P Q : Datum 3,U.meanCoarseBil μ hU (fun _ _=>hν') (multiplierPlaquette m₀) P Q=
      U.meanCoarseBil μ hU (fun _ _=>hν') (multiplierPlaquette m₀) (P.1,0) (Q.1,0)+∑ i,(a₀ i)⁻¹*(P.2 i*Q.2 i)) →
    (∀ i,(∫ ω,U.coarseForm (fun _ _=>ν) (multiplierPlaquette m₀ ω) 0 (Pi.single i (Real.sqrt (a₀ i))) ∂μ)=1) →
    (∀ i j,1+|N i j|≤S^b₁) → x ⬝ᵥ (N *ᵥ x)≤2 →
    (∫ ω,∑ i,((Real.sqrt (a₀ i))⁻¹*U.edgeMean (F ω) i)^2 ∂μ)≤B₀ →
    (∫ ω,U.edgeInner (fun x i=>Real.sqrt ν⁻¹*(F ω x i-U.edgeMean (F ω) i))
      (fun x i=>Real.sqrt ν⁻¹*(F ω x i-U.edgeMean (F ω) i)) ∂μ)≤T₀ →
    (∫ ω,U.coarseForm (fun _ _=>ν) (multiplierPlaquette m₁ ω) P.1 P.2 ∂μ)≤
      x ⬝ᵥ (N *ᵥ x)+2*(B₀+ε)+8*max T₀ (G (1+B₀))+4*ρ+2*Real.sqrt 2*Real.sqrt (G B₀) := by
  dsimp only
  intro hm₀ hm₁ hcanon hflux hN hK hB hT
  let μ := environmentLaw dfix
  have hR₁ : 1≤(R:ℝ) := by exact_mod_cast hR
  have hR₀ : 0<(R:ℝ) := by linarith
  have hL₀ : 0<L := by linarith
  have hν₀ : 0<ν := by linarith
  have hs₀ : 0<s := by linarith
  let a₀ := fun i : Axis=>if (i:ℕ)<dfix then s else ν
  let hσ' := fun i j=>zero_lt_one.trans_le (hσ i j)
  let m₀ := lineCutoffMultipliers σ hσ' (inv_pos.mpr hR₀)
  let m₁ := lineCutoffMultipliers σ hσ' (inv_pos.mpr hL₀)
  let N : Matrix (Axis⊕Axis) (Axis⊕Axis) ℝ := fun i j=>∫ ω,U.normalizedCoarseMatrix hU hν₀ (multiplierPlaquette m₀ ω) a₀ i j ∂μ
  let B : Matrix Axis Axis ℝ := Matrix.of fun i j=>U.meanCoarseBil μ hU (fun _ _=>hν₀) (multiplierPlaquette m₀)
    (Pi.single i 1,0) (Pi.single j 1,0)
  let Δ := Matrix.diagonal fun i=>(Real.sqrt (a₀ i))⁻¹
  let δ := (Δ*B*Δ-1).trace
  let x := Sum.elim p q
  let P := fun (x : Axis⊕Axis→ℝ)=>datumEquiv 3 (Box.normalizationWeight a₀*x)
  let F := fun ω=>U.streamOp (multiplierPlaquette (m₁-m₀) ω) (constField (P x).1)
  let E := 20*δ/ν+(30+2688*(2/c)*(3*(2/c)+3*(2/c)^2+884736*(2/c)*(2+Real.pi^2)))/s
  let G := fun z : ℝ=>12/ν*
    (405*(Real.exp 3)^2*(9*z+6*S^(4+19802)*(R:ℝ)^(-(1:ℝ)/2))*E+
      (6*Real.exp 3)^2*(4*S^(4+26402)*(R:ℝ)^(-(1:ℝ)/2)))
  let ε := 36*S^(4+b₁+19802)*(R:ℝ)^(-(1:ℝ)/2)
  let ρ := ((2*Real.sqrt V+1)*324+12)/Real.sqrt ν*Real.exp 3*S^9900*(R:ℝ)^(-(1:ℝ)/2)
  have ha₀ (i : Axis) : 1≤a₀ i ∧ a₀ i≤S := by dsimp [a₀]; split <;> constructor <;> linarith
  have hsize₀ (i : Axis) : 0<U.size i := by rw [hsize]; omega
  have hsize₁ (i : Axis) : (U.size i:ℝ)≤R := by rw [hsize]
  have hνS : ν≤S := hνs.trans hsS
  have hp : ∑ i,p i^2≤1 := by linarith [Finset.sum_nonneg (s:=(Finset.univ : Finset Axis)) (f:=fun i=>q i^2) (fun _ _=>sq_nonneg _)]
  have hnorm {z : ℝ} (hz : 0≤z) (hzV : z^2≤V) : z≤S := by
    have hSS : S≤S^2 := by nlinarith
    exact (sq_le_sq₀ hz (by linarith)).mp (hzV.trans (hVS.trans hSS))
  obtain ⟨a,ha,hcoef,hcancel,hshift⟩ := exists_band_mean_lineForms U hU hsize₀ σ hσ' (R:ℝ) L S
    hR₁ hRL hS a₀ (fun i=>(ha₀ i).1) p hp
    (fun i j=>hnorm (norm_nonneg _) (hm₀ i j)) (fun i j=>hnorm (norm_nonneg _) (hm₁ i j))
  let H := fun ω i=>144*S*lineField dfix (a i) ω
  let d := fun ω=>Sum.elim (0:Axis→ℝ) (fun i=>-H ω i)
  let X := fun ω=>x+d ω
  let B' := ∑ i,∫ ω,(H ω i)^2 ∂μ
  let Y := fun ω z=>U.fineResponse hU hν₀ (multiplierPlaquette m₀ ω) (P z)
  let D := fun ω z=>U.projectedResponse hU hν₀ (multiplierPlaquette m₀ ω) (multiplierPlaquette (m₁-m₀) ω) (P z)
  let Q := fun ω=>U.secondResponse (-(Real.sqrt ν)⁻¹ • U.weightedEdgeRestrict (F ω-constField (U.edgeMean (F ω))))
  have hP : P x=(fun i=>p i/Real.sqrt (a₀ i),fun i=>Real.sqrt (a₀ i)*q i) :=
    normalizedDatum_eq a₀ p q
  have hsh : ∀ᵐ ω ∂μ,∀ i,H ω i=(Real.sqrt (a₀ i))⁻¹*U.edgeMean (F ω) i := by
    filter_upwards [hshift] with ω hω
    intro i
    dsimp only [F]
    rw [hP]
    exact (hω i).symm
  have hH (i : Axis) : MemLp (fun ω=>H ω i) 2 μ := (Lp.memLp (lineField dfix (a i))).const_mul _
  have hH₂ (i : Axis) : Integrable (fun ω=>(H ω i)^2) μ := (hH i).integrable_sq
  have hBB : B'≤B₀ := by
    change (∑ i,∫ ω,(H ω i)^2 ∂μ)≤B₀
    rw [←integral_finsetSum _ (fun i _=>hH₂ i)]
    apply le_trans _ hB
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [hsh] with ω hω
    exact Finset.sum_congr rfl fun i _=>by rw [hω i]
  have hTT : (∫ ω,‖Q ω‖^2 ∂μ)≤T₀ := by
    refine le_trans ?_ hT
    apply le_of_eq
    apply integral_congr_ae
    exact Eventually.of_forall fun ω=>by
      dsimp only [Q]
      rw [U.norm_sq_secondResponse,←map_smul,U.norm_sq_weightedEdgeRestrict]
      unfold Box.edgeInner
      congr 1
      apply Finset.sum_congr rfl
      intro e _
      have hr : (Real.sqrt ν)⁻¹=Real.sqrt ν⁻¹ := by rw [Real.sqrt_inv]
      simp only [Pi.smul_apply,smul_eq_mul,Pi.sub_apply,constField,hr]
      ring
  obtain ⟨hYc,hYd,hYQ,hYdd⟩ := integral_fineResponse_shifted_le e m₀ U hU (show 1≤ν by linarith)
    hV hm₀ a₀ a ha (R:ℝ) S hR₁ hcoef hcancel hS hνS hVS ha₀ p q hpq hcanon b₁ hN
  have hYc₂ : (∫ ω,‖Y ω x‖^2 ∂μ)≤2 := by
    refine le_trans ?_ hK
    apply le_of_eq
    change (∫ ω,‖Y ω x‖^2 ∂μ)=x ⬝ᵥ (N *ᵥ x)
    simp_rw [Y,P,U.fineResponse_norm_sq_eq]
    exact (dot_expected_normalizedCoarseMatrix U hU hν₀ m₀ a₀ x).symm
  let pc := shiftedDatumPolynomial S p q
  let pd := meanShiftPolynomial S
  let Z := fun ω i=>lineField dfix (a i) ω
  have hec (ω : Environment dfix) : (fun i=>eval (Z ω) (pc i))=X ω := by
    funext i; cases i <;> simp [pc,shiftedDatumPolynomial,meanShiftPolynomial,Z,X,x,d,H]
  have hed (ω : Environment dfix) : (fun i=>eval (Z ω) (pd i))=d ω := by
    funext i; cases i <;> simp [pd,meanShiftPolynomial,Z,d,H]
  have hpc (i : Axis⊕Axis) : (pc i).totalDegree≤2 := (shiftedDatumPolynomial_degree S p q i).trans (by norm_num)
  have hpd (i : Axis⊕Axis) : (pd i).totalDegree≤2 := (meanShiftPolynomial_degree S i).trans (by norm_num)
  have hc' (i : Axis⊕Axis) : coeffAbsSum (pc i)≤S^2 := coeffAbsSum_shiftedDatumPolynomial_le S hS p q hpq i
  have hd' (i : Axis⊕Axis) : coeffAbsSum (pd i)≤S^2 :=
    (coeffAbsSum_meanShiftPolynomial_le S hS i).trans (by nlinarith)
  have hh := integral_normalized_band_projection_le e U R hR hsize hU σ hc hσ hs hν hνs hV hrange a ha
    (show 0≤1/(R:ℝ) by positivity) hcoef L 1 S hRL zero_le_one (le_refl _) (le_refl _) hS hsS hVS (by linarith)
    pc 2 hpc hc' hm₀ hcancel hflux
  have hh' := integral_normalized_band_projection_le e U R hR hsize hU σ hc hσ hs hν hνs hV hrange a ha
    (show 0≤1/(R:ℝ) by positivity) hcoef L 1 S hRL zero_le_one (le_refl _) (le_refl _) hS hsS hVS (by linarith)
    pd 2 hpd hd' hm₀ hcancel hflux
  have hδ : 0≤δ := hh.1
  have hEpos : 0≤E := by dsimp [E]; positivity
  have hGmono : Monotone G := by
    intro z z' hzz
    dsimp [G]
    gcongr
  have hXae (i : Axis⊕Axis) : AEMeasurable (fun ω=>X ω i) μ := by
    cases i with
    | inl i =>
      have he : (fun ω=>X ω (Sum.inl i))=(fun _=>p i) := by funext ω; simp [X,x,d]
      rw [he]; exact aemeasurable_const
    | inr i =>
      change AEMeasurable (fun ω=>q i+ -H ω i) μ
      exact aemeasurable_const.add (hH i).aemeasurable.neg
  have hdae (i : Axis⊕Axis) : AEMeasurable (fun ω=>d ω i) μ := by
    cases i with
    | inl i => exact aemeasurable_const
    | inr i => exact (hH i).aemeasurable.neg
  have hDX₂ : Integrable (fun ω=>‖D ω (X ω)‖^2) μ := by
    have hI := hh.2.1
    change Integrable (fun ω=>ν⁻¹*‖U.gradientProjection (U.weightedEdgeRestrict
      (U.streamOp (multiplierPlaquette (m₁-m₀) ω) (grad (U.minimisingPotential hU (fun _ _=>hν₀)
        (multiplierPlaquette m₀ ω) (P (fun i=>eval (Z ω) (pc i)))))))‖^2) μ at hI
    simp_rw [hec,←U.norm_sq_projectedResponse] at hI
    exact hI
  have hDd₂ : Integrable (fun ω=>‖D ω (d ω)‖^2) μ := by
    have hI := hh'.2.1
    change Integrable (fun ω=>ν⁻¹*‖U.gradientProjection (U.weightedEdgeRestrict
      (U.streamOp (multiplierPlaquette (m₁-m₀) ω) (grad (U.minimisingPotential hU (fun _ _=>hν₀)
        (multiplierPlaquette m₀ ω) (P (fun i=>eval (Z ω) (pd i)))))))‖^2) μ at hI
    simp_rw [hed,←U.norm_sq_projectedResponse] at hI
    exact hI
  have hDX := (memLp_two_iff_integrable_sq_norm
    (aestronglyMeasurable_projectedResponse U hU hν₀ m₀ (m₁-m₀) a₀ X hXae)).mpr hDX₂
  have hDd := (memLp_two_iff_integrable_sq_norm
    (aestronglyMeasurable_projectedResponse U hU hν₀ m₀ (m₁-m₀) a₀ d hdae)).mpr hDd₂
  have hDc : MemLp (fun ω=>D ω x) 2 μ := by
    have he (ω : Environment dfix) : D ω x=D ω (X ω)-D ω (d ω) := by
      dsimp only [D,X,P]
      rw [normalizedDatum_add,map_add,add_sub_cancel_right]
    simp_rw [he]
    exact hDX.sub hDd
  have hDXb : (∫ ω,‖D ω (X ω)‖^2 ∂μ)≤G (1+B₀) := by
    have h := hh.2.2
    change (∫ ω,ν⁻¹*‖U.gradientProjection (U.weightedEdgeRestrict
      (U.streamOp (multiplierPlaquette (m₁-m₀) ω) (grad (U.minimisingPotential hU (fun _ _=>hν₀)
        (multiplierPlaquette m₀ ω) (P (fun i=>eval (Z ω) (pc i)))))))‖^2 ∂μ)≤
      G (∑ i,∫ ω,(eval (Z ω) (pc i))^2 ∂μ) at h
    simp_rw [hec,←U.norm_sq_projectedResponse] at h
    refine h.trans (hGmono ?_)
    change (∑ i,∫ ω,(eval (Z ω) (pc i))^2 ∂μ)≤1+B₀
    rw [sum_integral_shifted_polynomial_sq a S p q]
    exact add_le_add hpq hBB
  have hDdb : (∫ ω,‖D ω (d ω)‖^2 ∂μ)≤G B₀ := by
    have h := hh'.2.2
    change (∫ ω,ν⁻¹*‖U.gradientProjection (U.weightedEdgeRestrict
      (U.streamOp (multiplierPlaquette (m₁-m₀) ω) (grad (U.minimisingPotential hU (fun _ _=>hν₀)
        (multiplierPlaquette m₀ ω) (P (fun i=>eval (Z ω) (pd i)))))))‖^2 ∂μ)≤
      G (∑ i,∫ ω,(eval (Z ω) (pd i))^2 ∂μ) at h
    simp_rw [hed,←U.norm_sq_projectedResponse] at h
    refine h.trans (hGmono ?_)
    change (∑ i,∫ ω,(eval (Z ω) (pd i))^2 ∂μ)≤B₀
    rw [sum_integral_meanShift_polynomial_sq a S]
    exact hBB
  have hYE : |∫ ω,⟪Y ω x,Q ω⟫ ∂μ|≤ρ := by
    have h := (abs_integral_band_constant_residual_pair_le e U hU hsize₀ σ hσ' (show 1≤ν by linarith)
      hV a₀ (R:ℝ) L S hR₁ hRL hsize₁ hS hνS hVS ha₀ p q hpq hm₀ hm₁).2
    simp_rw [Y,Q,U.inner_secondResponse,U.fineResponse_eq,F,hP] 
    refine h.trans ?_
    dsimp [ρ]
    gcongr
    linarith
  have hYD : |∫ ω,⟪Y ω x,D ω x⟫ ∂μ|≤ρ := by
    have h := (abs_integral_band_projection_residual_pair_le e U hU σ hσ' (show 1≤ν by linarith)
      hV a₀ (R:ℝ) L S hR₁ hRL hsize₁ hS hνS hVS ha₀ p q hpq hm₀).2
    simp_rw [Y,D,U.projectedResponse_eq,U.inner_secondResponse,U.fineResponse_eq,hP]
    refine h.trans ?_
    dsimp [ρ]
    gcongr
    nlinarith [Real.sqrt_nonneg V]
  have hYQ' : (∫ ω,‖Y ω (X ω)‖^2 ∂μ)≤x ⬝ᵥ (N *ᵥ x)+B₀+ε := by
    change (∫ ω,‖Y ω (X ω)‖^2 ∂μ)≤x ⬝ᵥ (N *ᵥ x)+B'+ε at hYQ
    exact hYQ.trans (by linarith only [hBB])
  have hYdd' : (∫ ω,‖Y ω (d ω)‖^2 ∂μ)≤B₀+ε := by
    change (∫ ω,‖Y ω (d ω)‖^2 ∂μ)≤B'+ε at hYdd
    exact hYdd.trans (by linarith only [hBB])
  have h := integral_coarseForm_upper_of_corrected_estimates U hU hν₀ m₀ m₁ a₀
    (fun i=>by linarith [(ha₀ i).1]) p q H hsh hYc hYd hDc hDd
    (x ⬝ᵥ (N *ᵥ x)+B₀+ε) (B₀+ε) (max T₀ (G (1+B₀))) (G B₀) ρ
    hYc₂ hYdd' (hTT.trans (le_max_left _ _)) (hDXb.trans (le_max_right _ _)) hDdb hYQ' hYE hYD
  exact h.trans_eq (by ring)

end OrientedLines
