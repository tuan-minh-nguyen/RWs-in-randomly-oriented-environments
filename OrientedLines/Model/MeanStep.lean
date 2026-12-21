module

public import OrientedLines.Model.MeanUpper
public import OrientedLines.Model.MeanBandVariance
public import OrientedLines.Model.MeanMatrixBounds
public import OrientedLines.Analysis.ExplicitMeanScale
/-! # Lemma 4.4: comparison of two mean energies -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped RealInnerProductSpace ENNReal NNReal Topology
namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem canonical_flux_normalized (U : Box 3) (hU : 0<U.volume) {ν : ℝ} (hν : 0<ν)
    (m : StreamMultipliers dfix (2*Real.pi)) (s : Axis→ℝ) (hs : ∀ i,0<s i)
    (hcanon : ∀ P Q : Datum 3,U.meanCoarseBil (environmentLaw dfix) hU (fun _ _=>hν) (multiplierPlaquette m) P Q=
      U.meanCoarseBil (environmentLaw dfix) hU (fun _ _=>hν) (multiplierPlaquette m) (P.1,0) (Q.1,0)+∑ i,(s i)⁻¹*(P.2 i*Q.2 i)) :
    ∀ i,(∫ ω,U.coarseForm (fun _ _=>ν) (multiplierPlaquette m ω) 0 (Pi.single i (Real.sqrt (s i))) ∂environmentLaw dfix)=1 := by
  intro i
  rw [integral_coarseForm_flux_single_smul U hU ν hν,Real.sq_sqrt (hs i).le]
  have he : (∫ ω,U.coarseForm (fun _ _=>ν) (multiplierPlaquette m ω) 0 (Pi.single i 1) ∂environmentLaw dfix)=
      U.meanCoarseBil (environmentLaw dfix) hU (fun _ _=>hν) (multiplierPlaquette m) (0,Pi.single i 1) (0,Pi.single i 1) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun ω=>U.coarseForm_eq_coarseBil hU (fun _ _=>hν) (multiplierPlaquette m ω) (0,Pi.single i 1)
  rw [he]
  rw [hcanon]
  have hz : U.meanCoarseBil (environmentLaw dfix) hU (fun _ _=>hν) (multiplierPlaquette m) (0,0) (0,0)=0 := by
    rw [show ((0,0):Datum 3)=0 from rfl,←zero_smul ℝ (0:Datum 3),U.meanCoarseBil_smul_left,zero_mul]
  rw [hz,zero_add]
  have h : (∑ j,(s j)⁻¹*((Pi.single i (1:ℝ):Axis→ℝ) j*(Pi.single i (1:ℝ):Axis→ℝ) j))=(s i)⁻¹ := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Pi.single_eq_of_ne hj]
    · simp
  rw [h,mul_inv_cancel₀ (hs i).ne']

theorem cutoff_multipliers_sq_le_power (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    {s H R : ℝ} (hσ : ∀ i j,1≤σ i j) (hs : ∀ i j,σ i j≤s) (hs₁ : 1≤s)
    (hR : 1≤R) (hH : 0≤H) (hlog : Real.log R≤H*s^2) (hbig : Real.pi*(H+Real.log 5)/8≤s) :
    ∀ i j,‖lineCutoffMultipliers σ (fun i j=>zero_lt_one.trans_le (hσ i j)) (inv_pos.mpr (show 0<R by linarith)) i j‖^2≤s^4 := by
  intro i j
  have hR₀ : 0<R := by linarith
  have h := norm_sq_ballComplCutLp_anisotropic_le (card_transverse_axes i.1)
    (fun j=>zero_lt_one.trans_le (hσ i j)) (inv_pos.mpr hR₀)
    (by have hh := inv_le_one_of_one_le₀ hR; linarith : R⁻¹≤5) j
  have hprod : 1≤∏ k,σ i k := by
    simpa using (Finset.prod_le_prod (s:=univ) (f:=fun _ : {j : Axis // j≠i.1}=>(1:ℝ)) (g:=σ i) (fun _ _=>zero_le_one) (fun k _=>hσ i k))
  have hsqrt : 1≤Real.sqrt (∏ k,σ i k) := Real.one_le_sqrt.mpr hprod
  have hlog' : Real.log (5/R⁻¹)≤(H+Real.log 5)*s^2 := by
    rw [div_inv_eq_mul,Real.log_mul (by norm_num : (5:ℝ)≠0) hR₀.ne']
    have h5 : 0≤Real.log 5 := Real.log_nonneg (by norm_num)
    have hh : Real.log 5≤Real.log 5*s^2 := by nlinarith [mul_nonneg h5 (show 0≤s^2-1 by nlinarith)]
    nlinarith only [hlog,hh]
  have hlog₀ : 0≤Real.log (5/R⁻¹) := Real.log_nonneg (by rw [div_inv_eq_mul]; linarith)
  refine h.trans ?_
  calc
    _ ≤ (s/(8*Real.pi*1))*Real.pi^2*((H+Real.log 5)*s^2) := by
      gcongr
      exact hs i j
    _ = (Real.pi*(H+Real.log 5)/8)*s^3 := by field_simp
    _ ≤ s*s^3 := mul_le_mul_of_nonneg_right hbig (by positivity)
    _ = s^4 := by ring

/-- The two scale parameters, in the equivalent positive square-root notation. -/
noncomputable def meanStepT (dfix : ℕ) (s ν : ℝ) : ℝ :=
  if dfix=2 then (ν*Real.sqrt (s*ν))⁻¹ else (ν*s)⁻¹

theorem meanStepT_bounds {s ν : ℝ} (hν : 3≤ν) (hνs : ν≤s) (dfix : ℕ) :
    let t := meanStepT dfix s ν
    (s^2)⁻¹≤t ∧ (ν*s)⁻¹≤t ∧ t≤1 := by
  have hs : 1≤s := by linarith
  have hs₀ : 0<s := by linarith
  have hν₀ : 0<ν := by linarith
  have hroot : Real.sqrt (s*ν)≤s := by
    rw [Real.sqrt_le_iff]
    exact ⟨hs₀.le,by nlinarith [mul_le_mul_of_nonneg_left hνs hs₀.le]⟩
  have hroot₁ : 1≤Real.sqrt (s*ν) := Real.one_le_sqrt.mpr (by nlinarith)
  dsimp only [meanStepT]
  split
  · constructor
    · apply inv_le_inv₀ (by positivity) (by positivity) |>.2
      exact (mul_le_mul_of_nonneg_left hroot hν₀.le).trans (by nlinarith [mul_le_mul_of_nonneg_right hνs hs₀.le])
    · constructor
      · exact (inv_le_inv₀ (by positivity) (by positivity)).2 (mul_le_mul_of_nonneg_left hroot hν₀.le)
      · exact inv_le_one_of_one_le₀ (by nlinarith [mul_le_mul_of_nonneg_left hroot₁ hν₀.le])
  · exact ⟨(inv_le_inv₀ (by positivity) (by positivity)).2 (by nlinarith [mul_le_mul_of_nonneg_right hνs hs₀.le]),
      le_rfl,inv_le_one_of_one_le₀ (by nlinarith)⟩

theorem normalized_dyadic_band_le_meanStepT {s ν : ℝ} (hs : 0<s) (hν : 0<ν)
    (hd : dfix=2∨dfix=3) (b : ℕ) (i j : Axis) :
    let a := fun i : Axis=>if (i:ℕ)<dfix then s else ν
    let m := dyadicStreamBand (lineStreamDiagonal dfix s ν) (lineStreamDiagonal_pos hs hν) (b+1)
    ‖streamLineCoeffs m 0 i j‖^2/(a i*a j)≤2*Real.pi*Real.log 2*ν*meanStepT dfix s ν/s := by
  rcases hd with rfl|rfl
  · have h := norm_sq_streamLineCoeffs_dyadic_two_normalized_le hs hν b i j
    refine h.trans_eq ?_
    unfold meanStepT
    norm_num
    field_simp
  · have h := norm_sq_streamLineCoeffs_dyadic_three_normalized_le hs hν b i j
    refine h.trans_eq ?_
    unfold meanStepT
    norm_num
    field_simp

end OrientedLines

namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

set_option maxHeartbeats 5000000 in
/-- Lemma 4.4 for dyadic cubes at the canonical fine normalization. The
hypotheses are the canonical identities of Section 2 and the scale range,
with δ≤1 (in particular the regime of Proposition 4.2). -/
theorem exists_dyadic_mean_comparison_constant (e : ℕ≃LineIndex dfix) (hd : dfix=2∨dfix=3)
    (c₀ C₀ : ℝ) (hc : 0<c₀) (hC : 0≤C₀) :
    ∃ C s₀ : ℝ,0≤C ∧ 1≤s₀ ∧
      ∀ (U Q : Box 3) (N n : ℕ) (hU : ∀ i,U.size i=2^(N+n)) (hQ : ∀ i,Q.size i=2^N),
      ∀ (s ν : ℝ) (hν : 3≤ν) (hνs : ν≤s),s₀≤s →
      c₀*s^(3/2:ℝ)≤1+Real.log ((2:ℝ)^N) → Real.log ((2:ℝ)^(N+n))≤C₀*s^2 →
      let μ := environmentLaw dfix
      let hU : 0<U.volume := U.volume_pos_iff.mpr (by intro i; rw [hU]; positivity)
      let hQ : 0<Q.volume := Q.volume_pos_iff.mpr (by intro i; rw [hQ]; positivity)
      let hν₀ : 0<ν := by linarith
      let hs₀ : 0<s := by linarith
      let σ := lineStreamDiagonal dfix s ν
      let hσ := lineStreamDiagonal_pos (dfix:=dfix) hs₀ hν₀
      let a := fun i : Axis=>if (i:ℕ)<dfix then s else ν
      let m₀ := dyadicStreamCutoff σ hσ N
      let m₁ := dyadicStreamCutoff σ hσ (N+n)
      let B : Matrix Axis Axis ℝ := Matrix.of fun i j=>Q.meanCoarseBil μ hQ (fun _ _=>hν₀) (multiplierPlaquette m₀)
        (Pi.single i 1,0) (Pi.single j 1,0)
      let Δ := Matrix.diagonal fun i=>(Real.sqrt (a i))⁻¹
      let δ := (Δ*B*Δ-1).trace
      let t := meanStepT dfix s ν
      let b := 2*((n:ℝ)*Real.log 2)*ν*t/(Real.pi*s)
      (∀ P P' : Datum 3,Q.meanCoarseBil μ hQ (fun _ _=>hν₀) (multiplierPlaquette m₀) P P'=
        Q.meanCoarseBil μ hQ (fun _ _=>hν₀) (multiplierPlaquette m₀) (P.1,0) (P'.1,0)+∑ i,(a i)⁻¹*(P.2 i*P'.2 i)) →
      (∀ p : Axis→ℝ,(∑ i,a i*(p i)^2)≤Q.meanCoarseBil μ hQ (fun _ _=>hν₀) (multiplierPlaquette m₀) (p,0) (p,0)) →
      δ≤1 →
      ∀ x : Axis⊕Axis→ℝ,
      let M := fun T (hT : 0<T.volume) m=>∫ ω,x ⬝ᵥ (T.normalizedCoarseMatrix hT hν₀ (multiplierPlaquette m ω) a *ᵥ x) ∂μ
      M U hU m₁≤M Q hQ m₁ ∧ M Q hQ m₁≤M Q hQ m₀+C*(b+t+δ/ν^2)*(∑ i,x i^2) := by
  let A := 100000*Real.exp 3
  have hA : 1≤A := by dsimp [A]; have hh := Real.one_le_exp (by norm_num : 0≤(3:ℝ)); linarith
  obtain ⟨sA,hsA,hAbs⟩ := exists_scale_absorption c₀ A hc (by linarith) 120000 4
  let s₀ := max sA (max 100000000 (Real.pi*(C₀+Real.log 5)/8))
  let Cₑ := 20+(30+2688*(2/c₀)*(3*(2/c₀)+3*(2/c₀)^2+884736*(2/c₀)*(2+Real.pi^2)))
  let K := 1+864*Real.pi^2+10368*(2*Real.pi*Real.log 2)+
    12*405*(Real.exp 3)^2*9*Cₑ+12*405*(Real.exp 3)^2*6*Cₑ+12*(6*Real.exp 3)^2*4
  have hCₑ : 0≤Cₑ := by dsimp [Cₑ]; positivity
  have hK : 1≤K := by
    apply sub_nonneg.mp
    dsimp [K]
    ring_nf
    positivity
  refine ⟨100*K^2,s₀,by positivity,hsA.trans (le_max_left _ _),?_⟩
  intro U Q N n hU hQ s ν hν hνs hs hRange hlog
  dsimp only
  intro hcanon hlower hδ x
  let μ := environmentLaw dfix
  have hU₀ : 0<U.volume := U.volume_pos_iff.mpr (fun i=>by rw [hU]; positivity)
  have hQ₀ : 0<Q.volume := Q.volume_pos_iff.mpr (fun i=>by rw [hQ]; positivity)
  have hν₀ : 0<ν := by linarith
  have hs₀ : 0<s := by linarith
  have hs₁ : 1≤s := by linarith
  let σ := lineStreamDiagonal dfix s ν
  let hσ := lineStreamDiagonal_pos (dfix:=dfix) hs₀ hν₀
  let a := fun i : Axis=>if (i:ℕ)<dfix then s else ν
  let m₀ := dyadicStreamCutoff σ hσ N
  let m₁ := dyadicStreamCutoff σ hσ (N+n)
  let B : Matrix Axis Axis ℝ := Matrix.of fun i j=>Q.meanCoarseBil μ hQ₀ (fun _ _=>hν₀) (multiplierPlaquette m₀)
    (Pi.single i 1,0) (Pi.single j 1,0)
  let Δ := Matrix.diagonal fun i=>(Real.sqrt (a i))⁻¹
  let δ := (Δ*B*Δ-1).trace
  let t := meanStepT dfix s ν
  let b := 2*((n:ℝ)*Real.log 2)*ν*t/(Real.pi*s)
  let M := fun (T : Box 3) (hT : 0<T.volume) m x=>∫ ω,x ⬝ᵥ (T.normalizedCoarseMatrix hT hν₀ (multiplierPlaquette m ω) a *ᵥ x) ∂μ
  have hδ' : δ≤1 := hδ
  have ha (i : Axis) : 0<a i := by dsimp [a]; split <;> linarith
  have hca : ∀ P P' : Datum 3,Q.meanCoarseBil μ hQ₀ (fun _ _=>hν₀) (multiplierPlaquette m₀) P P'=
        Q.meanCoarseBil μ hQ₀ (fun _ _=>hν₀) (multiplierPlaquette m₀) (P.1,0) (P'.1,0)+∑ i,(a i)⁻¹*(P.2 i*P'.2 i) := hcanon
  have hlo : ∀ p : Axis→ℝ,(∑ i,a i*(p i)^2)≤Q.meanCoarseBil μ hQ₀ (fun _ _=>hν₀) (multiplierPlaquette m₀) (p,0) (p,0) := hlower
  have hflux := canonical_flux_normalized Q hQ₀ hν₀ m₀ a ha hca
  obtain ⟨hδ₀,hM,hentries⟩ := normalized_mean_matrix_bounds Q hQ₀ hν₀ m₀ a ha hca hlo
  change 0≤δ at hδ₀
  have ht₀' := meanStepT_bounds hν hνs dfix
  have ht : 0<t := lt_of_lt_of_le (by positivity : 0<(s^2)⁻¹) ht₀'.1
  have ht₁ : t≤1 := ht₀'.2.2
  have ht₂ : (ν*s)⁻¹≤t := ht₀'.2.1
  let γ := t+δ/ν^2
  have hγ : t≤γ := le_add_of_nonneg_right (by positivity)
  have hγ₂ : γ≤2 := by
    have hh : δ/ν^2≤1 := by rw [div_le_iff₀ (by positivity : 0<ν^2)]; nlinarith
    dsimp only [γ]; linarith
  have hb : 0≤b := by dsimp [b]; positivity
  change M U hU₀ m₁ x≤M Q hQ₀ m₁ x ∧ M Q hQ₀ m₁ x≤M Q hQ₀ m₀ x+100*K^2*(b+t+δ/ν^2)*(∑ i,x i^2)
  refine ⟨integral_normalizedCoarseMatrix_dyadic_mean_lower U Q N n hU hQ hν₀ σ hσ a x,?_⟩
  have hUnit (p q : Axis→ℝ) (hpq : (∑ i,p i^2)+(∑ i,q i^2)≤1) :
      M Q hQ₀ m₁ (Sum.elim p q)≤M Q hQ₀ m₀ (Sum.elim p q)+100*K^2*(b+γ) := by
    let z := Sum.elim p q
    let S := s^4
    let R : ℕ := 2^N
    let L : ℝ := 2^(N+n)
    let V := 2*Real.pi*Real.log 2*ν*t/s
    let B₀ := 864*(n:ℝ)*V
    let T₀ := 10368*V*(s/ν)
    let E := 20*δ/ν+(Cₑ-20)/s
    let G := fun w : ℝ=>12/ν*
      (405*(Real.exp 3)^2*(9*w+6*S^(4+19802)*(R:ℝ)^(-(1:ℝ)/2))*E+
        (6*Real.exp 3)^2*(4*S^(4+26402)*(R:ℝ)^(-(1:ℝ)/2)))
    let ε := 36*S^(4+1+19802)*(R:ℝ)^(-(1:ℝ)/2)
    let ρ := ((2*Real.sqrt S+1)*324+12)/Real.sqrt ν*Real.exp 3*S^9900*(R:ℝ)^(-(1:ℝ)/2)
    let P := datumEquiv 3 (Box.normalizationWeight a*z)
    let F := fun ω=>Q.streamOp (multiplierPlaquette (m₁-m₀) ω) (constField P.1)
    have hP : P=(fun i=>p i/Real.sqrt (a i),fun i=>Real.sqrt (a i)*q i) := normalizedDatum_eq a p q
    have hS : 100000000≤S := by
      have hh : 100000000≤s := (le_max_left _ _).trans ((le_max_right _ _).trans hs)
      have hss : s≤s^4 := by simpa only [pow_one] using pow_le_pow_right₀ hs₁ (show 1≤4 by omega)
      exact hh.trans hss
    have hsS : s≤S := by
      dsimp [S]; simpa only [pow_one] using pow_le_pow_right₀ hs₁ (show 1≤4 by omega)
    have hσ₁ (i j) : 1≤σ i j := by dsimp [σ,lineStreamDiagonal]; split <;> linarith
    have hσs (i j) : σ i j≤s := by dsimp [σ,lineStreamDiagonal]; split <;> linarith
    have hBig : Real.pi*(C₀+Real.log 5)/8≤s := (le_max_right _ _).trans ((le_max_right _ _).trans hs)
    have hR : 1≤R := by
      have hh : 0<R := by dsimp [R]; positivity
      omega
    have hR₁ : 1≤(R:ℝ) := by exact_mod_cast hR
    have hR₀ : 0<(R:ℝ) := by linarith
    have hL : (R:ℝ)≤L := by dsimp [R,L]; push_cast; exact pow_le_pow_right₀ (by norm_num) (by omega)
    have hL₁ : 1≤L := hR₁.trans hL
    have hrange : c₀*s^(3/2:ℝ)≤1+Real.log (R:ℝ) := by simpa [R] using hRange
    have hlogL : Real.log L≤C₀*s^2 := hlog
    have hlogR : Real.log (R:ℝ)≤C₀*s^2 := (Real.log_le_log hR₀ hL).trans hlogL
    have hm₀eq : m₀=lineCutoffMultipliers σ hσ (inv_pos.mpr hR₀) := by
      dsimp [m₀,dyadicStreamCutoff,R]; congr 1; push_cast; rw [inv_pow]
    have hm₁eq : m₁=lineCutoffMultipliers σ hσ (inv_pos.mpr (by linarith : 0<L)) := by
      dsimp [m₁,dyadicStreamCutoff,L]; congr 1; rw [inv_pow]
    have hm₀ (i j) : ‖m₀ i j‖^2≤S := by
      rw [hm₀eq]; exact cutoff_multipliers_sq_le_power σ hσ₁ hσs hs₁ hR₁ hC hlogR hBig i j
    have hm₁ (i j) : ‖m₁ i j‖^2≤S := by
      rw [hm₁eq]; exact cutoff_multipliers_sq_le_power σ hσ₁ hσs hs₁ hL₁ hC hlogL hBig i j
    have hentries' (i j : Axis⊕Axis) : 1+|∫ ω,Q.normalizedCoarseMatrix hQ₀ hν₀ (multiplierPlaquette m₀ ω) a i j ∂μ|≤S^1 := by
      have h := hentries i j
      change |∫ ω,Q.normalizedCoarseMatrix hQ₀ hν₀ (multiplierPlaquette m₀ ω) a i j ∂μ|≤1+δ at h
      rw [pow_one]; linarith
    have hp : ∑ i,p i^2≤1 := by linarith [sum_nonneg (s:=(univ:Finset Axis)) (f:=fun i=>q i^2) (fun _ _=>sq_nonneg _)]
    have hz : ∑ i,z i^2≤1 := by rw [Fintype.sum_sum_type]; exact hpq
    have hKz : M Q hQ₀ m₀ z≤2 := by
      have h := (hM z).2
      rw [dot_expected_normalizedCoarseMatrix Q hQ₀ hν₀ m₀ a z] at h
      exact h.trans (by nlinarith [mul_le_mul_of_nonneg_left hz (show 0≤1+δ by linarith)])
    have hV : 0≤V := by dsimp [V]; positivity
    have hvar (k : ℕ) (_ : k∈range n) (i j : Axis) :
        ‖streamLineCoeffs (dyadicStreamBand σ hσ (N+k+1)) 0 i j‖^2/(a i*a j)≤V :=
      normalized_dyadic_band_le_meanStepT hs₀ hν₀ hd (N+k) i j
    have hB₀ : (∫ ω,∑ i,((Real.sqrt (a i))⁻¹*Q.edgeMean (F ω) i)^2 ∂μ)≤B₀ := by
      dsimp only [F]; rw [hP]
      exact (integral_dyadic_normalized_stream_mean_sq_le Q (fun i=>by rw [hQ]; positivity)
        N n σ hσ a ha p hV hvar).trans (by dsimp [B₀]; nlinarith [mul_le_mul_of_nonneg_left hp (show 0≤864*(n:ℝ)*V by positivity)])
    have hT₀ : (∫ ω,Q.edgeInner (fun x i=>Real.sqrt ν⁻¹*(F ω x i-Q.edgeMean (F ω) i))
      (fun x i=>Real.sqrt ν⁻¹*(F ω x i-Q.edgeMean (F ω) i)) ∂μ)≤T₀ := by
      dsimp only [F]; rw [hP]
      exact (integral_dyadic_constant_trial_oscillation_le Q N n hQ σ hσ a ha (S:=s) (V:=V) hν₀
        (fun i=>by dsimp [a]; split <;> linarith) hV hvar p).trans
        (by dsimp [T₀]; nlinarith [mul_le_mul_of_nonneg_left hp (show 0≤10368*V*(s/ν) by positivity)])
    have habs : A*S^30000*(R:ℝ)^(-(1:ℝ)/2)≤(s^4)⁻¹ := by
      have h := hAbs s (R:ℝ) ((le_max_left _ _).trans hs) hR₁ hrange
      simpa only [S,←pow_mul,show (4:ℕ)*30000=120000 by decide] using h
    have herr := (explicit_mean_remainders_le c₀ s ν t b δ S (R:ℝ) (n:ℝ)
      hc hs₀ hs₁ hν hν₀ hS hR₁ (by positivity) ht ht₁ ht₂ ht₀'.1 hδ₀ hδ' rfl habs).2
    change 2*(B₀+ε)+8*max T₀ (G (1+B₀))+4*ρ+2*Real.sqrt 2*Real.sqrt (G B₀)≤100*K^2*(b+γ) at herr
    have h := integral_cutoff_mean_upper_explicit e Q R hR hQ hQ₀ σ hc hσ₁ hσs hν hνs (show 0≤S by positivity)
      hrange L S hL hS hsS le_rfl p q hpq 1 B₀ T₀
    dsimp only at h
    rw [←hm₀eq,←hm₁eq] at h
    have h := h hm₀ hm₁ hca hflux hentries' (by
      rw [dot_expected_normalizedCoarseMatrix]; exact hKz) hB₀ hT₀
    have heE : Cₑ-20=30+2688*(2/c₀)*(3*(2/c₀)+3*(2/c₀)^2+884736*(2/c₀)*(2+Real.pi^2)) := by dsimp [Cₑ]; ring
    rw [←heE] at h
    rw [dot_expected_normalizedCoarseMatrix Q hQ₀ hν₀ m₀ a z] at h
    change (∫ ω,Q.coarseForm (fun _ _=>ν) (multiplierPlaquette m₁ ω) P.1 P.2 ∂μ)≤
      M Q hQ₀ m₀ z+2*(B₀+ε)+8*max T₀ (G (1+B₀))+4*ρ+2*Real.sqrt 2*Real.sqrt (G B₀) at h
    change M Q hQ₀ m₁ z≤M Q hQ₀ m₀ z+100*K^2*(b+γ)
    have hleft : M Q hQ₀ m₁ z=∫ ω,Q.coarseForm (fun _ _=>ν) (multiplierPlaquette m₁ ω) P.1 P.2 ∂μ := by
      dsimp only [M]
      simp_rw [Q.dot_normalizedCoarseMatrix_eq_coarseForm hQ₀ hν₀]
      rfl
    rw [hleft]
    linarith only [h,herr]
  -- Homogeneity gives the estimate for every datum, not only unit data.
  let r := Real.sqrt (∑ i,x i^2)
  have hr₂ : r^2=∑ i,x i^2 := Real.sq_sqrt (sum_nonneg fun _ _=>sq_nonneg _)
  by_cases hr : r=0
  · have hx : x=0 := by
      funext i
      have hh : x i^2≤∑ j,x j^2 := Finset.single_le_sum (f:=fun i=>x i^2) (fun _ _=>sq_nonneg _) (mem_univ i)
      rw [←hr₂,hr] at hh
      change x i=0
      nlinarith only [hh]
    simp [hx,M]
  · let y := r⁻¹ • x
    have hysq : ∑ i,y i^2=1 := by
      dsimp only [y]; simp only [Pi.smul_apply,smul_eq_mul,mul_pow,←Finset.mul_sum,←hr₂,inv_pow]
      exact inv_mul_cancel₀ (pow_ne_zero _ hr)
    let p := fun i=>y (Sum.inl i)
    let q := fun i=>y (Sum.inr i)
    have hy : Sum.elim p q=y := by funext i; cases i <;> rfl
    have hpq : (∑ i,p i^2)+(∑ i,q i^2)≤1 := by rw [←hysq,Fintype.sum_sum_type]
    have h := hUnit p q hpq
    rw [hy] at h
    have hscale (m : StreamMultipliers dfix (2*Real.pi)) : M Q hQ₀ m x=r^2*M Q hQ₀ m y := by
      dsimp only [M]
      rw [←integral_const_mul]
      apply integral_congr_ae
      exact Eventually.of_forall fun ω=>by
        dsimp only [y]
        rw [Matrix.mulVec_smul,dotProduct_smul,smul_dotProduct]
        simp only [smul_eq_mul,←mul_assoc]
        field_simp [hr]
    rw [hscale m₁,hscale m₀,←hr₂]
    have hEq : b+γ=b+t+δ/ν^2 := by dsimp [γ]; ring
    rw [←hEq]
    nlinarith only [mul_le_mul_of_nonneg_left h (sq_nonneg r)]

end OrientedLines

open Real
namespace OrientedLines
theorem meanStep_two_t_eq_rpow {s ν : ℝ} (hs : 0<s) (hν : 0<ν) :
    (ν*Real.sqrt (s*ν))⁻¹=s^(-(1:ℝ)/2)*ν^(-(3:ℝ)/2) := by
  rw [show -(1:ℝ)/2=-(1/2) by ring,show -(3:ℝ)/2=-(3/2) by ring,Real.sqrt_mul hs.le,Real.sqrt_eq_rpow,Real.sqrt_eq_rpow,Real.rpow_neg hs.le,Real.rpow_neg hν.le]
  have h : ν^(3/2:ℝ)=ν*ν^(1/2:ℝ) := by
    rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hν,Real.rpow_one]
  rw [h]
  field_simp

theorem log_dyadic_ratio (N n : ℕ) :
    Real.log ((2:ℝ)^(N+n)/(2:ℝ)^N)=(n:ℝ)*Real.log 2 := by
  rw [pow_add]
  rw [show (2:ℝ)^N*2^n/(2:ℝ)^N=(2:ℝ)^n by field_simp]
  rw [Real.log_pow]
end OrientedLines
