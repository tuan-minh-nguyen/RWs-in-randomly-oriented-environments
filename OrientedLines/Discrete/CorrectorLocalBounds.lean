module

public import OrientedLines.Discrete.CorrectorLocalIdentity
public import OrientedLines.Discrete.CorrectorMaximum
public import OrientedLines.Discrete.AdjointFluxPairing

/-! # Deterministic bounds for the local densities and currents -/

@[expose] public section
open Finset MeasureTheory
namespace OrientedLines.Discrete.Box
variable {d : ℕ} (U : Box d)

theorem sqrt_edgeInner_eq_norm (F : Site d → Fin d → ℝ) :
    Real.sqrt (U.edgeInner F F) = ‖U.weightedEdgeRestrict F‖ := by
  rw [← U.norm_sq_weightedEdgeRestrict,Real.sqrt_sq (norm_nonneg _)]

theorem norm_weightedEdge_mul_le (F G : Site d → Fin d → ℝ) {M : ℝ}
    (hM : 0≤M) (hF : ∀ e∈U.edges, |F e.1 e.2|≤M) :
    ‖U.weightedEdgeRestrict (F*G)‖ ≤ M*‖U.weightedEdgeRestrict G‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hM (norm_nonneg _))).mp
  rw [mul_pow,U.norm_sq_weightedEdgeRestrict,U.norm_sq_weightedEdgeRestrict]
  unfold edgeInner
  rw [← mul_div_assoc,Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun e he=>?_
  have h := pow_le_pow_left₀ (abs_nonneg _) (hF e he) 2
  rw [sq_abs] at h
  have hh := mul_le_mul_of_nonneg_right h (mul_nonneg (U.edgeWeight_pos e.1 e.2).le (sq_nonneg (G e.1 e.2)))
  simp only [Pi.mul_apply]
  nlinarith only [hh]

theorem norm_weightedEdge_constField_le (hsize : ∀ j,0<U.size j) (p : Fin d→ℝ) :
    ‖U.weightedEdgeRestrict (constField p)‖ ≤ ∑ j, |p j| := by
  apply (sq_le_sq₀ (norm_nonneg _) (Finset.sum_nonneg fun _ _=>abs_nonneg _)).mp
  rw [U.norm_sq_weightedEdgeRestrict,U.edgeInner_constField_self hsize]
  calc _ ≤ ∑ j, (∑ k, |p k|)*|p j| := by
        refine Finset.sum_le_sum fun j _=>?_
        have h := Finset.single_le_sum (s:=Finset.univ) (f:=fun j=>|p j|)
          (fun _ _=>abs_nonneg _) (Finset.mem_univ j)
        have hh := mul_le_mul_of_nonneg_right h (abs_nonneg (p j))
        rwa [← pow_two,sq_abs] at hh
      _ = _ := by rw [← Finset.mul_sum,pow_two]

theorem norm_weightedEdge_streamOp_le (hU : 0<U.volume) (κ : Site d→Fin d→Fin d→ℝ)
    (F : Site d→Fin d→ℝ) {K : ℝ} (hK : 0≤K)
    (hκ : ∀ p : ↥U.plaquettes, |κ p.val.1 p.val.2.1 p.val.2.2|≤K) :
    ‖U.weightedEdgeRestrict (U.streamOp κ F)‖≤4*(d:ℝ)*K*‖U.weightedEdgeRestrict F‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,U.norm_sq_weightedEdgeRestrict,U.norm_sq_weightedEdgeRestrict]
  exact (U.edgeInner_streamOp_self_le hU κ F hκ).trans_eq (by ring)

/-- The rate-one energy expressed using the second potential. -/
theorem minimiser_energy_eq_potentials (hsize : ∀ j,0<U.size j) (hU : 0<U.volume)
    (κ : Site d→Fin d→Fin d→ℝ) (p q : Fin d→ℝ) :
    let Z := U.minimiser hU (fun _ _=>zero_lt_one) κ (p,q)
    let ψ := U.secondMinimisingPotential hU zero_lt_one κ (p,q)
    ‖U.weightedEdgeRestrict Z.1‖^2 + ‖U.weightedEdgeRestrict (grad ψ)‖^2 =
      U.coarseForm (fun _ _=>1) κ p q := by
  dsimp only
  let Z := U.minimiser hU (fun _ _=>zero_lt_one) κ (p,q)
  let ψ := U.secondMinimisingPotential hU zero_lt_one κ (p,q)
  have hψ := (U.secondMinimisingPotential_spec hsize hU zero_lt_one κ (p,q)).1
  have hres : U.residual (fun _ _=>1) κ Z = Z.2-U.streamOp κ Z.1 := by
    funext x i; simp [residual,mulHom_apply]
  change ∀ e ∈ U.edges, grad ψ e.1 e.2 = U.residual (fun _ _=>1) κ Z e.1 e.2 at hψ
  rw [hres] at hψ
  have hE := U.coarseForm_eq_of_isMin (fun _ _=>zero_le_one)
    (U.isAdmissible_minimiser hU (fun _ _=>zero_lt_one) κ (p,q))
    (fun z' hz'=>U.energy_minimiser_le hU (fun _ _=>zero_lt_one) κ (p,q) hz')
  change U.coarseForm (fun _ _=>1) κ p q = U.energy (fun _ _=>1) κ Z at hE
  have hmul (F : Site d → Fin d → ℝ) : mulHom (fun _ _=>1) F = F := by
    funext x j; simp [mulHom_apply]
  rw [energy_eq,hmul,show (fun (_ : Site d) (_ : Fin d) => (1:ℝ)⁻¹) = fun _ _=>1 by simp,hmul,
    ← U.edgeInner_congr_left hψ,← U.edgeInner_congr_right hψ] at hE
  rw [U.norm_sq_weightedEdgeRestrict,U.norm_sq_weightedEdgeRestrict]
  exact hE.symm

theorem minimiser_flux_norm_le (hsize : ∀ j,0<U.size j) (hU : 0<U.volume)
    (κ : Site d→Fin d→Fin d→ℝ) (p q : Fin d→ℝ) :
    let Z := U.minimiser hU (fun _ _=>zero_lt_one) κ (p,q)
    let E := U.coarseForm (fun _ _=>1) κ p q
    ‖U.weightedEdgeRestrict Z.2‖ ≤ (1+4*(d:ℝ)*U.maxPlaquetteAbs κ)*Real.sqrt E := by
  dsimp only
  let Z := U.minimiser hU (fun _ _=>zero_lt_one) κ (p,q)
  let ψ := U.secondMinimisingPotential hU zero_lt_one κ (p,q)
  let E := U.coarseForm (fun _ _=>1) κ p q
  let K := U.maxPlaquetteAbs κ
  have hK : 0≤K := U.maxPlaquetteAbs_nonneg κ
  have hE := U.minimiser_energy_eq_potentials hsize hU κ p q
  change ‖U.weightedEdgeRestrict Z.1‖^2+‖U.weightedEdgeRestrict (grad ψ)‖^2=E at hE
  have hE0 : 0≤E := U.coarseForm_nonneg (fun _ _=>zero_le_one) κ p q
  have hb1 : ‖U.weightedEdgeRestrict Z.1‖≤Real.sqrt E := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hE0]; linarith only [hE,sq_nonneg ‖U.weightedEdgeRestrict (grad ψ)‖]
  have hb2 : ‖U.weightedEdgeRestrict (grad ψ)‖≤Real.sqrt E := by
    apply (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hE0]; linarith only [hE,sq_nonneg ‖U.weightedEdgeRestrict Z.1‖]
  have hψ := (U.secondMinimisingPotential_spec hsize hU zero_lt_one κ (p,q)).1
  have hr : U.residual (fun _ _=>1) κ Z = Z.2-U.streamOp κ Z.1 := by
    funext x i; simp [residual,mulHom_apply]
  rw [hr] at hψ
  have hflux : U.weightedEdgeRestrict Z.2 =
      U.weightedEdgeRestrict (grad ψ+U.streamOp κ Z.1) := by
    ext e
    simp only [U.weightedEdgeRestrict_apply,Pi.add_apply]
    have hh := hψ e.val e.property
    change grad ψ e.val.1 e.val.2 = _ at hh
    simp only [Pi.sub_apply] at hh
    rw [hh,sub_add_cancel]
  have hs := U.norm_weightedEdge_streamOp_le hU κ Z.1 hK (U.abs_plaquette_le_maxPlaquetteAbs κ)
  change ‖U.weightedEdgeRestrict Z.2‖≤_
  rw [hflux,map_add]
  exact (norm_add_le _ _).trans (by
    have h := mul_le_mul_of_nonneg_left hb1 (show 0≤4*(d:ℝ)*K by positivity)
    linarith only [hb2,hs,h])

/-- The pointwise bounds for the two potentials and the first field on a cell. -/
theorem minimiser_edge_bounds (i : Fin d) (hU : 0<U.volume)
    (κ : Site d→Fin d→Fin d→ℝ) (p q : Fin d→ℝ) :
    let Z := U.minimiser hU (fun _ _=>zero_lt_one) κ (p,q)
    let u : Site d→ℝ := U.minimisingPotential hU (fun _ _=>zero_lt_one) κ (p,q)
    let ψ := U.secondMinimisingPotential hU zero_lt_one κ (p,q)
    let M := U.correctorMaximum hU κ (p,q)
    ∀ e∈U.edges, |edgeAvg u e.1 e.2|≤M ∧ |edgeAvg ψ e.1 e.2|≤M ∧
      |Z.1 e.1 e.2|≤(∑ j,|p j|)+2*M := by
  dsimp only
  let Z := U.minimiser hU (fun _ _=>zero_lt_one) κ (p,q)
  let u : Site d→ℝ := U.minimisingPotential hU (fun _ _=>zero_lt_one) κ (p,q)
  let ψ := U.secondMinimisingPotential hU zero_lt_one κ (p,q)
  let M := U.correctorMaximum hU κ (p,q)
  intro e he
  obtain ⟨hx,hy⟩ := U.mem_edges.mp he
  have hP (x : Site d) (h : x∈U.vertices) : |u x|≤M ∧ |ψ x|≤M := by
    have hh := U.abs_potentials_le_correctorMaximum hU κ (p,q) h
    change |u x|+|ψ x|≤M at hh
    exact ⟨by linarith only [hh,abs_nonneg (ψ x)],by linarith only [hh,abs_nonneg (u x)]⟩
  have hAvg (f : Site d→ℝ) (h1 : |f e.1|≤M) (h2 : |f (e.1+unit e.2)|≤M) :
      |edgeAvg f e.1 e.2|≤M := by
    rw [edgeAvg,abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤2),div_le_iff₀ (by norm_num : (0:ℝ)<2)]
    have h := abs_add_le (f e.1) (f (e.1+unit e.2))
    linarith only [h,h1,h2]
  refine ⟨hAvg u (hP _ hx).1 (hP _ hy).1,hAvg ψ (hP _ hx).2 (hP _ hy).2,?_⟩
  have hF : Z.1=constField p+grad u := U.minimiser_fst_eq_potential i hU _ κ (p,q)
  change |Z.1 e.1 e.2|≤_
  rw [hF]
  change |p e.2+(u (e.1+unit e.2)-u e.1)|≤_
  have hh := abs_add_le (p e.2) (u (e.1+unit e.2)-u e.1)
  have hgrad : |u (e.1+unit e.2)-u e.1|≤|u (e.1+unit e.2)|+|u e.1| := by
    simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (u (e.1+unit e.2)) (-u e.1)
  have hp := Finset.single_le_sum (s:=Finset.univ) (f:=fun j=>|p j|) (fun _ _=>abs_nonneg _) (Finset.mem_univ e.2)
  linarith only [hh,hgrad,hp,(hP _ hx).1,(hP _ hy).1]

/-- Spatial moment bounds for the local bulk and energy current in dimension three. -/
theorem minimiser_local_norm_bounds (U : Box 3) (hsize : ∀ i,0<U.size i) (hU : 0<U.volume)
    (κ : Site 3→Fin 3→Fin 3→ℝ) (p q : Fin 3→ℝ) {S : ℝ} (hS : 1≤S)
    (hp : (∑ j,|p j|)≤6) (hq : (∑ j,|q j|)≤6*S) :
    let Z := U.minimiser hU (fun _ _=>zero_lt_one) κ (p,q)
    let u : Site 3→ℝ := U.minimisingPotential hU (fun _ _=>zero_lt_one) κ (p,q)
    let ψ := U.secondMinimisingPotential hU zero_lt_one κ (p,q)
    let M := U.correctorMaximum hU κ (p,q)
    let E := Real.sqrt (U.coarseForm (fun _ _=>1) κ p q)
    let K := U.maxPlaquetteAbs κ
    ‖U.weightedEdgeRestrict (U.localBulk κ p q Z.1 ψ)‖ ≤ 100*(1+K+S)*E ∧
    ‖U.weightedEdgeRestrict (U.localEnergyCurrent κ Z.1 (Z.2-constField q) u ψ)‖ ≤
      200*(M+1)*(1+K+S)*(E+1) := by
  dsimp only
  let Z := U.minimiser hU (fun _ _=>zero_lt_one) κ (p,q)
  let u : Site 3→ℝ := U.minimisingPotential hU (fun _ _=>zero_lt_one) κ (p,q)
  let ψ := U.secondMinimisingPotential hU zero_lt_one κ (p,q)
  let M := U.correctorMaximum hU κ (p,q)
  let E := Real.sqrt (U.coarseForm (fun _ _=>1) κ p q)
  let K := U.maxPlaquetteAbs κ
  let A := Z.1+U.streamOp κ (grad ψ)
  let j := Z.2-constField q
  have hM : 0≤M := U.correctorMaximum_nonneg hU κ (p,q)
  have hK : 0≤K := U.maxPlaquetteAbs_nonneg κ
  have hE : 0≤E := Real.sqrt_nonneg _
  have hS0 : 0≤S := by linarith
  have hener := U.minimiser_energy_eq_potentials hsize hU κ p q
  change ‖U.weightedEdgeRestrict Z.1‖^2+‖U.weightedEdgeRestrict (grad ψ)‖^2=_ at hener
  have hE2 : E^2=U.coarseForm (fun _ _=>1) κ p q :=
    Real.sq_sqrt (U.coarseForm_nonneg (fun _ _=>zero_le_one) κ p q)
  have hF : ‖U.weightedEdgeRestrict Z.1‖≤E := by
    apply (sq_le_sq₀ (norm_nonneg _) hE).mp
    linarith only [hE2,hener,sq_nonneg ‖U.weightedEdgeRestrict (grad ψ)‖]
  have hψ : ‖U.weightedEdgeRestrict (grad ψ)‖≤E := by
    apply (sq_le_sq₀ (norm_nonneg _) hE).mp
    linarith only [hE2,hener,sq_nonneg ‖U.weightedEdgeRestrict Z.1‖]
  have hA : ‖U.weightedEdgeRestrict A‖≤(1+12*K)*E := by
    have hh := U.norm_weightedEdge_streamOp_le hU κ (grad ψ) hK (U.abs_plaquette_le_maxPlaquetteAbs κ)
    unfold A
    rw [map_add]
    refine (norm_add_le _ _).trans ?_
    have h := mul_le_mul_of_nonneg_left hψ (show 0≤12*K by positivity)
    norm_num at hh
    linarith only [hh,h,hF]
  have hj : ‖U.weightedEdgeRestrict j‖≤(1+12*K)*E+6*S := by
    have hh := U.minimiser_flux_norm_le hsize hU κ p q
    have hh' := U.norm_weightedEdge_constField_le hsize q
    change ‖U.weightedEdgeRestrict Z.2‖≤(1+4*(3:ℝ)*K)*E at hh
    unfold j
    rw [map_sub]
    exact (norm_sub_le _ _).trans (by norm_num at hh; linarith only [hh,hh',hq])
  have hp' (e) (_ : e∈U.edges) : |constField p e.1 e.2|≤6 :=
    (Finset.single_le_sum (s:=Finset.univ) (f:=fun j=>|p j|) (fun _ _=>abs_nonneg _) (Finset.mem_univ e.2)).trans hp
  have hq' (e) (_ : e∈U.edges) : |constField q e.1 e.2|≤6*S :=
    (Finset.single_le_sum (s:=Finset.univ) (f:=fun j=>|q j|) (fun _ _=>abs_nonneg _) (Finset.mem_univ e.2)).trans hq
  refine ⟨?_,?_⟩
  · have h1 := U.norm_weightedEdge_mul_le (constField p) A (by norm_num) hp'
    have h2 := U.norm_weightedEdge_mul_le (constField q) (grad ψ) (show 0≤6*S by positivity) hq'
    change ‖U.weightedEdgeRestrict (constField p*A+constField q*grad ψ)‖≤_
    rw [map_add]
    refine (norm_add_le _ _).trans ?_
    have hh1 := mul_le_mul_of_nonneg_left hA (show 0≤(6:ℝ) by norm_num)
    have hh2 := mul_le_mul_of_nonneg_left hψ (show 0≤6*S by positivity)
    nlinarith only [h1,h2,hh1,hh2,hE,mul_nonneg hK hE,mul_nonneg hS0 hE]
  · have hm := U.minimiser_edge_bounds (0:Fin 3) hU κ p q
    have h1 := U.norm_weightedEdge_mul_le (edgeAvg u) A hM (fun e he=>(hm e he).1)
    have h2 := U.norm_weightedEdge_mul_le (edgeAvg ψ) j hM (fun e he=>(hm e he).2.1)
    have h3 := U.localStreamCurrent_norm_le hU κ Z.1 (grad ψ) hK (show 0≤6+2*M by positivity)
      (fun a ha=>U.abs_plaquette_le_maxPlaquetteAbs κ ⟨a,ha⟩) (fun e he=>(hm e he).2.2.trans (by linarith only [hp]))
    rw [U.sqrt_edgeInner_eq_norm,U.sqrt_edgeInner_eq_norm] at h3
    change ‖U.weightedEdgeRestrict (-(edgeAvg u*A)-edgeAvg ψ*j-U.localStreamCurrent κ Z.1 (grad ψ))‖≤_
    rw [map_sub,map_sub,map_neg]
    refine (norm_sub_le _ _).trans ?_
    have ht := norm_sub_le (-(U.weightedEdgeRestrict (edgeAvg u*A))) (U.weightedEdgeRestrict (edgeAvg ψ*j))
    rw [norm_neg] at ht
    have hh1 := mul_le_mul_of_nonneg_left hA hM
    have hh2 := mul_le_mul_of_nonneg_left hj hM
    have hh3 := mul_le_mul_of_nonneg_left hψ (show 0≤12*K*(6+2*M) by positivity)
    norm_num at h3
    have hMS := mul_nonneg hM hS0
    have hME := mul_nonneg hM hE
    have hMK := mul_nonneg hM hK
    have hKE := mul_nonneg hK hE
    have hSE := mul_nonneg hS0 hE
    have hMKE := mul_nonneg hMK hE
    have hMSE := mul_nonneg hMS hE
    nlinarith only [ht,h1,h2,h3,hh1,hh2,hh3,hM,hS0,hK,hE,hMS,hME,hMK,hKE,hSE,hMKE,hMSE]

private theorem cross_bound_arithmetic (M M' E E' K : ℝ)
    (hM : 0≤M) (hM' : 0≤M') (hE : 0≤E) (hE' : 0≤E') (hK : 0≤K) :
    M'*((1+12*K)*E)+M*((1+12*K)*E')+12*K*(6+2*M)*E' ≤
      100*(M+M'+1)*(1+K)*(E+E'+1) := by
  have hME := mul_nonneg hM hE
  have hME' := mul_nonneg hM hE'
  have hM'E := mul_nonneg hM' hE
  have hM'E' := mul_nonneg hM' hE'
  have hMK := mul_nonneg hM hK
  have hM'K := mul_nonneg hM' hK
  have hKE := mul_nonneg hK hE
  have hKE' := mul_nonneg hK hE'
  have hMKE := mul_nonneg hMK hE
  have hMKE' := mul_nonneg hMK hE'
  have hM'KE := mul_nonneg hM'K hE
  have hM'KE' := mul_nonneg hM'K hE'
  nlinarith only [hM,hM',hE,hE',hK,hME,hME',hM'E,hM'E',hMK,hM'K,hKE,hKE',
    hMKE,hMKE',hM'KE,hM'KE']

/-- The spatial bound for the local cross current. -/
theorem minimiser_local_cross_norm_bound (U : Box 3) (hsize : ∀ i,0<U.size i) (hU : 0<U.volume)
    (κ : Site 3→Fin 3→Fin 3→ℝ) (p q p' q' : Fin 3→ℝ)
    (hp : (∑ j,|p j|)≤6) :
    let Z := U.minimiser hU (fun _ _=>zero_lt_one) κ (p,q)
    let W := U.minimiser hU (fun _ _=>zero_lt_one) κ (p',q')
    let u : Site 3→ℝ := U.minimisingPotential hU (fun _ _=>zero_lt_one) κ (p,q)
    let u' : Site 3→ℝ := U.minimisingPotential hU (fun _ _=>zero_lt_one) κ (p',q')
    let M := U.correctorMaximum hU κ (p,q)
    let M' := U.correctorMaximum hU κ (p',q')
    let E := Real.sqrt (U.coarseForm (fun _ _=>1) κ p q)
    let E' := Real.sqrt (U.coarseForm (fun _ _=>1) κ p' q')
    let K := U.maxPlaquetteAbs κ
    ‖U.weightedEdgeRestrict (U.localCrossCurrent κ Z.1 Z.2 W.1 W.2 u u')‖ ≤
      100*(M+M'+1)*(1+K)*(E+E'+1) := by
  dsimp only
  let Z := U.minimiser hU (fun _ _=>zero_lt_one) κ (p,q)
  let W := U.minimiser hU (fun _ _=>zero_lt_one) κ (p',q')
  let u : Site 3→ℝ := U.minimisingPotential hU (fun _ _=>zero_lt_one) κ (p,q)
  let u' : Site 3→ℝ := U.minimisingPotential hU (fun _ _=>zero_lt_one) κ (p',q')
  let M := U.correctorMaximum hU κ (p,q)
  let M' := U.correctorMaximum hU κ (p',q')
  let E := Real.sqrt (U.coarseForm (fun _ _=>1) κ p q)
  let E' := Real.sqrt (U.coarseForm (fun _ _=>1) κ p' q')
  let K := U.maxPlaquetteAbs κ
  have hM : 0≤M := U.correctorMaximum_nonneg hU κ (p,q)
  have hM' : 0≤M' := U.correctorMaximum_nonneg hU κ (p',q')
  have hK : 0≤K := U.maxPlaquetteAbs_nonneg κ
  have hE : 0≤E := Real.sqrt_nonneg _
  have hE' : 0≤E' := Real.sqrt_nonneg _
  have hZ := U.minimiser_flux_norm_le hsize hU κ p q
  have hW := U.minimiser_flux_norm_le hsize hU κ p' q'
  change ‖U.weightedEdgeRestrict Z.2‖≤(1+4*(3:ℝ)*K)*E at hZ
  change ‖U.weightedEdgeRestrict W.2‖≤(1+4*(3:ℝ)*K)*E' at hW
  norm_num at hZ hW
  have hm := U.minimiser_edge_bounds (0:Fin 3) hU κ p q
  have hm' := U.minimiser_edge_bounds (0:Fin 3) hU κ p' q'
  have h1 := U.norm_weightedEdge_mul_le (edgeAvg u') Z.2 hM' (fun e he=>(hm' e he).1)
  have h2 := U.norm_weightedEdge_mul_le (edgeAvg u) W.2 hM (fun e he=>(hm e he).1)
  have h3 := U.localStreamCurrent_norm_le hU κ Z.1 W.1 hK (show 0≤6+2*M by positivity)
    (fun a ha=>U.abs_plaquette_le_maxPlaquetteAbs κ ⟨a,ha⟩) (fun e he=>(hm e he).2.2.trans (by linarith only [hp]))
  rw [U.sqrt_edgeInner_eq_norm,U.sqrt_edgeInner_eq_norm] at h3
  norm_num at h3
  have hh := U.minimiser_energy_eq_potentials hsize hU κ p' q'
  have hF : ‖U.weightedEdgeRestrict W.1‖≤E' := by
    apply (sq_le_sq₀ (norm_nonneg _) hE').mp
    dsimp [E']
    rw [Real.sq_sqrt (U.coarseForm_nonneg (fun _ _=>zero_le_one) κ p' q')]
    change ‖U.weightedEdgeRestrict W.1‖^2+‖U.weightedEdgeRestrict
      (grad (U.secondMinimisingPotential hU zero_lt_one κ (p',q')))‖^2=_ at hh
    linarith only [hh,sq_nonneg ‖U.weightedEdgeRestrict (grad (U.secondMinimisingPotential hU zero_lt_one κ (p',q')))‖]
  change ‖U.weightedEdgeRestrict (-(edgeAvg u'*Z.2)-edgeAvg u*W.2-U.localStreamCurrent κ Z.1 W.1)‖≤_
  rw [map_sub,map_sub,map_neg]
  refine (norm_sub_le _ _).trans ?_
  have ht := norm_sub_le (-(U.weightedEdgeRestrict (edgeAvg u'*Z.2))) (U.weightedEdgeRestrict (edgeAvg u*W.2))
  rw [norm_neg] at ht
  have h4 := mul_le_mul_of_nonneg_left hZ hM'
  have h5 := mul_le_mul_of_nonneg_left hW hM
  have h6 := mul_le_mul_of_nonneg_left hF (show 0≤12*K*(6+2*M) by positivity)
  calc _ ≤ M'*((1+12*K)*E)+M*((1+12*K)*E')+12*K*(6+2*M)*E' := by
        linarith only [ht,h1,h2,h3,h4,h5,h6]
    _ ≤ _ := cross_bound_arithmetic M M' E E' K hM hM' hE hE' hK

end OrientedLines.Discrete.Box
