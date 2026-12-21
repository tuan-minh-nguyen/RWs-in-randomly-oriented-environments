module

public import OrientedLines.Model.DyadicLowDrift

/-! # Weighted second moment of the original-generator corrector -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}


open scoped Topology

/-- The deterministic comparison applied to the actual cutoff, with its
low-frequency drift bounded throughout the cell. -/
theorem ae_cutoff_cell_potential_bound (R : ℕ) (hR : 0<R) {S : ℝ} (hS : 0<S)
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    (K : ∀ i,Cutoff (σ i) (2*Real.pi)) :
    ∀ᵐ ω ∂environmentLaw dfix, ∀ i : Axis, i.val<dfix →
      let U := Box.originCube R
      let hU := U.volume_pos_iff.mpr fun _=>hR
      let κ := multiplierPlaquette (fun j k=>cutLp (K j) k) ω
      let P : Datum 3 := (Pi.single i 1,S • Pi.single i 1)
      let u := (U.minimisingPotential hU (fun _ _=>zero_lt_one) κ P : Site 3→ℝ)
      let Δ := U.edgeInner (fun _ _=>1) (U.localDefectDensity hU κ (lineWeights dfix S 1))
      let M := cellScaledLowDriftMax U R σ K ω
      U.inner u u≤(R:ℝ)^2*(2+16*S*Δ+96*M^2) := by
  filter_upwards [ae_cutoff_stream_curl σ K,ae_cutoffFineDrift_eq σ K] with ω hcurl hfine
  dsimp only at hcurl
  intro i hi
  dsimp only
  let U := Box.originCube R
  let κ := multiplierPlaquette (fun j k=>cutLp (K j) k) ω
  let v := fun x j=>cutoffLowDrift σ K (translate x ω) j
  let vFine := fun x j=>cutoffFineDrift σ K j (translate x ω)
  let M := cellScaledLowDriftMax U R σ K ω
  have hM : 0≤M := cellScaledLowDriftMax_nonneg U R σ K ω
  have hR' : 0<(R:ℝ) := by exact_mod_cast hR
  have hv (x j) : v x j=(drift ω x j:ℝ)-2*vFine x j := by
    by_cases hj : j.val<dfix
    · have h := hfine x ⟨j,hj⟩
      change vFine x j=_ at h
      dsimp only [v,cutoffLowDrift]
      rw [dif_pos hj]
      linarith only [h]
    · simp [v,vFine,cutoffLowDrift,cutoffFineDrift,drift,hj]
  have hline (x j) : v (x+unit j) j=v x j := by
    rw [hv,hv]
    dsimp only [vFine]
    rw [hcurl.2.1 x j]
    have h := drift_add_zsmul_unitVec ω x j 1
    simpa [one_zsmul,unitVec,unit] using h
  have hbound (x) (hx : x∈U.vertices) (j) : |v x j|≤M/R := by
    have h := abs_scaled_low_drift_le_max U R σ K ω x hx j
    change |(R:ℝ)*v x j|≤M at h
    rw [abs_mul,abs_of_pos hR'] at h
    exact (le_div_iff₀ hR').mpr (by simpa only [mul_comm] using h)
  have hgen (h : Site 3→ℝ) (x) (hx : x∈U.interior) :=
    U.cutoff_generator_cell κ ω v vFine hcurl.1 hcurl.2.1 hcurl.2.2 hv h x hx
  have hh := Box.corrector_potential_dirichlet_bound hR ω κ hS i hi v (M/R)
    (div_nonneg hM hR'.le) hline hbound hgen
  dsimp only at hh
  rwa [show (R:ℝ)*(M/R)=M by field_simp] at hh

/-- The weighted estimate following (cellpot) for the dyadic minimizer. -/
theorem eventually_dyadic_weighted_potential (hd : dfix=2∨dfix=3) :
    ∃ C>0, ∀ᶠ l : ℕ in atTop,
      let U := dyadicBox l
      let R := (2:ℝ)^l
      let S := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let σ := lineStreamDiagonal dfix S 1
      let K := fun i=>ballComplCutoff (T:=2*Real.pi)
        (lineStreamDiagonal_pos (dyadicDiffusivity_pos (show 0<dfix by omega) zero_lt_one l) zero_lt_one i)
        (inv_pos.mpr (show 0<R by positivity))
      let m := dyadicMultipliers dfix (dyadicDiffusivity_pos (show 0<dfix by omega) zero_lt_one l) zero_lt_one l
      let M := cellScaledLowDriftMax U R σ K
      let δ := dyadicDefect (show 0<dfix by omega) zero_lt_one l
      ∀ i : Axis, i.val<dfix →
        let P : Datum 3 := (Pi.single i 1,S • Pi.single i 1)
        let u := fun ω=>(U.minimisingPotential (dyadicBox_pos l) (fun _ _=>zero_lt_one)
          (multiplierPlaquette m ω) P : Site 3→ℝ)
        Integrable (fun ω=>(1+M ω^2)*U.inner (u ω) (u ω)) (environmentLaw dfix) ∧
        (∫ ω,(1+M ω^2)*U.inner (u ω) (u ω) ∂environmentLaw dfix)≤C*R^2*(1+S*δ) := by
  let B := 3*Real.exp 2*Real.sqrt 8*Real.exp 3
  let H := 9*(Real.exp 3)^2
  let C := 2+98*B^2+96*B^4+16*H+16*(1+H)
  have hC : 0<C := by dsimp [C,H,B]; positivity
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_dyadic_low_drift_max hd] with l hl
  dsimp only at hl ⊢
  let U := dyadicBox l
  let R := (2:ℝ)^l
  let S := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  have hS : 1≤S := dyadicDiffusivity_ge _ _ _
  have hS0 : 0<S := zero_lt_one.trans_le hS
  have hR : 0<R := by dsimp [R]; positivity
  let σ := lineStreamDiagonal dfix S 1
  let K := fun i=>ballComplCutoff (T:=2*Real.pi) (lineStreamDiagonal_pos (dfix:=dfix) hS0 zero_lt_one i) (inv_pos.mpr hR)
  let m := dyadicMultipliers dfix hS0 zero_lt_one l
  let Δ := fun ω=>U.edgeInner (fun _ _=>1) (U.localDefectDensity (dyadicBox_pos l)
    (multiplierPlaquette m ω) (lineWeights dfix S 1))
  let M := cellScaledLowDriftMax U R σ K
  let δ := dyadicDefect (show 0<dfix by omega) zero_lt_one l
  let μ := environmentLaw dfix
  have hm : m=fun j k=>cutLp (K j) k := dyadicMultipliers_eq_cutoff dfix hS0 zero_lt_one l
  have hδ : 0≤δ := dyadicDefect_nonneg _ _ _
  have hδmean : (∫ ω,Δ ω ∂μ)=δ := integral_localDefectDensity U
    (fun _=>by dsimp [U,dyadicBox,Box.originCube]; positivity) (dyadicBox_pos l)
    m _ (lineWeights_pos _ hS0 zero_lt_one) (dyadic_canonical _ _ _ _)
  have h4 : MemLp M 4 μ ∧ lpNorm M 4 μ≤B := by
    simpa only [ENNReal.ofReal_ofNat,show (2:ℝ)*4=8 by norm_num] using hl.2.1 4 (by norm_num)
  have hM2' : MemLp M 2 μ := h4.1.mono_exponent (by norm_num)
  have hnorm2 : lpNorm M 2 μ≤B := by
    rw [← toReal_eLpNorm hM2'.aestronglyMeasurable]
    exact (ENNReal.toReal_mono h4.1.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le (by norm_num) h4.1.aestronglyMeasurable)).trans
      ((toReal_eLpNorm h4.1.aestronglyMeasurable).trans_le h4.2)
  have hM2 : MemLp (fun ω=>M ω^2) 2 μ := by
    let : ENNReal.HolderTriple 4 4 2 := ⟨by
      rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<4), ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num⟩
    simpa only [pow_two] using h4.1.mul' h4.1
  have hM4I : Integrable (fun ω=>M ω^4) μ := by
    simpa only [←pow_mul,show (2*2:ℕ)=4 by decide] using hM2.integrable_sq
  have h2mean : (∫ ω,M ω^2 ∂μ)≤B^2 := by
    rw [← lpNorm_pow_eq_integral_even (n:=2) (by decide) (by decide) hM2'.aestronglyMeasurable]
    exact pow_le_pow_left₀ lpNorm_nonneg hnorm2 2
  have h4mean : (∫ ω,M ω^4 ∂μ)≤B^4 := by
    rw [← lpNorm_pow_eq_integral_even (n:=4) (by decide) (by decide) h4.1.aestronglyMeasurable]
    exact pow_le_pow_left₀ lpNorm_nonneg h4.2 4
  intro i hi
  let P : Datum 3 := (Pi.single i 1,S • Pi.single i 1)
  let u := fun ω=>(U.minimisingPotential (dyadicBox_pos l) (fun _ _=>zero_lt_one) (multiplierPlaquette m ω) P : Site 3→ℝ)
  let Q := fun ω=>U.inner (u ω) (u ω)
  have hQ0 (ω) : 0≤Q ω := by
    dsimp [Q,Box.inner]
    exact div_nonneg (sum_nonneg fun x _=>by rw [mul_assoc,←pow_two]; exact mul_nonneg (U.vertexWeight_pos x).le (sq_nonneg _)) (Nat.cast_nonneg _)
  have hQm : Measurable Q := U.measurable_minimisingPotential_inner (dyadicBox_pos l)
    (fun _ _=>zero_lt_one) (measurable_multiplierPlaquette m) P
  have hpt : ∀ᵐ ω ∂μ,Q ω≤R^2*(2+16*S*Δ ω+96*M ω^2) := by
    filter_upwards [ae_cutoff_cell_potential_bound (2^l) (by positivity) hS0 σ K] with ω hω
    have h := hω i hi
    dsimp only at h
    rw [←hm] at h
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using h
  let W := fun ω=>(1+M ω^2)*Q ω
  let G := fun ω=>R^2*(2+98*M ω^2+96*M ω^4+16*S*Δ ω+16*S*(Δ ω*M ω^2))
  have hG : Integrable G μ := (((((integrable_const (2:ℝ)).add
    ((hM2.integrable (by norm_num)).const_mul 98)).add (hM4I.const_mul 96)).add
      ((hl.1.integrable (by norm_num)).const_mul (16*S))).add
      ((hl.1.integrable_mul hM2).const_mul (16*S))).const_mul _
  have hWG : ∀ᵐ ω ∂μ, W ω≤G ω := by
    filter_upwards [hpt] with ω hω
    refine (mul_le_mul_of_nonneg_left hω (by positivity : 0≤1+M ω^2)).trans_eq ?_
    dsimp [G]; ring
  have hW : Integrable W μ := hG.mono'
    ((aestronglyMeasurable_const.add hM2.aestronglyMeasurable).mul hQm.aestronglyMeasurable)
    (hWG.mono fun ω hh=>by rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) (hQ0 ω))]; exact hh)
  refine ⟨hW,(integral_mono_ae hW hG hWG).trans ?_⟩
  dsimp only [G]
  have hI1 : Integrable (fun ω=>2+98*M ω^2) μ := (integrable_const _).add ((hM2.integrable (by norm_num)).const_mul 98)
  have hI2 : Integrable (fun ω=>2+98*M ω^2+96*M ω^4) μ := hI1.add (hM4I.const_mul 96)
  have hI3 : Integrable (fun ω=>2+98*M ω^2+96*M ω^4+16*S*Δ ω) μ :=
    hI2.add ((hl.1.integrable (by norm_num)).const_mul (16*S))
  have hI4 : Integrable (fun ω=>16*S*(Δ ω*M ω^2)) μ := (hl.1.integrable_mul hM2).const_mul (16*S)
  rw [integral_const_mul,integral_add hI3 hI4,
    integral_add hI2 (show Integrable (fun ω=>16*S*Δ ω) μ from (hl.1.integrable (by norm_num)).const_mul _),
    integral_add hI1 (show Integrable (fun ω=>96*M ω^4) μ from hM4I.const_mul _),
    integral_add (integrable_const (2:ℝ)) (show Integrable (fun ω=>98*M ω^2) μ from (hM2.integrable (by norm_num)).const_mul _)]
  simp only [integral_const,probReal_univ,one_smul,integral_const_mul,hδmean]
  refine (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add (add_le_add (add_le_add (le_refl (2:ℝ)) (mul_le_mul_of_nonneg_left h2mean (by norm_num : 0≤(98:ℝ))))
      (mul_le_mul_of_nonneg_left h4mean (by norm_num : 0≤(96:ℝ)))) (le_refl (16*S*δ)))
    (mul_le_mul_of_nonneg_left hl.2.2 (by positivity : 0≤16*S))) (sq_nonneg R)).trans ?_
  have hH : 0≤H := by dsimp [H]; positivity
  have hB : 0≤B := by dsimp [B]; positivity
  have he : 16*S*(H*(δ+S⁻¹))=16*H*(S*δ)+16*H := by
    field_simp <;> ring
  change R^2*(2+98*B^2+96*B^4+16*S*δ+16*S*(H*(δ+S⁻¹)))≤_
  rw [he]
  calc
    _ ≤ R^2*(C*(1+S*δ)) := by
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg R)
      dsimp [C]
      nlinarith only [hH,hB,sq_nonneg B,pow_nonneg hB 4,mul_nonneg hS0.le hδ,
        mul_nonneg (show 0≤2+98*B^2+96*B^4+16*H by positivity) (mul_nonneg hS0.le hδ)]
    _ = _ := by ring

end OrientedLines

