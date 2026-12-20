module

public import OrientedLines.Model.StreamCoefficients
public import OrientedLines.Model.LineSymmetry
public import OrientedLines.Discrete.CellSymmetry
public import OrientedLines.Discrete.Symmetry
public import OrientedLines.Analysis.CanonicalForm

/-!
# Symmetries of the Fourier stream

The pure-flux form is independent of the positive Fourier weights for a
fixed cutoff set. The line-field expansion transforms in L² under
reversal, reflection and under permutations preserving the oriented axes.
-/

@[expose] public section

open MeasureTheory OrientedLines.Analysis OrientedLines.Discrete

namespace OrientedLines
variable {dfix : ℕ} {T : ℝ} [Fact (0 < T)]
theorem indicatorLp_eq_of_set_eq {ι : Type*} [Fintype ι]
    {σ σ' : ι → ℝ} (K : Cutoff σ T) (K' : Cutoff σ' T)
    (h : K.set = K'.set) : indicatorLp K = indicatorLp K' := by
  apply Lp.ext
  filter_upwards [(memLp_indicator_cutoff K).coeFn_toLp,(memLp_indicator_cutoff K').coeFn_toLp] with θ h1 h2
  unfold indicatorLp
  rw [h1,h2,h]

/-- The finite-cell pure-flux form is independent of the positive weights
in the multiplier whenever the cutoff set is unchanged. -/
theorem ae_coarseForm_pure_flux_eq_cutoff_set (U : Box 3) (ν : ℝ)
    (σ σ' : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → ℝ)
    (K : ∀ i, Cutoff (σ i) T) (K' : ∀ i, Cutoff (σ' i) T)
    (h : ∀ i, (K i).set = (K' i).set) :
    ∀ᵐ ω ∂environmentLaw dfix, ∀ q,
      U.coarseForm (fun _ _ => ν)
        (stationaryPlaquette (streamCoeff (fun i j => multiplierField i (cutLp (K i) j))) ω) 0 q =
      U.coarseForm (fun _ _ => ν)
        (stationaryPlaquette (streamCoeff (fun i j => multiplierField i (cutLp (K' i) j))) ω) 0 q := by
  have he (a : Axis) : cutoffFineDrift σ K a = cutoffFineDrift σ' K' a := by
    funext ω
    unfold cutoffFineDrift
    split_ifs with ha
    · rw [lowFreqDrift,lowFreqDrift,indicatorLp_eq_of_set_eq _ _ (h ⟨a,ha⟩)]
    · rfl
  filter_upwards [ae_cutoff_stream_curl σ K,ae_cutoff_stream_curl σ' K'] with ω h1 h2
  obtain ⟨hk,hv,hc⟩ := h1
  obtain ⟨hk',hv',hc'⟩ := h2
  intro q
  exact U.coarseForm_pure_flux_eq_of_same_curl hk hk' hv hc
    (fun x i => by rw [he i]; exact hc' x i) q
end OrientedLines

namespace OrientedLines
variable {dfix : ℕ} {T : ℝ} [Fact (0 < T)]

private noncomputable def reverseLpC :
    Lp ℂ 2 (environmentLaw dfix) →ₗᵢ[ℂ] Lp ℂ 2 (environmentLaw dfix) :=
  Lp.compMeasurePreservingₗᵢ ℂ reverse measurePreserving_reverse

private theorem reverseLpC_lineLpC (k : LineIndex dfix) :
    reverseLpC (lineLpC k) = -lineLpC k := by
  apply Lp.ext
  have hc := Lp.coeFn_compMeasurePreserving (lineLpC k) measurePreserving_reverse
  have h1 := measurePreserving_reverse.quasiMeasurePreserving.ae (memLp_lineVarC k 2).coeFn_toLp
  filter_upwards [hc,h1,(memLp_lineVarC k 2).coeFn_toLp,Lp.coeFn_neg (lineLpC k)] with ω hc h1 h2 h3
  change (Lp.compMeasurePreserving reverse measurePreserving_reverse (lineLpC k)) ω = _
  rw [hc,h3]
  change (lineLpC k) (reverse ω) = -(lineLpC k ω)
  unfold lineLpC
  rw [h1,h2]
  simp [lineVarC]

private theorem reverseLpC_multiplierField (i : OrientedAxis dfix)
    (m : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T)) :
    reverseLpC (multiplierField i m) = -multiplierField i m := by
  have h := reverseLpC.toContinuousLinearMap.hasSum (hasSum_multiplierField (i := i) m)
  simp only [LinearIsometry.coe_toContinuousLinearMap,map_smul,reverseLpC_lineLpC,smul_neg] at h
  exact h.unique (hasSum_multiplierField (i := i) m).neg

theorem ae_multiplierField_reverse (i : OrientedAxis dfix)
    (m : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T)) :
    ∀ᵐ ω ∂environmentLaw dfix, (multiplierField i m) (reverse ω) = -(multiplierField i m ω) := by
  have h := Lp.coeFn_compMeasurePreserving (multiplierField i m) measurePreserving_reverse
  change (reverseLpC (multiplierField i m) : Environment dfix → ℂ) =ᵐ[environmentLaw dfix]
      (fun ω => (multiplierField i m) (reverse ω)) at h
  rw [reverseLpC_multiplierField] at h
  exact h.symm.trans (Lp.coeFn_neg _)

theorem ae_streamEntry_reverse
    (U' : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} →
      Lp ℂ 2 (environmentLaw dfix))
    (h : ∀ i j, ∀ᵐ ω ∂environmentLaw dfix, (U' i j) (reverse ω) = -(U' i j ω))
    (a b : Axis) :
    ∀ᵐ ω ∂environmentLaw dfix, streamEntry' U' a b (reverse ω) = -streamEntry' U' a b ω := by
  by_cases ha : (a:ℕ) < dfix
  · by_cases hb : b ≠ a
    · filter_upwards [h ⟨a,ha⟩ ⟨b,hb⟩] with ω hω
      simp [streamEntry',ha,hb,hω]
    · simp [streamEntry',ha,hb]
  · simp [streamEntry',ha]

theorem ae_cutoff_plaquette_reverse
    (σ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → ℝ)
    (K : ∀ i, Cutoff (σ i) T) :
    ∀ᵐ ω ∂environmentLaw dfix,
      stationaryPlaquette (streamCoeff (fun i j => multiplierField i (cutLp (K i) j))) (reverse ω) =
      fun x a b => -stationaryPlaquette (streamCoeff (fun i j => multiplierField i (cutLp (K i) j))) ω x a b := by
  let U' := fun (i : OrientedAxis dfix) (j : {j : Axis // j ≠ i.1}) =>
    multiplierField i (cutLp (K i) j)
  have h := ae_all_iff.2 fun a : Axis => ae_all_iff.2 fun b : Axis =>
    ae_streamEntry_reverse U' (fun i j => ae_multiplierField_reverse i _) a b
  have hall := ae_all_iff.2 fun x : Site 3 =>
    (measurePreserving_translate (dfix := dfix) x).quasiMeasurePreserving.ae h
  filter_upwards [hall] with ω hω
  funext x a b
  have ht : translate x (reverse ω) = reverse (translate x ω) := rfl
  change streamCoeff U' a b (translate x (reverse ω)) = -streamCoeff U' a b (translate x ω)
  rw [ht,streamCoeff,streamCoeff,hω x b a,hω x a b]
  ring

end OrientedLines

namespace OrientedLines.Analysis
variable {T : ℝ} [Fact (0 < T)] {ι ι' : Type*} [Fintype ι] [Fintype ι']

/-- Fourier coefficients of an indicator transform by a Haar-preserving
change of variables, when the characters transform by the same change. -/
theorem torusCoeff_indicator_eq_of_equiv
    {s : ι → ℝ} {s' : ι' → ℝ} (K : Cutoff s T) (K' : Cutoff s' T)
    (e : (ι → AddCircle T) → (ι' → AddCircle T))
    (he : MeasurePreserving e (torusMeasure ι T) (torusMeasure ι' T))
    (k : ι → ℤ) (k' : ι' → ℤ)
    (hc : ∀ θ, torusChar k' (e θ) = torusChar k θ)
    (hm : ∀ θ, e θ ∈ K'.set ↔ θ ∈ K.set) :
    torusCoeff (indicatorLp K) k = torusCoeff (indicatorLp K') k' := by
  let L : Lp ℂ 2 (torusMeasure ι' T) →ₗᵢ[ℂ] Lp ℂ 2 (torusMeasure ι T) := Lp.compMeasurePreservingₗᵢ ℂ e he
  have hchar : L (torusCharLp k') = torusCharLp k := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (torusCharLp k') he,
      he.quasiMeasurePreserving.ae (memLp_torusChar k' 2).coeFn_toLp,
      (memLp_torusChar k 2).coeFn_toLp] with θ h1 h2 h3
    change (Lp.compMeasurePreserving e he (torusCharLp k')) θ = _
    rw [h1]
    change (torusCharLp k') (e θ) = (torusCharLp k) θ
    unfold torusCharLp
    rw [h2,h3,hc]
  have hind : L (indicatorLp K') = indicatorLp K := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (indicatorLp K') he,
      he.quasiMeasurePreserving.ae (memLp_indicator_cutoff K').coeFn_toLp,
      (memLp_indicator_cutoff K).coeFn_toLp] with θ h1 h2 h3
    change (Lp.compMeasurePreserving e he (indicatorLp K')) θ = _
    rw [h1]
    change (indicatorLp K') (e θ) = (indicatorLp K) θ
    unfold indicatorLp
    rw [h2,h3]
    by_cases ht : θ ∈ K.set
    · rw [Set.indicator_of_mem ((hm θ).2 ht),Set.indicator_of_mem ht]
    · rw [Set.indicator_of_notMem (fun hc => ht ((hm θ).1 hc)),Set.indicator_of_notMem ht]
  rw [torusCoeff_apply,torusCoeff_apply,← hchar,← hind,L.inner_map_map]

end OrientedLines.Analysis

namespace OrientedLines
variable {dfix : ℕ} {T : ℝ} [Fact (0 < T)]

/-- Reindex a field expansion under a measure-preserving map of environments. -/
theorem ae_multiplierField_reindex
    (i i' : OrientedAxis dfix) (m : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T))
    (m' : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i'.1} T))
    (e : TorusIndex i.1 ≃ TorusIndex i'.1)
    (r : Environment dfix → Environment dfix) (hr : MeasurePreserving r (environmentLaw dfix) (environmentLaw dfix))
    (b : ℂ)
    (hline : ∀ k ω, lineVarC (sliceIndex i k) (r ω) = b*lineVarC (sliceIndex i' (e k)) ω)
    (hcoeff : ∀ k, torusCoeff m k = torusCoeff m' (e k)) :
    ∀ᵐ ω ∂environmentLaw dfix, (multiplierField i m) (r ω) = b * (multiplierField i' m') ω := by
  let L : Lp ℂ 2 (environmentLaw dfix) →ₗᵢ[ℂ] Lp ℂ 2 (environmentLaw dfix) := Lp.compMeasurePreservingₗᵢ ℂ r hr
  have hl (k : TorusIndex i.1) : L (lineLpC (sliceIndex i k)) = b • lineLpC (sliceIndex i' (e k)) := by
    apply Lp.ext
    filter_upwards [Lp.coeFn_compMeasurePreserving (lineLpC (sliceIndex i k)) hr,
      hr.quasiMeasurePreserving.ae (memLp_lineVarC (sliceIndex i k) 2).coeFn_toLp,
      (memLp_lineVarC (sliceIndex i' (e k)) 2).coeFn_toLp,
      Lp.coeFn_smul b (lineLpC (sliceIndex i' (e k)))] with ω h1 h2 h3 h4
    change (Lp.compMeasurePreserving r hr (lineLpC (sliceIndex i k))) ω = _
    rw [h1,h4]
    change (lineLpC (sliceIndex i k)) (r ω) = b * (lineLpC (sliceIndex i' (e k))) ω
    unfold lineLpC
    rw [h2,h3,hline]
  have hs := L.toContinuousLinearMap.hasSum (hasSum_multiplierField (i := i) m)
  simp only [LinearIsometry.coe_toContinuousLinearMap,map_smul,hl,hcoeff,smul_smul] at hs
  have hs' : HasSum (fun k : TorusIndex i'.1 => (torusCoeff m' k * b) • lineLpC (sliceIndex i' k))
      (L (multiplierField i m)) := (e.hasSum_iff).1 hs
  have hb := (hasSum_multiplierField (i := i') m').const_smul b
  simp only [smul_smul] at hb
  have heq : L (multiplierField i m) = b • multiplierField i' m' := by
    exact hs'.unique (by simpa only [mul_comm b] using hb)
  have h := Lp.coeFn_compMeasurePreserving (multiplierField i m) hr
  change ((L (multiplierField i m) : Lp ℂ 2 (environmentLaw dfix)) : Environment dfix → ℂ)
        =ᵐ[environmentLaw dfix] (fun ω => (multiplierField i m) (r ω)) at h
  rw [heq] at h
  exact h.symm.trans (Lp.coeFn_smul b _)

end OrientedLines

namespace OrientedLines
open scoped ENNReal
variable {dfix : ℕ} {T : ℝ} [Fact (0 < T)]

/-- The induced bijection on transverse axis sets. -/
def transverseAxisPerm (τ : Equiv.Perm Axis) (i : Axis) :
    {j : Axis // j ≠ i} ≃ {j : Axis // j ≠ τ i} where
  toFun j := ⟨τ j.1, fun h => j.2 (τ.injective h)⟩
  invFun j := ⟨τ.symm j.1, fun h => j.2 (by simpa using congrArg τ h)⟩
  left_inv j := Subtype.ext (τ.symm_apply_apply j.1)
  right_inv j := Subtype.ext (τ.apply_symm_apply j.1)

theorem ae_high_multiplier_perm
    (τ : Equiv.Perm Axis) (hτ : ∀ a : Axis, ((τ a : ℕ) < dfix ↔ (a : ℕ) < dfix))
    (i : OrientedAxis dfix)
    {s : {j : Axis // j ≠ i.1} → ℝ} {s' : {j : Axis // j ≠ (τ i.1)} → ℝ}
    (hs : ∀ j, 0 < s j) (hs' : ∀ j, 0 < s' j) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂environmentLaw dfix,
      (multiplierField i (indicatorLp (ballComplCutoff (T := T) hs hr))) (permEnv τ hτ ω) =
      (multiplierField (orientedPerm τ hτ i) (indicatorLp (ballComplCutoff (T := T) hs' hr))) ω := by
  let i' := orientedPerm τ hτ i
  let e := transverseAxisPerm τ i.1
  let eZ := Equiv.piCongrLeft (fun _ : {j : Axis // j ≠ τ i.1} => ℤ) e
  let eT := MeasurableEquiv.piCongrLeft (fun _ : {j : Axis // j ≠ τ i.1} => AddCircle T) e
  have heT : MeasurePreserving eT (torusMeasure {j : Axis // j ≠ i.1} T)
      (torusMeasure {j : Axis // j ≠ τ i.1} T) :=
    measurePreserving_piCongrLeft (fun _ => (AddCircle.haarAddCircle : Measure (AddCircle T))) e
  have hZ (k : TorusIndex i.1) : (transverseEquiv i'.1).symm (eZ k) =
      planePerm τ i.1 ((transverseEquiv i.1).symm k) := by
    apply Subtype.ext
    funext j
    change (if h : j = τ i.1 then 0 else eZ k ⟨j,h⟩) =
      if h : τ.symm j = i.1 then 0 else k ⟨τ.symm j,h⟩
    by_cases hj : j = τ i.1
    · simp [hj]
    · have h' : τ.symm j ≠ i.1 := fun h => hj (by rw [← h,τ.apply_symm_apply])
      simp [hj,h',eZ,Equiv.piCongrLeft_apply_eq_cast,e,transverseAxisPerm]
  have hchar (k : TorusIndex i.1) (θ : {j : Axis // j ≠ i.1} → AddCircle T) :
      torusChar (eZ k) (eT θ) = torusChar k θ := by
    unfold torusChar
    rw [← e.prod_comp (fun j => fourier (eZ k j) (eT θ j))]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [eZ,eT,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_eq_cast]
  have hmem (θ : {j : Axis // j ≠ i.1} → AddCircle T) :
      eT θ ∈ (ballComplCutoff hs' hr).set ↔ θ ∈ (ballComplCutoff hs hr).set := by
    simp only [ballComplCutoff_set,Set.mem_ofPred_eq]
    rw [← e.sum_comp (fun j => ‖eT θ j‖^2)]
    simp [eT,MeasurableEquiv.coe_piCongrLeft,Equiv.piCongrLeft_apply_eq_cast]
  have hh := ae_multiplierField_reindex i i'
    (indicatorLp (ballComplCutoff (T := T) hs hr))
    (indicatorLp (ballComplCutoff (T := T) hs' hr)) eZ
    (permEnv τ hτ) (measurePreserving_permEnv τ hτ) 1
    (fun k ω => by
      simp only [lineVarC,lineVar,sliceIndex,permEnv_apply,one_mul]
      change ((sgn (ω i' (planePerm τ i.1 ((transverseEquiv i.1).symm k))) : ℝ) : ℂ) = _
      exact congrArg (fun z => ((sgn (ω i' z) : ℝ) : ℂ)) (hZ k).symm)
    (fun k => torusCoeff_indicator_eq_of_equiv _ _ eT heT k (eZ k) (hchar k) hmem)
  simpa using hh

end OrientedLines

namespace OrientedLines
variable {dfix : ℕ} {T : ℝ} [Fact (0 < T)]
theorem cutoffFineDrift_eq_high (σ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → ℝ)
    (K : ∀ i, Cutoff (σ i) T) (a : Axis) (ω : Environment dfix) :
    cutoffFineDrift σ K a ω =
      if h : (a:ℕ) < dfix then (multiplierField ⟨a,h⟩ (indicatorLp (K ⟨a,h⟩)) ω).re/2 else 0 := by
  unfold cutoffFineDrift
  split_ifs with ha
  · rw [lowFreqDrift,multiplierField_sub,multiplierField_torusCharLp_zero,lineDrift,sub_sub_cancel]
  · rfl

theorem translate_permEnv (τ : Equiv.Perm Axis)
    (hτ : ∀ a : Axis, ((τ a : ℕ) < dfix ↔ (a : ℕ) < dfix))
    (ω : Environment dfix) (x : Lattice) :
    translate x (permEnv τ hτ ω) = permEnv τ hτ (translate (permLattice τ x) ω) := by
  funext i u
  change permEnv τ hτ ω i (planeShift i.1 x u) =
    permEnv τ hτ (translate (permLattice τ x) ω) i u
  rw [permEnv_apply,permEnv_apply]
  change ω (orientedPerm τ hτ i) (planePerm τ i.1 (planeShift i.1 x u)) =
    ω (orientedPerm τ hτ i) (planeShift _ (permLattice τ x) (planePerm τ i.1 u))
  have he : planePerm τ i.1 (planeShift i.1 x u) =
      planeShift (τ i.1) (permLattice τ x) (planePerm τ i.1 u) := by
    change planePerm τ i.1 (transverse i.1 (x+u.1)) =
      transverse (τ i.1) (permLattice τ x + (planePerm τ i.1 u).1)
    rw [planePerm_transverse]
    rfl
  exact congrArg (ω (orientedPerm τ hτ i)) he

/-- The high-frequency drift of any Euclidean cutoff is covariant under
permutations preserving the oriented axes, regardless of the Fourier weights. -/
theorem ae_cutoffFineDrift_perm
    (τ : Equiv.Perm Axis) (hτ : ∀ a : Axis, ((τ a : ℕ) < dfix ↔ (a : ℕ) < dfix))
    (σ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → ℝ)
    (hs : ∀ i j, 0 < σ i j) {r : ℝ} (hr : 0 < r) :
    let K := fun i => ballComplCutoff (T := T) (hs i) hr
    ∀ᵐ ω ∂environmentLaw dfix, ∀ (x : Site 3) (a : Axis),
      cutoffFineDrift σ K a (translate x (permEnv τ hτ ω)) =
      cutoffFineDrift σ K (τ a) (translate (permLattice τ x) ω) := by
  dsimp only
  let K := fun i => ballComplCutoff (T := T) (hs i) hr
  have h (a : Axis) : ∀ᵐ ω ∂environmentLaw dfix,
      cutoffFineDrift σ K a (permEnv τ hτ ω) = cutoffFineDrift σ K (τ a) ω := by
    by_cases ha : (a:ℕ) < dfix
    · let i : OrientedAxis dfix := ⟨a,ha⟩
      let i' := orientedPerm τ hτ i
      filter_upwards [ae_high_multiplier_perm (T := T) τ hτ i (hs i) (hs i') hr] with ω hω
      rw [cutoffFineDrift_eq_high,cutoffFineDrift_eq_high,dif_pos ha,dif_pos ((hτ a).2 ha)]
      exact congrArg (fun z : ℂ => z.re/2) hω
    · have hna : ¬ ((τ a : ℕ) < dfix) := fun h => ha ((hτ a).1 h)
      exact Filter.Eventually.of_forall fun ω => by
        simp [cutoffFineDrift,ha,hna]
  have hh := ae_all_iff.2 fun x : Site 3 =>
    (measurePreserving_translate (dfix := dfix) (permLattice τ x)).quasiMeasurePreserving.ae (ae_all_iff.2 h)
  filter_upwards [hh] with ω hω x a
  rw [translate_permEnv]
  exact hω x a
end OrientedLines

namespace OrientedLines
variable {dfix : ℕ}
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

set_option maxHeartbeats 500000 in
/-- The expected pure-flux form on a cube is invariant under permutations
of the oriented axes, for every choice of positive Fourier weights. -/
theorem integral_coarseForm_flux_perm (U : Box 3) (ν : ℝ) (hν : 0 < ν)
    (τ : Equiv.Perm Axis)
    (hc : ∀ i, U.corner (τ i) = U.corner i) (hsize : ∀ i, U.size (τ i) = U.size i)
    (hτ : ∀ a : Axis, ((τ a : ℕ) < dfix ↔ (a : ℕ) < dfix))
    (σ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → ℝ)
    (hs : ∀ i j, 0 < σ i j) {r : ℝ} (hr : 0 < r) (q : Axis → ℝ) :
    let K := fun i => ballComplCutoff (T := 2*Real.pi) (hs i) hr
    let κ := fun ω => stationaryPlaquette (streamCoeff (fun i j => multiplierField i (cutLp (K i) j))) ω
    (∫ ω, U.coarseForm (fun _ _ => ν) (κ ω) 0 q ∂environmentLaw dfix) =
    ∫ ω, U.coarseForm (fun _ _ => ν) (κ ω) 0 (fun j => q (τ j)) ∂environmentLaw dfix := by
  dsimp only
  let K := fun i => ballComplCutoff (T := 2*Real.pi) (hs i) hr
  let κ := fun ω => stationaryPlaquette (streamCoeff (fun i j => multiplierField i (cutLp (K i) j))) ω
  have h := ae_cutoff_stream_curl σ K
  have hh := (measurePreserving_permEnv τ hτ).quasiMeasurePreserving.ae h
  have hperm := ae_cutoffFineDrift_perm (T := 2*Real.pi) τ hτ σ hs hr
  have he : ∀ᵐ ω ∂environmentLaw dfix,
      U.coarseForm (fun _ _ => ν) (κ ω) 0 q =
      U.coarseForm (fun _ _ => ν) (κ (permEnv τ hτ ω)) 0 (fun j => q (τ j)) := by
    filter_upwards [h,hh,hperm] with ω h₁ h₂ h₃
    obtain ⟨hk,hv,hd⟩ := h₁
    obtain ⟨hk',hv',hd'⟩ := h₂
    exact U.coarseForm_pure_flux_eq_of_perm_drift τ hc hsize ν _ _ hk hk'
      _ _ hv hv' hd hd' h₃ q
  rw [integral_congr_ae he]
  let f := fun ω => U.coarseForm (fun _ _ => ν) (κ ω) 0 (fun j => q (τ j))
  have hm : Measurable f := U.measurable_coarseForm (fun _ _ => hν.le)
    (measurable_cutoff_plaquette σ K) (0,fun j => q (τ j))
  have hi := integral_map (μ := environmentLaw dfix) (φ := permEnv τ hτ)
    (f := f) (measurePreserving_permEnv τ hτ).measurable.aemeasurable hm.aestronglyMeasurable
  rw [(measurePreserving_permEnv τ hτ).map_eq] at hi
  exact hi.symm

/-- Equality of the expected diagonal entries corresponding to oriented axes. -/
theorem integral_coarseForm_flux_single_eq (U : Box 3) (ν : ℝ) (hν : 0 < ν)
    (hc : ∀ i j, U.corner i = U.corner j) (hsize : ∀ i j, U.size i = U.size j)
    (σ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → ℝ)
    (hs : ∀ i j, 0 < σ i j) {r : ℝ} (hr : 0 < r)
    (i j : OrientedAxis dfix) :
    let K := fun i => ballComplCutoff (T := 2*Real.pi) (hs i) hr
    let κ := fun ω => stationaryPlaquette (streamCoeff (fun i j => multiplierField i (cutLp (K i) j))) ω
    (∫ ω, U.coarseForm (fun _ _ => ν) (κ ω) 0 (Pi.single i.1 1) ∂environmentLaw dfix) =
    ∫ ω, U.coarseForm (fun _ _ => ν) (κ ω) 0 (Pi.single j.1 1) ∂environmentLaw dfix := by
  dsimp only
  let τ := Equiv.swap i.1 j.1
  have hτ (a : Axis) : ((τ a : ℕ) < dfix ↔ (a : ℕ) < dfix) := by
    by_cases hi : a = i.1
    · subst a; simp [τ,i.2,j.2]
    · by_cases hj : a = j.1
      · subst a; simp [τ,i.2,j.2]
      · rw [show τ a = a from Equiv.swap_apply_of_ne_of_ne hi hj]
  have h := integral_coarseForm_flux_perm U ν hν τ (fun a => hc _ _)
    (fun a => hsize _ _) hτ σ hs hr (Pi.single i.1 1)
  have he : (fun a : Axis => (Pi.single i.1 (1:ℝ) : Axis → ℝ) (τ a)) = Pi.single j.1 1 := by
    funext a
    have hh : τ a = i.1 ↔ a = j.1 := by
      rw [← show τ j.1 = i.1 from Equiv.swap_apply_right _ _]
      exact τ.injective.eq_iff
    simp [Pi.single_apply,hh]
  dsimp only at h
  rwa [he] at h

end OrientedLines

namespace OrientedLines
variable {dfix : ℕ}
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

/-- The expected pure-flux diagonal in an oriented direction is strictly
positive and bounded by the reciprocal of the symmetric coefficient. -/
theorem integral_coarseForm_flux_single_bounds (U : Box 3) (hsize : ∀ j, 0 < U.size j)
    (ν : ℝ) (hν : 0 < ν)
    (σ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → ℝ)
    (K : ∀ i, Cutoff (σ i) (2*Real.pi)) (i : Axis) :
    let κ := fun ω => stationaryPlaquette (streamCoeff (fun i j => multiplierField i (cutLp (K i) j))) ω
    let a := ∫ ω, U.coarseForm (fun _ _ => ν) (κ ω) 0 (Pi.single i 1) ∂environmentLaw dfix
    0 < a ∧ a ≤ ν⁻¹ := by
  dsimp only
  let κ := fun ω => stationaryPlaquette (streamCoeff (fun i j => multiplierField i (cutLp (K i) j))) ω
  let f := fun ω => U.coarseForm (fun _ _ => ν) (κ ω) 0 (Pi.single i 1)
  have hI : Integrable f (environmentLaw dfix) := U.integrable_coarseForm (fun _ _ => hν.le)
    (measurable_cutoff_plaquette σ K) (fun x j k => (memLp_cutoff_plaquette σ K x j k).mono_exponent (by norm_num))
    (0,Pi.single i 1)
  have hp (ω : Environment dfix) : 0 < f ω := U.coarseForm_pos hsize (fun _ _ => hν) (κ ω)
    (P := (0,Pi.single i 1)) (by
      intro h
      have hh := congrArg (fun z : Datum 3 => z.2 i) h
      simp at hh)
  refine ⟨?_,?_⟩
  · rw [integral_pos_iff_support_of_nonneg (fun ω => (hp ω).le) hI]
    have hfull : Function.support f = Set.univ := Set.eq_univ_iff_forall.2 fun ω => (hp ω).ne'
    rw [hfull,measure_univ]
    norm_num
  · have hpt (ω : Environment dfix) : f ω ≤ ν⁻¹ := by
      have hU := U.volume_pos_iff.2 hsize
      have h := U.sinvForm_le hsize hU hν (κ ω) (Pi.single i 1)
      unfold Box.sinvForm at h
      rw [← U.coarseForm_eq_coarseBil hU (fun _ _ => hν) (κ ω) (0,Pi.single i 1)] at h
      simpa [Pi.single_apply] using h
    simpa using integral_mono hI (integrable_const (ν⁻¹)) hpt

theorem integral_coarseForm_flux_single_free (U : Box 3) (hsize : ∀ j, 0 < U.size j)
    (ν : ℝ) (hν : 0 < ν)
    (σ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → ℝ)
    (K : ∀ i, Cutoff (σ i) (2*Real.pi)) (i : Axis) (hi : ¬ (i:ℕ) < dfix) :
    (∫ ω, U.coarseForm (fun _ _ => ν)
      (stationaryPlaquette (streamCoeff (fun j k => multiplierField j (cutLp (K j) k))) ω)
      0 (Pi.single i 1) ∂environmentLaw dfix) = ν⁻¹ := by
  have hq (l : Axis) (hl : (l:ℕ) < dfix) : (Pi.single i (1:ℝ) : Axis → ℝ) l = 0 := by
    have hn : l ≠ i := fun h => hi (h ▸ hl)
    simp [Pi.single_eq_of_ne hn]
  have h := ae_coarseForm_pure_flux_eq_free U
    (fun _ _ => hν) (s := fun _ => ν) (fun _ _ => rfl)
    (U' := fun j k => multiplierField j (cutLp (K j) k))
    (fun _ _ => fieldGradStar_self_multiplierField _) hq
  have hval : U.edgeInner (constField (Pi.single i (1:ℝ)))
      (Box.mulHom (fun _ _ => ν⁻¹) (constField (Pi.single i (1:ℝ)))) = ν⁻¹ := by
    rw [U.edgeInner_comm,U.edgeInner_constField]
    have hmean (j : Axis) := U.edgeMean_of_const (F := Box.mulHom (fun _ _ => ν⁻¹) (constField (Pi.single i (1:ℝ))))
      (c := ν⁻¹ * (Pi.single i (1:ℝ) : Axis → ℝ) j) hsize j (fun _ => rfl)
    simp [hmean,Pi.single_apply]
  rw [integral_congr_ae h,hval]
  simp

theorem integral_coarseForm_flux_single_smul (U : Box 3) (hU : 0 < U.volume)
    (ν : ℝ) (hν : 0 < ν)
    (κ : Environment dfix → Site 3 → Axis → Axis → ℝ) (i : Axis) (b : ℝ) :
    (∫ ω, U.coarseForm (fun _ _ => ν) (κ ω) 0 (Pi.single i b) ∂environmentLaw dfix) =
    b^2*(∫ ω, U.coarseForm (fun _ _ => ν) (κ ω) 0 (Pi.single i 1) ∂environmentLaw dfix) := by
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with ω
  have he : ((0,Pi.single i b) : Datum 3) = b • (0,Pi.single i 1) := by
    ext j <;> by_cases hj : j = i <;> simp [hj]
  rw [U.coarseForm_eq_coarseBil hU (fun _ _ => hν) (κ ω) (0,Pi.single i b),
    U.coarseForm_eq_coarseBil hU (fun _ _ => hν) (κ ω) (0,Pi.single i 1),he,
    ]
  simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
  ring

/-- Existence of the manuscript's positive expected-flux normalization.
The same number works for every positive choice of Fourier weights. -/
theorem exists_cutoff_flux_normalisation (U : Box 3) (hsize : ∀ j, 0 < U.size j)
    (hc : ∀ i j, U.corner i = U.corner j) (hsize' : ∀ i j, U.size i = U.size j)
    (ν : ℝ) (hν : 0 < ν) (hd : 0 < dfix) {r : ℝ} (hr : 0 < r) :
    ∃ s : ℝ, ν ≤ s ∧
      ∀ (σ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → ℝ)
        (hs : ∀ i j, 0 < σ i j) (i : Axis),
      let K := fun i => ballComplCutoff (T := 2*Real.pi) (hs i) hr
      let κ := fun ω => stationaryPlaquette (streamCoeff (fun j k => multiplierField j (cutLp (K j) k))) ω
      (∫ ω, U.coarseForm (fun _ _ => ν) (κ ω) 0
        (Pi.single i (Real.sqrt (if (i:ℕ) < dfix then s else ν))) ∂environmentLaw dfix) = 1 := by
  let σ₀ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → ℝ := fun _ _ => ν
  let K₀ : ∀ i, Cutoff (σ₀ i) (2*Real.pi) := fun i => ballComplCutoff (T := 2*Real.pi) (fun _ => hν) hr
  let κ₀ := fun ω => stationaryPlaquette (streamCoeff (fun j k => multiplierField j (cutLp (K₀ j) k))) ω
  let i₀ : OrientedAxis dfix := ⟨0,by exact hd⟩
  let a := ∫ ω, U.coarseForm (fun _ _ => ν) (κ₀ ω) 0 (Pi.single i₀.1 1) ∂environmentLaw dfix
  have ha : 0 < a ∧ a ≤ ν⁻¹ := integral_coarseForm_flux_single_bounds U hsize ν hν σ₀ K₀ i₀.1
  have hsν : ν ≤ a⁻¹ := by
    have h := inv_anti₀ ha.1 ha.2
    simpa using h
  refine ⟨a⁻¹,hsν,?_⟩
  intro σ hs i
  dsimp only
  let K := fun j => ballComplCutoff (T := 2*Real.pi) (hs j) hr
  let κ := fun ω => stationaryPlaquette (streamCoeff (fun j k => multiplierField j (cutLp (K j) k))) ω
  change (∫ ω, U.coarseForm (fun _ _ => ν) (κ ω) 0
      (Pi.single i (Real.sqrt (if (i:ℕ) < dfix then a⁻¹ else ν))) ∂environmentLaw dfix) = 1
  rw [integral_coarseForm_flux_single_smul U (U.volume_pos_iff.2 hsize) ν hν κ i]
  by_cases hi : (i:ℕ) < dfix
  · rw [if_pos hi,Real.sq_sqrt (inv_nonneg.2 ha.1.le)]
    have h := ae_coarseForm_pure_flux_eq_cutoff_set U ν σ σ₀ K K₀ (fun j => by simp [K,K₀,ballComplCutoff_set])
    have hI : (∫ ω, U.coarseForm (fun _ _ => ν) (κ ω) 0 (Pi.single i 1) ∂environmentLaw dfix) =
        ∫ ω, U.coarseForm (fun _ _ => ν) (κ₀ ω) 0 (Pi.single i 1) ∂environmentLaw dfix := by
      apply integral_congr_ae
      filter_upwards [h] with ω hh
      exact hh _
    rw [hI]
    have hEq := integral_coarseForm_flux_single_eq U ν hν hc hsize' σ₀
      (fun _ _ => hν) hr (⟨i,hi⟩ : OrientedAxis dfix) i₀
    dsimp only at hEq
    change (∫ ω, U.coarseForm (fun _ _ => ν) (κ₀ ω) 0 (Pi.single i 1) ∂environmentLaw dfix) = a at hEq
    rw [hEq,inv_mul_cancel₀ ha.1.ne']
  · rw [if_neg hi,Real.sq_sqrt hν.le,integral_coarseForm_flux_single_free U hsize ν hν σ K i hi,
      mul_inv_cancel₀ hν.ne']

end OrientedLines

namespace OrientedLines
variable {dfix : ℕ}
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

set_option maxHeartbeats 500000 in
/-- The expected mixed gradient-flux form vanishes by reversal of the line signs. -/
theorem meanCoarseBil_cutoff_mixed_eq_zero (U : Box 3) (hU : 0 < U.volume)
    {ν : ℝ} (hν : 0 < ν)
    (σ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → ℝ)
    (K : ∀ i, Cutoff (σ i) (2*Real.pi)) (p q : Axis → ℝ) :
    let κ := fun ω => stationaryPlaquette (streamCoeff (fun i j => multiplierField i (cutLp (K i) j))) ω
    U.meanCoarseBil (environmentLaw dfix) hU (fun _ _ => hν) κ (p,0) (0,q) = 0 := by
  dsimp only
  exact U.meanCoarseBil_mixed_eq_zero hU (fun _ _ => hν) (measurable_cutoff_plaquette σ K)
    (fun x i j => (memLp_cutoff_plaquette σ K x i j).mono_exponent (by norm_num))
    (r := reverseEquiv) measurePreserving_reverse (ae_cutoff_plaquette_reverse σ K) p q
end OrientedLines

namespace OrientedLines
variable {dfix : ℕ} {T : ℝ} [Fact (0 < T)]

/-- Reflection of the transverse Fourier index. -/
def transverseIndexReflect (k i : Axis) : TorusIndex i ≃ TorusIndex i :=
  Equiv.piCongrRight (fun j : {j : Axis // j ≠ i} => if j.1=k then Equiv.neg ℤ else Equiv.refl ℤ)

theorem transverseIndexReflect_apply (k i : Axis) (m : TorusIndex i) (j : {j : Axis // j ≠ i}) :
    transverseIndexReflect k i m j = if j.1=k then -m j else m j := by
  by_cases h : j.1=k <;> simp [transverseIndexReflect,h]

/-- The same reflection of the transverse torus. -/
def transverseTorusReflect (k i : Axis) (θ : {j : Axis // j ≠ i} → AddCircle T) :
    {j : Axis // j ≠ i} → AddCircle T := fun j => if j.1=k then -θ j else θ j

theorem measurePreserving_transverseTorusReflect (k i : Axis) :
    MeasurePreserving (transverseTorusReflect (T := T) k i)
      (torusMeasure {j : Axis // j ≠ i} T) (torusMeasure {j : Axis // j ≠ i} T) := by
  unfold transverseTorusReflect torusMeasure
  apply measurePreserving_pi (ι := {j : Axis // j ≠ i})
    (fun _ => (AddCircle.haarAddCircle : Measure (AddCircle T)))
    (fun _ => (AddCircle.haarAddCircle : Measure (AddCircle T)))
    (f := fun j (t : AddCircle T) => if j.1=k then -t else t)
  intro j
  by_cases h : j.1=k
  · simpa only [if_pos h] using Measure.measurePreserving_neg (AddCircle.haarAddCircle (T := T))
  · simp only [if_neg h]
    change MeasurePreserving id _ _
    exact MeasurePreserving.id _

theorem transverseIndexReflect_planeReflect (k i : Axis) (m : TorusIndex i) :
    (transverseEquiv i).symm (transverseIndexReflect k i m) =
      planeReflect k i ((transverseEquiv i).symm m) := by
  apply Subtype.ext
  funext j
  by_cases hj : j=i
  · subst j
    exact ((transverseEquiv i).symm _).2.trans (planeReflect k i _).2.symm
  · by_cases hk : j=k
    · subst j
      simp [transverseEquiv,hj,planeReflect,transverseIndexReflect_apply]
    · simp [transverseEquiv,hj,planeReflect,reflectLattice_of_ne hk,transverseIndexReflect_apply,hk]

omit [Fact (0 < T)] in
theorem torusChar_transverseReflect (k i : Axis) (m : TorusIndex i)
    (θ : {j : Axis // j ≠ i} → AddCircle T) :
    torusChar (transverseIndexReflect k i m) (transverseTorusReflect k i θ) = torusChar m θ := by
  unfold torusChar
  refine Finset.prod_congr rfl fun j _ => ?_
  by_cases h : j.1=k
  · simp [transverseIndexReflect_apply,transverseTorusReflect,h, fourier_apply]
  · simp [transverseIndexReflect_apply,transverseTorusReflect,h]

theorem ae_high_multiplier_reflect (k : Axis) (i : OrientedAxis dfix)
    {s : {j : Axis // j ≠ i.1} → ℝ} (hs : ∀ j, 0 < s j) {r : ℝ} (hr : 0 < r) :
    ∀ᵐ ω ∂environmentLaw dfix,
      (multiplierField i (indicatorLp (ballComplCutoff (T := T) hs hr))) (reflectEnv k ω) =
      (if i.1=k then -1 else 1) * (multiplierField i (indicatorLp (ballComplCutoff (T := T) hs hr))) ω := by
  let K := ballComplCutoff (T := T) hs hr
  have hm (θ : {j : Axis // j ≠ i.1} → AddCircle T) :
      transverseTorusReflect k i.1 θ ∈ K.set ↔ θ ∈ K.set := by
    simp only [K,ballComplCutoff_set,Set.mem_ofPred_eq]
    have h : (∑ j, ‖transverseTorusReflect k i.1 θ j‖^2) = ∑ j, ‖θ j‖^2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      by_cases hj : j.1=k <;> simp [transverseTorusReflect,hj]
    rw [h]
  apply ae_multiplierField_reindex i i (indicatorLp K) (indicatorLp K)
    (transverseIndexReflect k i.1) (reflectEnv k) (measurePreserving_reflectEnv k)
    (if i.1=k then -1 else 1)
  · intro m ω
    unfold lineVarC lineVar
    simp only [sliceIndex,transverseIndexReflect_planeReflect]
    simp only [reflectEnv,flipAxis,reindexEnv]
    by_cases h : i.1=k
    · rw [if_pos h,decide_eq_true h]
      cases ω i (planeReflect k i.1 ((transverseEquiv i.1).symm m)) <;> norm_num [sgn]
    · rw [if_neg h,decide_eq_false h]
      simp
  · intro m
    exact torusCoeff_indicator_eq_of_equiv K K
      (transverseTorusReflect k i.1) (measurePreserving_transverseTorusReflect k i.1)
      m (transverseIndexReflect k i.1 m) (torusChar_transverseReflect k i.1 m) hm

theorem reflectLattice_add (k : Axis) (x y : Lattice) :
    reflectLattice k (x+y) = reflectLattice k x+reflectLattice k y := by
  funext j
  by_cases h : j=k
  · subst j; simp [add_comm]
  · simp [reflectLattice_of_ne h]

theorem translate_reflectEnv (k : Axis) (ω : Environment dfix) (x : Lattice) :
    translate x (reflectEnv k ω) = reflectEnv k (translate (reflectLattice k x) ω) := by
  funext i u
  change xor (decide (i.1=k)) (ω i (planeReflect k i.1 (planeShift i.1 x u))) =
    xor (decide (i.1=k)) (ω i (planeShift i.1 (reflectLattice k x) (planeReflect k i.1 u)))
  congr 2
  change planeReflect k i.1 (transverse i.1 (x+u.1)) =
    transverse i.1 (reflectLattice k x+(planeReflect k i.1 u).1)
  rw [planeReflect_transverse,reflectLattice_add]
  rfl

theorem ae_cutoffFineDrift_reflect
    (k : Axis)
    (σ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → ℝ)
    (hs : ∀ i j, 0 < σ i j) {r : ℝ} (hr : 0 < r) :
    let K := fun i => ballComplCutoff (T := T) (hs i) hr
    ∀ᵐ ω ∂environmentLaw dfix, ∀ (x : Site 3) (a : Axis),
      cutoffFineDrift σ K a (translate x (reflectEnv k ω)) =
        if a=k then -cutoffFineDrift σ K a (translate (reflectLattice k x) ω)
        else cutoffFineDrift σ K a (translate (reflectLattice k x) ω) := by
  dsimp only
  let K := fun i => ballComplCutoff (T := T) (hs i) hr
  have h (a : Axis) : ∀ᵐ ω ∂environmentLaw dfix,
      cutoffFineDrift σ K a (reflectEnv k ω) =
        if a=k then -cutoffFineDrift σ K a ω else cutoffFineDrift σ K a ω := by
    by_cases ha : (a:ℕ) < dfix
    · let i : OrientedAxis dfix := ⟨a,ha⟩
      filter_upwards [ae_high_multiplier_reflect (T := T) k i (hs i) hr] with ω hω
      rw [cutoffFineDrift_eq_high,dif_pos ha,cutoffFineDrift_eq_high,dif_pos ha]
      by_cases h : a=k
      · rw [if_pos h] at hω ⊢
        have hp := congrArg (fun z : ℂ => z.re/2) hω
        simp only [neg_mul,one_mul,Complex.neg_re] at hp
        linarith
      · rw [if_neg h] at hω ⊢
        simpa only [one_mul] using congrArg (fun z : ℂ => z.re/2) hω
    · exact Filter.Eventually.of_forall fun ω => by simp [cutoffFineDrift,ha]
  have hh := ae_all_iff.2 fun x : Site 3 =>
    (measurePreserving_translate (dfix := dfix) (reflectLattice k x)).quasiMeasurePreserving.ae (ae_all_iff.2 h)
  filter_upwards [hh] with ω hω x a
  rw [translate_reflectEnv]
  exact hω x a

end OrientedLines

namespace OrientedLines
variable {dfix : ℕ}
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

/-- Reflection invariance of the expected pure-flux form for the actual
Fourier cutoff, also for cells which are not centred at the origin. -/
theorem integral_coarseForm_flux_reflect (U : Box 3) (ν : ℝ) (hν : 0 < ν)
    (k : Axis)
    (σ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → ℝ)
    (hs : ∀ i j, 0 < σ i j) {r : ℝ} (hr : 0 < r) (q : Axis → ℝ) :
    let K := fun i => ballComplCutoff (T := 2*Real.pi) (hs i) hr
    let κ := fun ω => stationaryPlaquette (streamCoeff (fun i j => multiplierField i (cutLp (K i) j))) ω
    (∫ ω, U.coarseForm (fun _ _ => ν) (κ ω) 0 q ∂environmentLaw dfix) =
    ∫ ω, U.coarseForm (fun _ _ => ν) (κ ω) 0 (signFlip k q) ∂environmentLaw dfix := by
  dsimp only
  let K := fun i => ballComplCutoff (T := 2*Real.pi) (hs i) hr
  let κ := fun ω => stationaryPlaquette (streamCoeff (fun i j => multiplierField i (cutLp (K i) j))) ω
  let c := U.siteReflect k 0
  let R : Environment dfix → Environment dfix := reflectEnv k ∘ translate c
  have hR : MeasurePreserving R (environmentLaw dfix) (environmentLaw dfix) :=
    (measurePreserving_reflectEnv k).comp (measurePreserving_translate c)
  have hsite (x : Site 3) : reflectLattice k x+c = U.siteReflect k x := by
    funext j
    by_cases h : j=k
    · subst j
      simp [c]
      omega
    · simp [c,reflectLattice_of_ne h,U.siteReflect_apply_of_ne k h]
  have h := ae_cutoff_stream_curl σ K
  have hh := hR.quasiMeasurePreserving.ae h
  have hreflect := (measurePreserving_translate (dfix := dfix) c).quasiMeasurePreserving.ae
    (ae_cutoffFineDrift_reflect (T := 2*Real.pi) k σ hs hr)
  have he : ∀ᵐ ω ∂environmentLaw dfix,
      U.coarseForm (fun _ _ => ν) (κ ω) 0 q =
      U.coarseForm (fun _ _ => ν) (κ (R ω)) 0 (signFlip k q) := by
    filter_upwards [h,hh,hreflect] with ω h₁ h₂ h₃
    obtain ⟨hk,hv,hd⟩ := h₁
    obtain ⟨hk',hv₂,hd'⟩ := h₂
    have hv' (x : Site 3) (i : Axis) :
        cutoffFineDrift σ K i (translate x (R ω)) =
        if i=k then -cutoffFineDrift σ K i (translate (U.siteReflect k x) ω)
        else cutoffFineDrift σ K i (translate (U.siteReflect k x) ω) := by
      simpa only [R,Function.comp_apply,translate_translate,hsite] using h₃ x i
    exact U.coarseForm_pure_flux_eq_of_reflect_drift k ν _ _ hk hk'
      _ _ hv hv₂ hd hd' hv' q
  rw [integral_congr_ae he]
  let f := fun ω => U.coarseForm (fun _ _ => ν) (κ ω) 0 (signFlip k q)
  have hm : Measurable f := U.measurable_coarseForm (fun _ _ => hν.le)
    (measurable_cutoff_plaquette σ K) (0,signFlip k q)
  have hi := integral_map (μ := environmentLaw dfix) (φ := R)
    (f := f) hR.measurable.aemeasurable hm.aestronglyMeasurable
  rw [hR.map_eq] at hi
  exact hi.symm

end OrientedLines
namespace OrientedLines
variable {dfix : ℕ}
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

/-- Proposition 2.2 (canon): the full expected form has the stated diagonal
flux block, vanishing mixed blocks, and the lower bound on its gradient block.
The same normalization is valid for every choice of positive Fourier weights. -/
theorem exists_cutoff_expected_canonical (U : Box 3) (hsize : ∀ j, 0 < U.size j)
    (hc : ∀ i j, U.corner i = U.corner j) (hsize' : ∀ i j, U.size i = U.size j)
    (ν : ℝ) (hν : 0 < ν) (hd : 0 < dfix) {r : ℝ} (hr : 0 < r) :
    ∃ s : ℝ, ν ≤ s ∧
      ∀ (σ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → ℝ)
        (hs : ∀ i j, 0 < σ i j),
      let K := fun i => ballComplCutoff (T := 2*Real.pi) (hs i) hr
      let κ := fun ω => stationaryPlaquette (streamCoeff (fun j k => multiplierField j (cutLp (K j) k))) ω
      let a := fun i : Axis => if (i:ℕ) < dfix then s else ν
      let A := U.meanCoarseBil (environmentLaw dfix) (U.volume_pos_iff.2 hsize) (fun _ _ => hν) κ
      (∀ P Q : Datum 3, A P Q = A (P.1,0) (Q.1,0) + ∑ i, (a i)⁻¹*(P.2 i*Q.2 i)) ∧
      (∀ p : Axis → ℝ, (∑ i,a i*(p i)^2) ≤ A (p,0) (p,0)) := by
  obtain ⟨s,hsν,hnorm⟩ := exists_cutoff_flux_normalisation (dfix := dfix) U hsize hc hsize' ν hν hd hr
  refine ⟨s,hsν,?_⟩
  intro σ hs
  dsimp only
  let K := fun i => ballComplCutoff (T := 2*Real.pi) (hs i) hr
  let κ := fun ω => stationaryPlaquette (streamCoeff (fun j k => multiplierField j (cutLp (K j) k))) ω
  let a := fun i : Axis => if (i:ℕ) < dfix then s else ν
  let μ := environmentLaw dfix
  have hU := U.volume_pos_iff.2 hsize
  have hκm := measurable_cutoff_plaquette σ K
  have hκ (x : Site 3) (i j : Axis) := (memLp_cutoff_plaquette σ K x i j).mono_exponent (show (2:ENNReal) ≤ 4 by norm_num)
  let A := U.meanCoarseBilHom μ hU (fun _ _ => hν) hκm hκ
  let F := U.meanFluxForm μ hU (fun _ _ => hν) hκm hκ
  have hFe (q : Axis → ℝ) : F q q = ∫ ω, U.coarseForm (fun _ _ => ν) (κ ω) 0 q ∂μ := by
    change (∫ ω,U.coarseBil hU (fun _ _ => hν) (κ ω) (0,q) (0,q) ∂μ) = _
    apply integral_congr_ae
    filter_upwards [] with ω
    exact (U.coarseForm_eq_coarseBil hU (fun _ _ => hν) (κ ω) (0,q)).symm
  have hflip (k : Axis) (q : Axis → ℝ) : F (signFlip k q) (signFlip k q) = F q q := by
    rw [hFe,hFe]
    exact (integral_coarseForm_flux_reflect U ν hν k σ hs hr q).symm
  have hsymm : ∀ p q, F p q = F q p := U.meanFluxForm_comm μ hU (fun _ _ => hν) hκm hκ
  have ha (i : Axis) : 0 < a i := by
    dsimp [a]; split <;> linarith
  have hdiag (i : Axis) : diagEntry F i = (a i)⁻¹ := by
    have h := integral_coarseForm_flux_single_smul U hU ν hν κ i (Real.sqrt (a i))
    rw [Real.sq_sqrt (ha i).le] at h
    have hh := hnorm σ hs i
    dsimp only at hh
    change (∫ ω, U.coarseForm (fun _ _ => ν) (κ ω) 0 (Pi.single i (Real.sqrt (a i))) ∂μ) = 1 at hh
    rw [hh, ← hFe] at h
    change F (Pi.single i 1) (Pi.single i 1) = (a i)⁻¹
    calc
      _ = (a i)⁻¹ * (a i * F (Pi.single i 1) (Pi.single i 1)) := by
        rw [← mul_assoc,inv_mul_cancel₀ (ha i).ne',one_mul]
      _ = _ := by rw [← h,mul_one]
  have hF (q q' : Axis → ℝ) : F q q' = ∑ i,(a i)⁻¹*(q i*q' i) := by
    rw [apply_eq_sum_diag_of_signFlip hsymm hflip]
    simp only [hdiag]
  have hmixed (p q : Axis → ℝ) : A (p,0) (0,q) = 0 :=
    meanCoarseBil_cutoff_mixed_eq_zero U hU hν σ K p q
  have hmixed' (p q : Axis → ℝ) : A (0,q) (p,0) = 0 := by
    change U.meanCoarseBil μ hU (fun _ _ => hν) κ (0,q) (p,0) = 0
    rw [U.meanCoarseBil_comm]
    exact hmixed p q
  constructor
  · rintro ⟨p,q⟩ ⟨p',q'⟩
    change A (p,q) (p',q') = A (p,0) (p',0) + ∑ i,(a i)⁻¹*(q i*q' i)
    have hp : ((p,q) : Datum 3) = (p,0)+(0,q) := by ext <;> simp
    have hp' : ((p',q') : Datum 3) = (p',0)+(0,q') := by ext <;> simp
    simp only [hp,hp',map_add,LinearMap.add_apply,hmixed,hmixed',zero_add,add_zero]
    change A (p,0) (p',0)+F q q' = _
    rw [hF]
  · intro p
    change (∑ i,a i*(p i)^2) ≤ A (p,0) (p,0)
    let q := fun i : Axis => a i*p i
    let P : Datum 3 := (p,0)
    let R : Datum 3 := (0,q)
    have hterm := le_ciSup (U.bddAbove_legendre_mean hsize hU (fun _ _ => hν) hκm hκ (swapPair P)) R
    have hdual := U.legendre_mean_le_meanCoarseBil hsize hU (fun _ _ => hν) hκm hκ P
    have h := hterm.trans hdual
    change 2*datumDotHom (swapPair P) R - F q q ≤ A P P at h
    have hd1 : datumDotHom (swapPair P) R = ∑ i,a i*(p i)^2 := by
      change datumDot (swapPair P) R = _
      simp [P,R,swapPair,datumDot,dotProduct]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [q]; ring
    have hd2 : F q q = ∑ i,a i*(p i)^2 := by
      rw [hF]
      refine Finset.sum_congr rfl fun i _ => ?_
      dsimp [q]
      field_simp [(ha i).ne']
    rw [hd1,hd2] at h
    linarith

end OrientedLines

namespace OrientedLines
variable {dfix : ℕ}
local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

/-- Proposition 2.2: each free direction is an eigenvector of the pure-flux block
in every cell, for almost every orientation environment. -/
theorem ae_cutoff_sinvForm_single_free (U : Box 3) (hsize : ∀ j, 0 < U.size j)
    (ν : ℝ) (hν : 0 < ν)
    (σ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → ℝ)
    (K : ∀ i, Cutoff (σ i) (2*Real.pi)) (i : Axis) (hi : ¬ (i:ℕ) < dfix) :
    ∀ᵐ ω ∂environmentLaw dfix, ∀ q : Axis → ℝ,
      U.sinvForm (U.volume_pos_iff.2 hsize) (fun _ _ => hν)
        (stationaryPlaquette (streamCoeff (fun j k => multiplierField j (cutLp (K j) k))) ω)
        (Pi.single i 1) q = ν⁻¹ * q i := by
  have hq (l : Axis) (hl : (l:ℕ) < dfix) : (Pi.single i (1:ℝ) : Axis → ℝ) l = 0 := by
    have hn : l ≠ i := fun h => hi (h ▸ hl)
    simp [Pi.single_eq_of_ne hn]
  filter_upwards [ae_coarseForm_pure_flux_eq_free U
    (fun _ _ => hν) (s := fun _ => ν) (fun _ _ => rfl)
    (U' := fun j k => multiplierField j (cutLp (K j) k))
    (fun _ _ => fieldGradStar_self_multiplierField _) hq] with ω hω q
  have hval : U.edgeInner (constField (Pi.single i (1:ℝ)))
      (Box.mulHom (fun _ _ => ν⁻¹) (constField (Pi.single i (1:ℝ)))) = ν⁻¹ := by
    rw [U.edgeInner_comm,U.edgeInner_constField]
    have hmean (j : Axis) := U.edgeMean_of_const (F := Box.mulHom (fun _ _ => ν⁻¹) (constField (Pi.single i (1:ℝ))))
      (c := ν⁻¹ * (Pi.single i (1:ℝ) : Axis → ℝ) j) hsize j (fun _ => rfl)
    simp [hmean,Pi.single_apply]
  rw [hval] at hω
  have hh := U.sinvForm_eq_of_saturates hsize ν hν _ (Pi.single i 1) (by simpa [Pi.single_apply] using hω) q
  simpa [Pi.single_apply] using hh
end OrientedLines
