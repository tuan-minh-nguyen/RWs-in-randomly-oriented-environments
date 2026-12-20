module

public import OrientedLines.Model.LineStreamResponse
public import OrientedLines.Model.MultiplierCoefficients
public import OrientedLines.Discrete.Box
public import OrientedLines.Analysis.CutoffTranslation
public import OrientedLines.Model.SubGaussian
/-! # Restriction of the line variables in a cell

We project the actual Fourier coefficient arrays onto the omitted lines,
control their squared norms, and combine the sub-Gaussian maximum estimate
with the weighted plaquette operator bound. -/

@[expose] public section

open MeasureTheory Set Finset OrientedLines.Analysis
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
variable {dfix : ℕ} {T : ℝ} [Fact (0<T)]

/-- Coefficient projection onto the lines omitted by a restriction. -/
noncomputable def omittedLineCoeffs (A : Set (LineIndex dfix)) :
    lp (fun _ : LineIndex dfix => ℝ) 2 →ₗ[ℝ] lp (fun _ : LineIndex dfix => ℝ) 2 := by
  classical
  let F := fun (a : lp (fun _ : LineIndex dfix => ℝ) 2) =>
    (⟨fun b => if b∈A then 0 else a b, (lp.memℓp a).norm.mono (fun b => by split_ifs <;> simp)⟩ :
      lp (fun _ : LineIndex dfix => ℝ) 2)
  exact {
    toFun := F
    map_add' := fun a b => by
      ext k
      change (if k∈A then 0 else (a+b) k)=(F a+F b) k
      rw [lp.coeFn_add]
      change (if k∈A then 0 else a k+b k) =
        (if k∈A then 0 else a k)+(if k∈A then 0 else b k)
      by_cases h : k∈A <;> simp [h]
    map_smul' := fun r a => by ext k; change (if k∈A then 0 else (r • a) k)=(r • F a) k; rw [lp.coeFn_smul,Pi.smul_apply]; by_cases h : k∈A <;> simp [F,h,lp.coeFn_smul] }

theorem omittedLineCoeffs_apply (A : Set (LineIndex dfix))
    (a : lp (fun _ : LineIndex dfix => ℝ) 2) (b : LineIndex dfix) :
    omittedLineCoeffs A a b = Aᶜ.indicator (fun b => a b) b := by
  classical
  change (if b∈A then 0 else a b)=_
  by_cases hb : b∈A <;> simp [hb]

theorem norm_sq_omitted_multiplierLineCoeffs_le (i : OrientedAxis dfix)
    (m : Lp ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} T)) (y : TorusIndex i.1)
    (A : Set (LineIndex dfix)) (P : TorusIndex i.1 → Prop) [DecidablePred P]
    (hA : ∀ k, ¬P k → sliceIndex i (k+y)∈A) :
    ‖omittedLineCoeffs A (multiplierLineCoeffs i (charMul y m))‖^2 ≤
      ∑' k, if P k then ‖torusCoeff m k‖^2 else 0 := by
  classical
  let f := omittedLineCoeffs A (multiplierLineCoeffs i (charMul y m))
  let e : TorusIndex i.1 → LineIndex dfix := fun k => sliceIndex i (k+y)
  have he : Function.Injective e := fun k l h => add_right_cancel (injective_sliceIndex i h)
  have hsupport : Function.support (fun b => (f b)^2) ⊆ range e := by
    intro b hb
    by_contra hn
    have hn' : b∉range (sliceIndex i) := by
      rintro ⟨k,rfl⟩
      exact hn ⟨k-y,by simp [e]⟩
    have hf : f b=0 := by
      dsimp only [f]
      rw [omittedLineCoeffs_apply]
      by_cases hh : b∈A
      · simp [hh]
      · rw [indicator_of_mem (Set.mem_compl hh)]
        exact multiplierLineCoeffs_off_slice _ _ hn'
    exact hb (by simp [hf])
  have hf := lp.hasSum_norm (p:= (2:ℝ≥0∞)) (by norm_num) f
  have hf' : HasSum (fun b => (f b)^2) (‖f‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two,Real.norm_eq_abs,sq_abs] using hf
  have hsum := lp.hasSum_norm (p:= (2:ℝ≥0∞)) (by norm_num) (torusCoeff m)
  have hg : Summable (fun k => ‖torusCoeff m k‖^2) := by
    simpa only [ENNReal.toReal_ofNat,Real.rpow_two] using hsum.summable
  have hg' : Summable (fun k => if P k then ‖torusCoeff m k‖^2 else 0) :=
    Summable.of_nonneg_of_le (fun k => by split_ifs <;> positivity) (fun k => by split_ifs <;> simp) hg
  change ‖f‖^2≤_
  rw [← hf'.tsum_eq,← he.tsum_eq hsupport]
  refine Summable.tsum_le_tsum (fun k => ?_) (hf'.summable.comp_injective he) hg'
  dsimp only [f,e]
  rw [omittedLineCoeffs_apply]
  by_cases hk : P k
  · rw [if_pos hk]
    by_cases hke : sliceIndex i (k+y)∈A
    · simp [hke]
    · rw [indicator_of_mem (Set.mem_compl hke),multiplierLineCoeffs_slice,torusCoeff_charMul,add_sub_cancel_right]
      rw [← sq_abs ((torusCoeff m k).re)]
      exact (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mpr (Complex.abs_re_le_norm _)
  · rw [if_neg hk,indicator_of_notMem (by simpa using hA k hk),zero_pow (by decide : 2≠0)]


open Discrete
/-- Lines within transverse sup norm distance at most D from a cell. -/
def retainedLines (U : Box 3) (D : ℝ) : Set (LineIndex dfix) :=
  {b | ∃ x∈U.vertices, ∀ j : Axis, j≠b.1.1 → |(b.2.val j:ℝ)-(x j:ℝ)|≤D}

theorem card_transverse_axes (i : Axis) : Fintype.card {j : Axis // j≠i}=2 := by
  fin_cases i <;> decide

theorem sliceIndex_mem_retainedLines (U : Box 3) {D : ℝ} (hD : 0<D)
    (x : Site 3) (hx : x∈U.vertices) (i : OrientedAxis dfix)
    (e : Fin 2≃{j : Axis // j≠i.1}) (k : TorusIndex i.1)
    (hk : ¬1<((k (e 0):ℝ)/D)^2+((k (e 1):ℝ)/D)^2) :
    sliceIndex i (k+transversePart i.1 x)∈retainedLines U D := by
  refine ⟨x,hx,?_⟩
  intro j hj
  change j≠i.1 at hj
  let l : {j : Axis // j≠i.1} := ⟨j,hj⟩
  have h0 : ∀ a : Fin 2, ((k (e a):ℝ)/D)^2≤1 := by
    intro a
    fin_cases a
    · change ((k (e 0):ℝ)/D)^2≤1
      linarith [sq_nonneg ((k (e 1):ℝ)/D)]
    · change ((k (e 1):ℝ)/D)^2≤1
      linarith [sq_nonneg ((k (e 0):ℝ)/D)]
  have h1 := h0 (e.symm l)
  rw [e.apply_symm_apply] at h1
  have h2 : |(k l:ℝ)/D|≤1 := by
    rw [← sq_abs ((k l:ℝ)/D)] at h1
    exact (sq_le_sq₀ (abs_nonneg _) (by norm_num : (0:ℝ)≤1)).mp (by simpa using h1)
  have h3 : |(k l:ℝ)|≤D := by
    rw [abs_div,abs_of_pos hD] at h2
    exact (div_le_one hD).mp h2
  change |(((transverseEquiv i.1).symm (k+transversePart i.1 x)).val j:ℝ) - (x j:ℝ)| ≤ D
  -- The stored transverse point is k+x.
  simpa [sliceIndex,transverseEquiv,transversePart,l,hj,Pi.add_apply] using h3


local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

/-- Actual stream entry tail at every vertex in the cell that is being restricted. -/
theorem exists_omitted_streamEntryLineCoeffs_bound :
    ∃ C : ℝ, 0<C ∧ ∀ {dfix : ℕ} (U : Box 3) (x : Site 3) (_hx : x∈U.vertices)
      (σ : ∀ i : OrientedAxis dfix, {j : Axis // j≠i.1}→ℝ)
      (S r D : ℝ) (_hS : 1≤S) (hσ : ∀ i j,1≤σ i j ∧ σ i j≤S)
      (hr : 0<r) (_hr1 : r≤1/2) (_hD : 4/r≤D) (k l : Axis),
      let K := fun i => ballComplCutoff (T:=2*Real.pi) (fun j => zero_lt_one.trans_le (hσ i j).1) hr
      let m : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
      ‖omittedLineCoeffs (retainedLines U D) (streamEntryLineCoeffs m x k l)‖^2≤
        C*S^4/(D*r) := by
  classical
  choose C hC hc using fun k : Axis => exists_cutLp_coeff_tail_bound (ι:={j : Axis // j≠k})
  let C₀ := ∑ k : Axis, C k
  have hC₀ : 0<C₀ := Finset.sum_pos (fun k _ => hC k) ⟨0,Finset.mem_univ _⟩
  refine ⟨C₀,hC₀,?_⟩
  intro dfix U x hx σ S r D hS hσ hr hr1 hD k l
  dsimp only
  let K := fun i => ballComplCutoff (T:=2*Real.pi) (fun j => zero_lt_one.trans_le (hσ i j).1) hr
  let m : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
  have hD0 : 0<D := (div_pos (by norm_num) hr).trans_le hD
  have hc0 : 0≤C₀*S^4/(D*r) := by positivity
  change ‖omittedLineCoeffs (retainedLines U D) (streamEntryLineCoeffs m x k l)‖^2≤_
  by_cases hk : (k:ℕ)<dfix
  · by_cases hl : l≠k
    · let i : OrientedAxis dfix := ⟨k,hk⟩
      let e : Fin 2≃{j : Axis // j≠i.1} := Fintype.equivOfCardEq (by rw [card_transverse_axes]; rfl)
      let P := fun a : TorusIndex k => 1<((a (e 0):ℝ)/D)^2+((a (e 1):ℝ)/D)^2
      rw [streamEntryLineCoeffs,dif_pos hk,dif_pos hl]
      refine (norm_sq_omitted_multiplierLineCoeffs_le i (m i ⟨l,hl⟩) (transversePart k x)
        (retainedLines U D) P (fun a ha => sliceIndex_mem_retainedLines U hD0 x hx i e a ha)).trans ?_
      refine (hc k e (σ i) S r D hS (hσ i) hr hr1 hD ⟨l,hl⟩).trans ?_
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact Finset.single_le_sum (fun k _ => (hC k).le) (Finset.mem_univ k)
    · rw [streamEntryLineCoeffs,dif_pos hk,dif_neg hl,map_zero,norm_zero,zero_pow (by decide : 2≠0)]
      exact hc0
  · rw [streamEntryLineCoeffs,dif_neg hk,map_zero,norm_zero,zero_pow (by decide : 2≠0)]
    exact hc0


theorem exists_omitted_streamLineCoeffs_bound :
    ∃ C : ℝ, 0<C ∧ ∀ {dfix : ℕ} (U : Box 3) (x : Site 3) (_hx : x∈U.vertices)
      (σ : ∀ i : OrientedAxis dfix, {j : Axis // j≠i.1}→ℝ)
      (S r D : ℝ) (_hS : 1≤S) (hσ : ∀ i j,1≤σ i j ∧ σ i j≤S)
      (hr : 0<r) (_hr1 : r≤1/2) (_hD : 4/r≤D) (k l : Axis),
      let K := fun i => ballComplCutoff (T:=2*Real.pi) (fun j => zero_lt_one.trans_le (hσ i j).1) hr
      let m : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
      ‖omittedLineCoeffs (retainedLines U D) (streamLineCoeffs m x k l)‖^2≤
        C*S^4/(D*r) := by
  obtain ⟨C,hC,h⟩ := exists_omitted_streamEntryLineCoeffs_bound
  refine ⟨16*C,by positivity,?_⟩
  intro dfix U x hx σ S r D hS hσ hr hr1 hD k l
  dsimp only
  let K := fun i => ballComplCutoff (T:=2*Real.pi) (fun j => zero_lt_one.trans_le (hσ i j).1) hr
  let m : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
  let F := omittedLineCoeffs (retainedLines (dfix:=dfix) U D)
  let V := C*S^4/(D*r)
  have hD0 : 0<D := (div_pos (by norm_num) hr).trans_le hD
  have hV : 0≤V := by positivity
  have hh (a b : Axis) : ‖F (streamEntryLineCoeffs m x a b)‖^2≤V :=
    h U x hx σ S r D hS hσ hr hr1 hD a b
  have hh' (a b : Axis) : ‖F (streamEntryLineCoeffs m x a b)‖≤Real.sqrt V :=
    (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by rw [Real.sq_sqrt hV]; exact hh a b)
  change ‖F (streamLineCoeffs m x k l)‖^2≤_
  have hnorm : ‖F (streamLineCoeffs m x k l)‖≤4*Real.sqrt V := by
    rw [streamLineCoeffs,map_smul,map_sub,norm_smul,show ‖(2:ℝ)‖=2 by norm_num]
    have h₁ := norm_sub_le (F (streamEntryLineCoeffs m x l k)) (F (streamEntryLineCoeffs m x k l))
    linarith [hh' l k,hh' k l]
  have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  rw [mul_pow,Real.sq_sqrt hV] at hsq
  exact hsq.trans_eq (by dsimp [V]; ring)

/-- Omitted stream coefficients give the difference of the original and
restricted line fields, almost surely simultaneously for all plaquettes. -/
theorem ae_stationaryPlaquette_sub_restricted (m : StreamMultipliers dfix T)
    (A : Set (LineIndex dfix)) :
    ∀ᵐ ω ∂environmentLaw dfix, ∀ x k l,
      stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m i j))) ω x k l-
        lineField dfix (streamLineCoeffs m x k l-omittedLineCoeffs A (streamLineCoeffs m x k l)) ω
        = lineField dfix (omittedLineCoeffs A (streamLineCoeffs m x k l)) ω := by
  refine ae_all_iff.mpr (fun x => ae_all_iff.mpr (fun k => ae_all_iff.mpr (fun l => ?_)))
  rw [map_sub]
  filter_upwards [ae_lineField_streamLineCoeffs m x k l,
    Lp.coeFn_sub (lineField dfix (streamLineCoeffs m x k l))
      (lineField dfix (omittedLineCoeffs A (streamLineCoeffs m x k l)))] with ω h1 h2
  rw [h2,Pi.sub_apply,← h1]
  ring


/-- The maximum over the finitely many actual omitted plaquette entries,
with no assumption of independence among those entries. -/
theorem lpNorm_omitted_plaquette_max_le (m : StreamMultipliers dfix T) (U : Box 3)
    (A : Set (LineIndex dfix)) (hs : U.plaquettes.Nonempty)
    {V : NNReal} (hV : 0<V) (hcoeff : ∀ p∈U.plaquettes,
      ‖omittedLineCoeffs A (streamLineCoeffs m p.1 p.2.1 p.2.2)‖^2≤V)
    {k : ℕ} (hk : 1≤k) :
    lpNorm (fun ω => U.plaquettes.sup' hs fun p =>
      |(lineField dfix (omittedLineCoeffs A (streamLineCoeffs m p.1 p.2.1 p.2.2))) ω|)
      k (environmentLaw dfix)≤
      Real.exp 2*Real.sqrt ((V:ℝ)*(k+Real.log (2*U.plaquettes.card:ℝ)+1)) := by
  apply lpNorm_finset_sup_abs_le_log hV _ hs _ hk
  intro p hp
  let a := omittedLineCoeffs A (streamLineCoeffs m p.1 p.2.1 p.2.2)
  let h := hasSubgaussianMGF_lineField a
  refine ⟨h.integrable_exp_mul,fun t => (h.mgf_le t).trans ?_⟩
  apply Real.exp_le_exp.mpr
  have ha : ((‖a‖₊^2:NNReal):ℝ)≤V := by push_cast; exact hcoeff p hp
  gcongr

/-- The norm of the omitted response operator is bounded pointwise by the
maximum of its finitely many plaquette entries. -/
theorem norm_responseCoefficient_omitted_le (m : StreamMultipliers dfix T) (U : Box 3)
    (hU : 0<U.volume) {ν : ℝ} (hν : 1≤ν) (A : Set (LineIndex dfix))
    (hs : U.plaquettes.Nonempty) (ω : Environment dfix) :
    ‖U.responseCoefficient ν (fun x k l =>
      lineField dfix (omittedLineCoeffs A (streamLineCoeffs m x k l)) ω)‖≤
      12*(U.plaquettes.sup' hs fun p =>
      |(lineField dfix (omittedLineCoeffs A (streamLineCoeffs m p.1 p.2.1 p.2.2))) ω|) := by
  let a := fun p : Site 3 × Axis × Axis =>
    |(lineField dfix (omittedLineCoeffs A (streamLineCoeffs m p.1 p.2.1 p.2.2))) ω|
  let M := U.plaquettes.sup' hs a
  have hM : 0≤M := by
    obtain ⟨p,hp⟩ := hs
    exact (abs_nonneg _).trans (Finset.le_sup' a hp)
  have hh := U.responseCoefficient_opNorm_le hU hν (fun x k l =>
      lineField dfix (omittedLineCoeffs A (streamLineCoeffs m x k l)) ω)
      (M:=M^2) (sq_nonneg _) (fun p => by
        rw [← sq_abs]
        exact (sq_le_sq₀ (abs_nonneg _) hM).mpr (Finset.le_sup' a p.property))
  refine hh.trans_eq ?_
  change Real.sqrt (16*(3:ℝ)^2*M^2)=12*M
  rw [show 16*(3:ℝ)^2*M^2=(12*M)^2 by ring,Real.sqrt_sq (by positivity)]


theorem lpNorm_responseCoefficient_omitted_le (m : StreamMultipliers dfix T) (U : Box 3)
    (hU : 0<U.volume) {ν : ℝ} (hν : 1≤ν) (A : Set (LineIndex dfix)) (hs : U.plaquettes.Nonempty)
    {V : NNReal} (hV : 0<V) (hcoeff : ∀ p∈U.plaquettes,
      ‖omittedLineCoeffs A (streamLineCoeffs m p.1 p.2.1 p.2.2)‖^2≤V)
    {k : ℕ} (hk : 1≤k) :
    lpNorm (fun ω => ‖U.responseCoefficient ν (fun x k l =>
        lineField dfix (omittedLineCoeffs A (streamLineCoeffs m x k l)) ω)‖)
      k (environmentLaw dfix)≤
      12*Real.exp 2*Real.sqrt ((V:ℝ)*(k+Real.log (2*U.plaquettes.card:ℝ)+1)) := by
  let μ := environmentLaw dfix
  let κ := fun ω x k l => lineField dfix (omittedLineCoeffs A (streamLineCoeffs m x k l)) ω
  let X := fun (p : Site 3 × Axis × Axis) ω => κ ω p.1 p.2.1 p.2.2
  let g := fun ω => U.plaquettes.sup' hs fun p => |X p ω|
  let f := fun ω => ‖U.responseCoefficient ν (κ ω)‖
  have hg : MemLp g (k:ENNReal) μ := memLp_finset_sup_abs hs fun p _ => by
    exact_mod_cast (hasSubgaussianMGF_lineField (omittedLineCoeffs A
      (streamLineCoeffs m p.1 p.2.1 p.2.2))).memLp (k:NNReal)
  have hg0 (ω : Environment dfix) : 0≤g ω := by
    obtain ⟨p,hp⟩ := hs
    exact (abs_nonneg _).trans (Finset.le_sup' (fun p => |X p ω|) hp)
  have hfg : ∀ᵐ ω ∂μ, ‖f ω‖≤12*‖g ω‖ := Filter.Eventually.of_forall fun ω => by
    rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤f ω from norm_nonneg _),
      Real.norm_eq_abs,abs_of_nonneg (hg0 ω)]
    exact norm_responseCoefficient_omitted_le m U hU hν A hs ω
  let P := PiLp.continuousLinearEquiv 2 ℝ (fun _ : ↥U.plaquettes => ℝ)
  have hp : AEStronglyMeasurable (fun ω => U.plaquetteRestrict (κ ω)) μ := by
    have hv : AEStronglyMeasurable (fun ω (p : ↥U.plaquettes) => X p ω) μ :=
      (aemeasurable_pi_lambda _ (fun p => (Lp.aestronglyMeasurable _).aemeasurable)).aestronglyMeasurable
    exact P.symm.continuous.comp_aestronglyMeasurable hv
  have hf' : AEStronglyMeasurable (fun ω => U.responseCoefficient ν (κ ω)) μ := by
    have hh := (U.responseCoefficientCLM ν).continuous.comp_aestronglyMeasurable hp
    exact hh.congr (Filter.Eventually.of_forall fun ω => U.responseCoefficientCLM_apply hU ν (κ ω))
  have hf : MemLp f (k:ENNReal) μ := hg.of_le_mul hf'.norm hfg
  have h := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hfg (k:ENNReal)
  have hn : lpNorm f k μ≤12*lpNorm g k μ := by
    rw [← toReal_eLpNorm hf.1,← toReal_eLpNorm hg.1]
    have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.eLpNorm_ne_top) h
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by norm_num : (0:ℝ)≤12)] at ht
    exact ht
  exact hn.trans (by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (lpNorm_omitted_plaquette_max_le m U A hs hV hcoeff hk) (by norm_num))


theorem card_plaquettes_cube_le (U : Box 3) (R : ℕ) (hR : ∀ j, U.size j=R) :
    U.plaquettes.card≤9*(R+1)^3 := by
  classical
  have hv : U.vertices.card=(R+1)^3 := by
    rw [Box.vertices,Fintype.card_piFinset]
    have hc : ∀ j, (Finset.Icc (U.corner j) (U.corner j+U.size j)).card=R+1 := by
      intro j
      rw [Int.card_Icc,hR]
      omega
    simp_rw [hc]
    simp
  unfold Box.plaquettes
  refine (Finset.card_filter_le _ _).trans_eq ?_
  rw [Finset.card_product,Finset.card_product,hv]
  simp
  omega

private theorem lpNorm_congr_of_ae {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f g : Ω→ℝ} (h : f=ᵐ[μ] g) {p : ℝ≥0∞} : lpNorm f p μ=lpNorm g p μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · rw [← toReal_eLpNorm hf,← toReal_eLpNorm (hf.congr h),eLpNorm_congr_ae h]
  · rw [lpNorm_of_not_aestronglyMeasurable hf,
      lpNorm_of_not_aestronglyMeasurable (fun hg => hf (hg.congr h.symm))]

theorem lpNorm_responseCoefficient_restriction_eq (m : StreamMultipliers dfix T) (U : Box 3)
    (ν : ℝ) (A : Set (LineIndex dfix)) (k : ℝ≥0∞) :
    lpNorm (fun ω => ‖U.responseCoefficient ν
      (stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m i j))) ω) -
      U.responseCoefficient ν (fun x k l =>
        lineField dfix (streamLineCoeffs m x k l-omittedLineCoeffs A (streamLineCoeffs m x k l)) ω)‖)
      k (environmentLaw dfix) =
    lpNorm (fun ω => ‖U.responseCoefficient ν (fun x k l =>
      lineField dfix (omittedLineCoeffs A (streamLineCoeffs m x k l)) ω)‖)
      k (environmentLaw dfix) := by
  have h : (fun ω => ‖U.responseCoefficient ν
      (stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m i j))) ω) -
      U.responseCoefficient ν (fun x k l =>
        lineField dfix (streamLineCoeffs m x k l-omittedLineCoeffs A (streamLineCoeffs m x k l)) ω)‖)
      =ᵐ[environmentLaw dfix] (fun ω => ‖U.responseCoefficient ν (fun x k l =>
      lineField dfix (omittedLineCoeffs A (streamLineCoeffs m x k l)) ω)‖) := by
    filter_upwards [ae_stationaryPlaquette_sub_restricted m A] with ω hω
    change ‖U.responseCoefficientLinear ν _-U.responseCoefficientLinear ν _‖=_
    rw [← map_sub]
    have he : ((stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m i j))) ω) -
      (fun x k l => lineField dfix (streamLineCoeffs m x k l-omittedLineCoeffs A (streamLineCoeffs m x k l)) ω)) =
      (fun x k l => lineField dfix (omittedLineCoeffs A (streamLineCoeffs m x k l)) ω) := by
      funext x k l
      exact hω x k l
    exact congrArg (fun κ => ‖U.responseCoefficientLinear ν κ‖) he
  apply lpNorm_congr_of_ae h


/-- The first restriction estimate of Lemma 3.2 for the actual cell response
operator. The constant does not depend on the cube, rates or moment order. -/
theorem exists_lpNorm_responseCoefficient_restriction_le :
    ∃ C : ℝ, 0<C ∧ ∀ {dfix : ℕ} (U : Box 3) (R : ℕ) (_hR : 2≤R)
      (_hsize : ∀ j, U.size j=R) (_hs : U.plaquettes.Nonempty)
      (σ : ∀ i : OrientedAxis dfix, {j : Axis // j≠i.1}→ℝ)
      (S D ν : ℝ) (_hS : 1≤S) (hσ : ∀ i j,1≤σ i j ∧ σ i j≤S)
      (_hD : 4*R≤D) (_hν : 1≤ν) (k : ℕ) (_hk : 1≤k)
      (hr : 0<1/(R:ℝ)),
      let K := fun i => ballComplCutoff (T:=2*Real.pi) (fun j => zero_lt_one.trans_le (hσ i j).1) hr
      let m : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
      let A := retainedLines (dfix:=dfix) U D
      lpNorm (fun ω => ‖U.responseCoefficient ν
        (stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m i j))) ω) -
        U.responseCoefficient ν (fun x k l =>
          lineField dfix (streamLineCoeffs m x k l-omittedLineCoeffs A (streamLineCoeffs m x k l)) ω)‖)
        k (environmentLaw dfix)≤ C*S^2*Real.sqrt ((k+Real.log (2+R:ℝ))*R/D) := by
  obtain ⟨C,hC,h⟩ := exists_omitted_streamLineCoeffs_bound
  refine ⟨12*Real.exp 2*Real.sqrt (20*C),by positivity,?_⟩
  intro dfix U R hR hsize hs σ S D ν hS hσ hD hν k hk hr
  dsimp only
  let r : ℝ := 1/R
  let K := fun i => ballComplCutoff (T:=2*Real.pi) (fun j => zero_lt_one.trans_le (hσ i j).1) hr
  let m : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
  let A := retainedLines (dfix:=dfix) U D
  have hR0 : 0<(R:ℝ) := by exact_mod_cast (by omega : 0<R)
  have hR2 : (2:ℝ)≤R := by exact_mod_cast hR
  have hD0 : 0<D := (by positivity : 0<4*(R:ℝ)).trans_le hD
  have hr1 : r≤1/2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hR2
  have hD' : 4/r≤D := by dsimp [r]; field_simp; nlinarith
  have hU : 0<U.volume := U.volume_pos_iff.mpr (fun j => by rw [hsize]; omega)
  let V : NNReal := ⟨C*S^4/(D*r),by positivity⟩
  have hV : 0<V := by change 0<C*S^4/(D*r); positivity
  have hcoeff : ∀ p∈U.plaquettes, ‖omittedLineCoeffs A (streamLineCoeffs m p.1 p.2.1 p.2.2)‖^2≤V := by
    intro p hp
    exact h U p.1 (U.mem_plaquettes.mp hp).1 σ S r D hS hσ hr hr1 hD' p.2.1 p.2.2
  rw [lpNorm_responseCoefficient_restriction_eq]
  refine (lpNorm_responseCoefficient_omitted_le m U hU hν A hs hV hcoeff hk).trans ?_
  have hcard : (U.plaquettes.card:ℝ)≤9*(R+1:ℝ)^3 := by exact_mod_cast card_plaquettes_cube_le U R hsize
  have hcard0 : 0<(U.plaquettes.card:ℝ) := by exact_mod_cast hs.card_pos
  have hlog : Real.log (2*U.plaquettes.card:ℝ)≤ Real.log 18+3*Real.log (R+1:ℝ) := by
    calc
      _ ≤ Real.log (18*(R+1:ℝ)^3) := Real.log_le_log (by positivity) (by nlinarith)
      _ = _ := by rw [Real.log_mul (by norm_num) (by positivity),Real.log_pow]; norm_num
  have hlog18 : Real.log 18≤17 := by
    linarith [Real.log_le_sub_one_of_pos (show 0<(18:ℝ) by norm_num)]
  have hlogR : Real.log (R+1:ℝ)≤Real.log (2+R:ℝ) :=
    Real.log_le_log (by positivity) (by linarith)
  have hlogR0 : 0≤Real.log (2+R:ℝ) := Real.log_nonneg (by linarith)
  have hk1 : (1:ℝ)≤k := by exact_mod_cast hk
  have hlogk : (k:ℝ)+Real.log (2*U.plaquettes.card:ℝ)+1≤20*(k+Real.log (2+R:ℝ)) := by
    linarith
  calc
    _ ≤ 12*Real.exp 2*Real.sqrt ((V:ℝ)*(20*(k+Real.log (2+R:ℝ)))) := by gcongr
    _ = 12*Real.exp 2*Real.sqrt ((20*C)*(S^2)^2*((k+Real.log (2+R:ℝ))*R/D)) := by
      have he : (V:ℝ)*(20*(k+Real.log (2+R:ℝ))) =
          (20*C)*(S^2)^2*((k+Real.log (2+R:ℝ))*R/D) := by
        rw [show (V:ℝ)=C*S^4/(D*r) from rfl]
        dsimp [r]
        field_simp
      rw [he]
    _ = _ := by
      rw [Real.sqrt_mul (by positivity),Real.sqrt_mul (by positivity),Real.sqrt_sq (by positivity)]
      ring

end OrientedLines

open MeasureTheory Set Finset OrientedLines.Analysis
open scoped ENNReal NNReal
namespace OrientedLines
open Discrete
variable {dfix : ℕ} {T : ℝ} [Fact (0<T)]
theorem finite_retainedLines (U : Box 3) (D : ℝ) :
    (retainedLines (dfix:=dfix) U D).Finite := by
  classical
  let S (i : OrientedAxis dfix) (x : U.vertices) : Finset (TorusIndex i.1) :=
    Fintype.piFinset (fun j => Finset.Icc (x.val j.val - ⌈D⌉) (x.val j.val + ⌈D⌉))
  let A (i : OrientedAxis dfix) (x : U.vertices) : Set (LineIndex dfix) :=
    sliceIndex i '' (S i x : Set (TorusIndex i.1))
  have hfin : (⋃ i, ⋃ x, A i x).Finite :=
    Set.finite_iUnion fun i => Set.finite_iUnion fun x => (S i x).finite_toSet.image (sliceIndex i)
  refine hfin.subset ?_
  intro b hb
  obtain ⟨i,z⟩ := b
  obtain ⟨x,hx,h⟩ := hb
  refine Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨⟨x,hx⟩, ?_⟩⟩
  refine ⟨transverseEquiv i.1 z, ?_, ?_⟩
  · change transverseEquiv i.1 z ∈ S i ⟨x,hx⟩
    dsimp only [S]
    rw [Fintype.mem_piFinset]
    intro j
    rw [Finset.mem_Icc]
    have hj := abs_le.mp (h j.1 j.2)
    have hD := Int.le_ceil D
    change x j.1-⌈D⌉≤z.val j.1 ∧ z.val j.1≤x j.1+⌈D⌉
    change -D≤(z.val j.1:ℝ)-(x j.1:ℝ) ∧ (z.val j.1:ℝ)-(x j.1:ℝ)≤D at hj
    have h₁ : (x j.1:ℝ)-(⌈D⌉:ℝ)≤(z.val j.1:ℝ) := by linarith [hj.1]
    have h₂ : (z.val j.1:ℝ)≤(x j.1:ℝ)+(⌈D⌉:ℝ) := by linarith [hj.2]
    exact ⟨by exact_mod_cast h₁,by exact_mod_cast h₂⟩
  · simp [sliceIndex]

theorem ae_lineField_retained_sum (A : Set (LineIndex dfix)) (hA : A.Finite)
    (a : lp (fun _ : LineIndex dfix => ℝ) 2) :
    lineField dfix (a-omittedLineCoeffs A a) =ᵐ[environmentLaw dfix]
      fun ω => ∑ b ∈ hA.toFinset, a b * lineVar b ω := by
  classical
  let c := a-omittedLineCoeffs A a
  have hc (b : LineIndex dfix) : c b = if b∈A then a b else 0 := by
    simp only [c,lp.coeFn_sub,Pi.sub_apply,omittedLineCoeffs_apply]
    by_cases h : b∈A <;> simp [h]
  have hsum : lineField dfix c = ∑ b ∈ hA.toFinset, c b • lineLp b :=
    (hasSum_lineField c).unique (hasSum_sum_of_ne_finset_zero (fun b hb => by
      have h : b∉A := fun h => hb (hA.mem_toFinset.mpr h)
      rw [hc,if_neg h,zero_smul]))
  rw [hsum]
  filter_upwards [coeFn_sum_smul_lineLp (fun b => c b) hA.toFinset] with ω hω
  rw [hω]
  apply Finset.sum_congr rfl
  intro b hb
  rw [hc,if_pos (hA.mem_toFinset.mp hb)]

theorem ae_stationaryPlaquette_restricted_sum (m : StreamMultipliers dfix T)
    (U : Box 3) (D : ℝ) :
    ∀ᵐ ω ∂environmentLaw dfix, ∀ x k l,
      lineField dfix (streamLineCoeffs m x k l-
        omittedLineCoeffs (retainedLines U D) (streamLineCoeffs m x k l)) ω =
      ∑ b ∈ (finite_retainedLines U D).toFinset, streamLineCoeffs m x k l b * lineVar b ω := by
  refine ae_all_iff.mpr (fun x => ae_all_iff.mpr (fun k => ae_all_iff.mpr (fun l => ?_)))
  exact ae_lineField_retained_sum _ _ _

end OrientedLines

open MeasureTheory ProbabilityTheory Set Finset OrientedLines.Analysis
open scoped ENNReal NNReal
namespace OrientedLines
variable {dfix : ℕ} {J : Type*}
theorem iIndepFun_retained_lineTuples (S : J → Finset (LineIndex dfix))
    (hS : Pairwise fun i j => Disjoint (S i) (S j)) :
    iIndepFun (fun j (ω : Environment dfix) (b : S j) => lineVar b.val ω)
      (environmentLaw dfix) := by
  classical
  let μ := environmentLaw dfix
  let I := Σ j, ↥(S j)
  let e : I → LineIndex dfix := fun b => b.2.val
  have he : Function.Injective e := by
    rintro ⟨i,b⟩ ⟨j,c⟩ h
    by_cases hij : i=j
    · subst j
      congr
      exact Subtype.ext h
    · exact False.elim (Finset.disjoint_left.mp (hS hij) b.property
        (show b.val∈S j by rw [show b.val=c.val from h]; exact c.property))
  let F : Environment dfix → I → ℝ := fun ω b => lineVar (e b) ω
  let Q : (j : J) → S j → Measure ℝ := fun j b => μ.map (lineVar b.val)
  have hQ : ∀ j b, IsProbabilityMeasure (Q j b) :=
    fun j b => Measure.isProbabilityMeasure_map (measurable_lineVar b.val).aemeasurable
  let := hQ
  have hF : Measurable F := measurable_pi_lambda _ fun b => measurable_lineVar _
  have hmap : μ.map F = Measure.infinitePi fun b : I => Q b.1 b.2 :=
    ((iIndepFun_lineVar dfix).precomp he).map_fun_eq_infinitePi_map fun b => measurable_lineVar _
  let C := MeasurableEquiv.piCurry (fun (j : J) (_ : S j) => ℝ)
  let G : Environment dfix → (j : J) → S j → ℝ :=
    fun ω j b => lineVar b.val ω
  have hC : (C ∘ F)=G := rfl
  have hmapG : μ.map G=Measure.infinitePi (fun j => Measure.infinitePi (Q j)) := by
    rw [← hC,← Measure.map_map C.measurable hF,hmap]
    exact Measure.infinitePi_map_piCurry Q
  have hmarg j : μ.map (fun ω => G ω j)=Measure.infinitePi (Q j) := by
    change μ.map ((fun v => v j) ∘ G)=_
    rw [← Measure.map_map (measurable_pi_apply j) (hC ▸ C.measurable.comp hF),hmapG]
    exact Measure.infinitePi_map_eval _ _
  have hm (j : J) : Measurable (fun (ω : Environment dfix) (b : S j) => lineVar b.val ω) :=
    measurable_pi_lambda _ fun b => measurable_lineVar b.val
  exact (iIndepFun_iff_map_fun_eq_infinitePi_map hm).mpr (by
    change μ.map G=_
    rw [hmapG]
    congr 1
    funext j
    exact (hmarg j).symm)
end OrientedLines
