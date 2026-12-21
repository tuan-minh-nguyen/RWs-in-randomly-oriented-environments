module

public import OrientedLines.Model.ShiftedDrift
public import OrientedLines.Model.CutoffMoments
public import OrientedLines.Model.LineRestriction
public import OrientedLines.Analysis.LowDriftTail

/-! # Restriction of the low-frequency drift to nearby lines -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}

noncomputable def lowDriftLineCoeffs
    {σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ}
    (K : ∀ i,Cutoff (σ i) (2*Real.pi)) (x : Site 3) (j : Axis) :
    lp (fun _ : LineIndex dfix=>ℝ) 2 :=
  if hj : j.val<dfix then
    let i : OrientedAxis dfix := ⟨j,hj⟩
    multiplierLineCoeffs i (charMul (transversePart j x)
      (torusCharLp (T:=2*Real.pi) (0 : TorusIndex j)-indicatorLp (K i)))
  else 0

theorem ae_lowDriftLineCoeffs
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    (K : ∀ i,Cutoff (σ i) (2*Real.pi)) (x : Site 3) (j : Axis) :
    (fun ω=>cutoffLowDrift σ K (translate x ω) j)=ᵐ[environmentLaw dfix]
      ⇑(lineField dfix (lowDriftLineCoeffs K x j)) := by
  by_cases hj : j.val<dfix
  · let i : OrientedAxis dfix := ⟨j,hj⟩
    let m := torusCharLp (T:=2*Real.pi) (0 : TorusIndex j)-indicatorLp (K i)
    have h := coeFn_transLp x (realPartLp (lowFreqDrift i (K i)))
    rw [← realPartLp_translate,lowFreqDrift,translateLpC_multiplierField,
      ← lineField_multiplierLineCoeffs] at h
    simpa only [lowDriftLineCoeffs,dif_pos hj,cutoffLowDrift,lowFreqDrift,i] using h.symm
  · simp only [lowDriftLineCoeffs,dif_neg hj,map_zero,cutoffLowDrift]
    exact (Lp.coeFn_zero ℝ 2 (environmentLaw dfix)).symm

/-- The omitted coefficients have squared norm at most C r/D. -/
theorem exists_omitted_lowDriftLineCoeffs_bound :
    ∃ C>0, ∀ {dfix : ℕ} (U : Box 3) (x : Site 3) (_hx : x∈U.vertices)
      (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
      (hσ : ∀ i j,0<σ i j) (r D : ℝ) (hr : 0<r) (_hr1 : r≤1/2) (_hD : 4/r≤D)
      (j : Axis),
      let K := fun i=>ballComplCutoff (T:=2*Real.pi) (hσ i) hr
      ‖omittedLineCoeffs (retainedLines U D) (lowDriftLineCoeffs K x j)‖^2≤C*r/D := by
  classical
  choose C hC hc using fun j : Axis=>exists_lowIndicator_coeff_tail_bound (ι:={k : Axis // k≠j})
  let C₀ := ∑ j : Axis,C j
  have hC₀ : 0<C₀ := sum_pos (fun j _=>hC j) ⟨0,mem_univ _⟩
  refine ⟨C₀,hC₀,?_⟩
  intro dfix U x hx σ hσ r D hr hr1 hD j
  dsimp only
  let K := fun i=>ballComplCutoff (T:=2*Real.pi) (hσ i) hr
  have hD0 : 0<D := (div_pos (by norm_num) hr).trans_le hD
  by_cases hj : j.val<dfix
  · let i : OrientedAxis dfix := ⟨j,hj⟩
    let e : Fin 2≃{k : Axis // k≠j} := Fintype.equivOfCardEq (by rw [card_transverse_axes];rfl)
    let P := fun a : TorusIndex j=>1<((a (e 0):ℝ)/D)^2+((a (e 1):ℝ)/D)^2
    rw [lowDriftLineCoeffs,dif_pos hj]
    refine (norm_sq_omitted_multiplierLineCoeffs_le i
      (torusCharLp (T:=2*Real.pi) (0 : TorusIndex j)-indicatorLp (K i))
      (transversePart j x) (retainedLines U D) P
      (fun a ha=>sliceIndex_mem_retainedLines U hD0 x hx i e a ha)).trans ?_
    refine (hc j e (σ i) (hσ i) r D hr hr1 hD).trans ?_
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (single_le_sum (fun j _=>(hC j).le) (mem_univ j)) hr.le) hD0.le
  · rw [lowDriftLineCoeffs,dif_neg hj,map_zero,norm_zero,zero_pow (by decide : 2≠0)]
    exact div_nonneg (mul_nonneg hC₀.le hr.le) hD0.le

/-- Finite-sum version of the truncated drift, defined for every environment. -/
noncomputable def restrictedLowDrift (U : Box 3) (D : ℝ)
    {σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ}
    (K : ∀ i,Cutoff (σ i) (2*Real.pi)) (ω : Environment dfix) (x : Site 3) (j : Axis) : ℝ :=
  ∑ b ∈ (finite_retainedLines U D).toFinset, lowDriftLineCoeffs K x j b*lineVar b ω

theorem measurable_restrictedLowDrift (U : Box 3) (D : ℝ)
    {σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ}
    (K : ∀ i,Cutoff (σ i) (2*Real.pi)) (x : Site 3) (j : Axis) :
    Measurable (fun ω=>restrictedLowDrift U D K ω x j) :=
  Finset.measurable_sum _ fun b _=>measurable_const.mul (measurable_lineVar b)

theorem ae_lowDrift_sub_restricted (U : Box 3) (D : ℝ)
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    (K : ∀ i,Cutoff (σ i) (2*Real.pi)) (x : Site 3) (j : Axis) :
    (fun ω=>cutoffLowDrift σ K (translate x ω) j-restrictedLowDrift U D K ω x j)
      =ᵐ[environmentLaw dfix] ⇑(lineField dfix (omittedLineCoeffs (retainedLines U D)
        (lowDriftLineCoeffs K x j))) := by
  let a := lowDriftLineCoeffs K x j
  let A := retainedLines (dfix:=dfix) U D
  let b := omittedLineCoeffs A a
  filter_upwards [ae_lowDriftLineCoeffs σ K x j,ae_lineField_retained_sum A (finite_retainedLines U D) a,
    Lp.coeFn_sub (lineField dfix a) (lineField dfix b)] with ω h1 h2 h3
  change cutoffLowDrift σ K (translate x ω) j-restrictedLowDrift U D K ω x j=_
  rw [h1,restrictedLowDrift,←h2,map_sub, h3,Pi.sub_apply]
  ring

noncomputable def cellLowDriftErrorMax (U : Box 3) (D : ℝ)
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    (K : ∀ i,Cutoff (σ i) (2*Real.pi)) (ω : Environment dfix) : ℝ :=
  (U.vertices ×ˢ (Finset.univ : Finset Axis)).sup'
    (U.vertices_nonempty.product Finset.univ_nonempty) (fun p=>
      |cutoffLowDrift σ K (translate p.1 ω) p.2-restrictedLowDrift U D K ω p.1 p.2|)

theorem abs_lowDrift_error_le_max (U : Box 3) (D : ℝ)
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    (K : ∀ i,Cutoff (σ i) (2*Real.pi)) (ω : Environment dfix)
    (x : Site 3) (hx : x∈U.vertices) (j : Axis) :
    |cutoffLowDrift σ K (translate x ω) j-restrictedLowDrift U D K ω x j|≤
      cellLowDriftErrorMax U D σ K ω := by
  unfold cellLowDriftErrorMax
  have hp : (x,j)∈U.vertices ×ˢ (Finset.univ : Finset Axis) := by simp [hx]
  exact Finset.le_sup' (fun p : Site 3×Axis =>
    |cutoffLowDrift σ K (translate p.1 ω) p.2-restrictedLowDrift U D K ω p.1 p.2|)
    hp

theorem cellLowDriftErrorMax_nonneg (U : Box 3) (D : ℝ)
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    (K : ∀ i,Cutoff (σ i) (2*Real.pi)) (ω : Environment dfix) :
    0≤cellLowDriftErrorMax U D σ K ω := by
  obtain ⟨x,hx⟩ := U.vertices_nonempty
  exact (abs_nonneg _).trans (abs_lowDrift_error_le_max U D σ K ω x hx 0)

/-- Fourth moments (and all positive integral moments) of the maximum
restriction error on a cube. -/
theorem exists_lowDrift_error_moment :
    ∃ C>0, ∀ {dfix : ℕ} (U : Box 3) (R : ℕ) (_hR : 2≤R) (_hs : ∀ j,U.size j=R)
      (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
      (hσ : ∀ i j,0<σ i j) (D : ℝ) (_hD : 4*(R:ℝ)≤D)
      (k : ℕ) (_hk : 1≤k) (hr : 0<1/(R:ℝ)),
      let K := fun i=>ballComplCutoff (T:=2*Real.pi) (hσ i) hr
      let M := cellLowDriftErrorMax U D σ K
      MemLp M k (environmentLaw dfix) ∧
        lpNorm M k (environmentLaw dfix)≤C*Real.sqrt ((k+Real.log (2+R:ℝ))/((R:ℝ)*D)) := by
  obtain ⟨C,hC,h⟩ := exists_omitted_lowDriftLineCoeffs_bound
  refine ⟨Real.exp 2*Real.sqrt (10*C),by positivity,?_⟩
  intro dfix U R hR hs σ hσ D hD k hk hr
  dsimp only
  let μ := environmentLaw dfix
  let r : ℝ := 1/R
  let K := fun i=>ballComplCutoff (T:=2*Real.pi) (hσ i) hr
  let s := U.vertices ×ˢ (Finset.univ : Finset Axis)
  have hn : s.Nonempty := U.vertices_nonempty.product Finset.univ_nonempty
  have hRr : (2:ℝ)≤R := by exact_mod_cast hR
  have hD0 : 0<D := by linarith
  have hr1 : r≤1/2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hRr
  have hD' : 4/r≤D := by dsimp [r]; field_simp; linarith
  let V : NNReal := ⟨C*r/D,by positivity⟩
  have hV : 0<V := by change 0<C*r/D; positivity
  let X := fun (p : Site 3 × Axis)=>⇑(lineField dfix
    (omittedLineCoeffs (retainedLines U D) (lowDriftLineCoeffs K p.1 p.2)))
  have hcoeff : ∀ p∈s, ‖omittedLineCoeffs (retainedLines U D) (lowDriftLineCoeffs K p.1 p.2)‖^2≤V := by
    intro p hp
    exact h U p.1 (mem_product.mp hp).1 σ hσ r D hr hr1 hD' p.2
  let G := fun ω=>s.sup' hn (fun p=>|X p ω|)
  have hG : MemLp G k μ := memLp_finset_sup_abs hn fun p _=>by
    exact_mod_cast (hasSubgaussianMGF_lineField (omittedLineCoeffs (retainedLines U D)
      (lowDriftLineCoeffs K p.1 p.2))).memLp (k:NNReal)
  have he : cellLowDriftErrorMax U D σ K=ᵐ[μ] G := by
    filter_upwards [ae_all_iff.mpr (fun x=>ae_all_iff.mpr (fun j=>ae_lowDrift_sub_restricted U D σ K x j))] with ω hω
    unfold cellLowDriftErrorMax G
    exact congrArg (fun f=>s.sup' hn f) (funext fun p=>congrArg abs (hω p.1 p.2))
  have hM : MemLp (cellLowDriftErrorMax U D σ K) k μ := (memLp_congr_ae he).mpr hG
  refine ⟨hM,?_⟩
  rw [lpNorm_congr_ae_line he hG]
  have hb : lpNorm G k μ≤Real.exp 2*Real.sqrt ((V:ℝ)*(k+Real.log (2*s.card:ℝ)+1)) := by
    apply lpNorm_finset_sup_abs_le_log hV _ hn _ hk
    intro p hp
    let a := omittedLineCoeffs (retainedLines U D) (lowDriftLineCoeffs K p.1 p.2)
    let ha := hasSubgaussianMGF_lineField a
    refine ⟨ha.integrable_exp_mul,fun t=>(ha.mgf_le t).trans ?_⟩
    apply Real.exp_le_exp.mpr
    have hnorm : ((‖a‖₊^2:NNReal):ℝ)≤V := by push_cast; exact hcoeff p hp
    gcongr
  have hv : U.vertices.card=(R+1)^3 := by
    rw [Box.vertices,Fintype.card_piFinset]
    have hc : ∀ j, (Finset.Icc (U.corner j) (U.corner j+U.size j)).card=R+1 := by
      intro j; rw [Int.card_Icc,hs]; omega
    simp_rw [hc]
    simp
  have hcard : (s.card:ℝ)=3*(R+1:ℝ)^3 := by
    simp only [s,card_product,card_univ,Fintype.card_fin,hv]
    push_cast; ring
  have hlog : Real.log (2*s.card:ℝ)≤5+3*Real.log (2+R:ℝ) := by
    rw [hcard,show 2*(3*(R+1:ℝ)^3)=6*(R+1:ℝ)^3 by ring,
      Real.log_mul (by norm_num) (by positivity),Real.log_pow]
    have h₁ := Real.log_le_sub_one_of_pos (show 0<(6:ℝ) by norm_num)
    have h₂ := Real.log_le_log (show 0<(R+1:ℝ) by positivity) (show (R+1:ℝ)≤2+R by linarith)
    norm_num at h₁ ⊢
    linarith
  have hk1 : (1:ℝ)≤k := by exact_mod_cast hk
  have hlog0 : 0≤Real.log (2+R:ℝ) := Real.log_nonneg (by linarith)
  refine hb.trans ?_
  calc
    _ ≤ Real.exp 2*Real.sqrt ((V:ℝ)*(10*(k+Real.log (2+R:ℝ)))) := by gcongr; linarith
    _ = _ := by
      rw [show (V:ℝ)*(10*(k+Real.log (2+R:ℝ)))=10*C*((k+Real.log (2+R:ℝ))/((R:ℝ)*D)) by
        change (C*r/D)*(10*(k+Real.log (2+R:ℝ)))=_
        dsimp [r]; field_simp,Real.sqrt_mul (by positivity)]
      ring

end OrientedLines
