module

public import OrientedLines.Model.LineRestriction
public import OrientedLines.Discrete.TrialMoments

/-! # Anisotropic cutoff moments

We prove the variance and normalized trial estimates of Section 3.1 for
the actual line coefficient arrays, including arbitrary deterministic restrictions.
-/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset OrientedLines.Analysis
open scoped ENNReal NNReal
namespace OrientedLines
namespace Analysis
variable {ι : Type*} [Fintype ι] {σ : ι → ℝ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

/-- The full cutoff, rather than just a frequency band, satisfies the anisotropic bound. -/
theorem norm_sq_ballComplCutLp_anisotropic_le (hι : Fintype.card ι=2)
    (hσ : ∀ j, 0<σ j) {r : ℝ} (hr : 0<r) (hr5 : r≤5) (j : ι) :
    ‖cutLp (ballComplCutoff (T:=2*Real.pi) hσ hr) j‖^2 ≤
      (σ j/(8*Real.pi*Real.sqrt (∏ k,σ k)))*Real.pi^2*Real.log (5/r) := by
  rw [norm_sq_cutLp_integral]
  apply integral_cutMul_band_le hι hσ hr hr5 j (ballComplCutoff hσ hr).measurableSet'
  intro θ hθ
  exact ⟨by rw [ballComplCutoff_set] at hθ; exact hθ,
    by norm_num; exact torus_sum_norm_sq_le_25 hι θ⟩
end Analysis

variable {dfix : ℕ}

/-- The square-root moment growth in (signmom), for every line coefficient array. -/
theorem lpNorm_lineField_le (a : lp (fun _ : LineIndex dfix => ℝ) 2)
    {k : ℕ} (hk : 1≤k) :
    lpNorm (lineField dfix a : Environment dfix → ℝ) k (environmentLaw dfix) ≤
      Real.exp 2 * Real.sqrt (k:ℝ)*‖a‖ := by
  by_cases ha : a=0
  · subst a
    simp only [map_zero,norm_zero,mul_zero]
    rw [← toReal_eLpNorm (Lp.aestronglyMeasurable _),eLpNorm_congr_ae (Lp.coeFn_zero ℝ 2 (environmentLaw dfix))]
    simp
  let X : Unit → Environment dfix → ℝ := fun _ => lineField dfix a
  have hpos : (0:NNReal)<‖a‖₊^2 := pow_pos (by simpa [pos_iff_ne_zero,nnnorm_eq_zero] using ha) _
  have h := lpNorm_finset_sup_abs_le_of_log_le (X:=X) hpos
    ({()} : Finset Unit) (by simp)
    (fun _ _ => hasSubgaussianMGF_lineField a) hk
    (by
      simp only [Finset.card_singleton,Nat.cast_one,mul_one]
      have hkR : (1:ℝ)≤k := by exact_mod_cast hk
      linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)])
  have hm := (hasSubgaussianMGF_lineField a).memLp (k:NNReal)
  simp only [Finset.sup'_singleton,X] at h
  rw [show (fun ω => |(lineField dfix a : Environment dfix → ℝ) ω|)=
      |(lineField dfix a : Environment dfix → ℝ)| from rfl,
    lpNorm_abs hm.aestronglyMeasurable] at h
  push_cast at h
  refine h.trans_eq ?_
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (norm_nonneg _)]
  ring

theorem lpNorm_congr_ae_line {f g : Environment dfix → ℝ} {r : ℝ≥0∞}
    (h : f =ᵐ[environmentLaw dfix] g) (hg : MemLp g r (environmentLaw dfix)) :
    lpNorm f r (environmentLaw dfix)=lpNorm g r (environmentLaw dfix) := by
  rw [← toReal_eLpNorm (hg.aestronglyMeasurable.congr h.symm),
    ← toReal_eLpNorm hg.aestronglyMeasurable,eLpNorm_congr_ae h]

/-- Retaining any deterministic subset of the coefficients decreases their squared norm. -/
theorem norm_retainedLineCoeffs_le (A : Set (LineIndex dfix))
    (a : lp (fun _ : LineIndex dfix => ℝ) 2) :
    ‖a-omittedLineCoeffs A a‖≤‖a‖ := by
  classical
  apply lp.norm_mono (by norm_num : (2:ℝ≥0∞)≠0)
  intro b
  rw [lp.coeFn_sub,Pi.sub_apply,omittedLineCoeffs_apply]
  by_cases hb : b∈A <;> simp [hb,Set.indicator,Set.mem_compl_iff]

open Discrete

/-- The normalized cell-energy moment in (rough) from the anisotropic variance bound
on individual plaquettes. The coefficient arrays may also have been restricted. -/
theorem lpNorm_normalized_coarseForm_le (U : Box 3) (hsize : ∀ j, 0<U.size j)
    {ν S C : ℝ} (hν : 1≤ν) (hS : ν≤S) (hC : 0≤C)
    (a : Axis→ℝ) (ha : ∀ j, ν≤a j ∧ a j≤S)
    (b : Site 3 → Axis → Axis → lp (fun _ : LineIndex dfix => ℝ) 2)
    (hvar : ∀ x i j, ‖b x i j‖^2≤C*S*min (a i) (a j))
    (k : ℕ) (hk : 1≤k) (p q : Axis → ℝ) :
    let κ := fun (ω : Environment dfix) x i j => lineField dfix (b x i j) ω
    let p' := fun j => p j/Real.sqrt (a j)
    let q' := fun j => Real.sqrt (a j)*q j
    MemLp (fun ω => U.coarseForm (fun _ _ => ν) (κ ω) p' q') k (environmentLaw dfix) ∧
    lpNorm (fun ω => U.coarseForm (fun _ _ => ν) (κ ω) p' q') k (environmentLaw dfix) ≤
      (2+2304*(Real.exp 2)^2*C)*(k:ℝ)*S*((∑ j,p j^2)+(∑ j,q j^2)) := by
  dsimp only
  let κ := fun (ω : Environment dfix) x i j => lineField dfix (b x i j) ω
  let p' := fun j => p j/Real.sqrt (a j)
  let q' := fun j => Real.sqrt (a j)*q j
  let M := Real.exp 2*Real.sqrt ((2*k:ℕ):ℝ)*Real.sqrt (C*S)
  have hν0 : 0<ν := by linarith
  have hS1 : 1≤S := hν.trans hS
  have hS0 : 0≤S := by linarith
  have ha0 j : 0<a j := hν0.trans_le (ha j).1
  have hM : 0≤M := by dsimp [M]; positivity
  have hm x i j : MemLp (fun ω => κ ω x i j) ((2*k:ℕ):ℝ≥0∞) (environmentLaw dfix) := by
    simpa [κ] using (hasSubgaussianMGF_lineField (b x i j)).memLp ((2*k:ℕ):NNReal)
  have hK x i j l (hl : l=i ∨ l=j) :
      |p' l| *lpNorm (fun ω => κ ω x i j) ((2*k:ℕ):ℝ≥0∞) (environmentLaw dfix) ≤ |p l| *M := by
    have hmin : min (a i) (a j)≤a l := by rcases hl with rfl|rfl; exact min_le_left ..; exact min_le_right ..
    have hsq : ‖b x i j‖^2≤C*S*a l := (hvar x i j).trans (mul_le_mul_of_nonneg_left hmin (by positivity))
    have hn : ‖b x i j‖≤Real.sqrt (C*S)*Real.sqrt (a l) := by
      rw [← Real.sqrt_mul (by positivity : 0≤C*S)]
      exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by rw [Real.sq_sqrt (mul_nonneg (mul_nonneg hC hS0) (ha0 l).le)]; exact hsq)
    have hL := lpNorm_lineField_le (b x i j) (k:=2*k) (by omega)
    change lpNorm (fun ω => κ ω x i j) ((2*k:ℕ):ℝ≥0∞) (environmentLaw dfix) ≤ _ at hL
    calc
      _ ≤ |p' l| *(Real.exp 2*Real.sqrt ((2*k:ℕ):ℝ)*‖b x i j‖) := by gcongr
      _ ≤ |p' l| *(Real.exp 2*Real.sqrt ((2*k:ℕ):ℝ)*(Real.sqrt (C*S)*Real.sqrt (a l))) := by gcongr
      _ = _ := by
        dsimp [p',M]
        rw [abs_div,abs_of_pos (Real.sqrt_pos.2 (ha0 l))]
        field_simp [ne_of_gt (Real.sqrt_pos.2 (ha0 l))]
  have hh := U.lpNorm_coarseForm_weighted_le k hk hsize hν0
    (κ:=κ) (fun x i j => (Lp.stronglyMeasurable _).measurable) hm hM p' p q' hK
  refine ⟨hh.1,hh.2.trans ?_⟩
  have hp : ν*(∑ j,p' j^2)≤∑ j,p j^2 := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    dsimp [p']
    rw [div_pow,Real.sq_sqrt (ha0 j).le]
    calc
      _ = (ν/a j)*p j^2 := by ring
      _ ≤ 1*p j^2 := mul_le_mul_of_nonneg_right (div_le_one (ha0 j) |>.2 (ha j).1) (sq_nonneg _)
      _ = _ := one_mul _
  have hq : 2*ν⁻¹*(∑ j,q' j^2)≤2*S*(∑ j,q j^2) := by
    rw [Finset.mul_sum,Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j _
    dsimp [q']
    rw [mul_pow,Real.sq_sqrt (ha0 j).le]
    have hInv : ν⁻¹≤1 := inv_le_one_of_one_le₀ hν
    calc
      _ ≤ 2*1*(a j*q j^2) := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hInv (by norm_num)) (mul_nonneg (ha0 j).le (sq_nonneg _))
      _ ≤ 2*1*(S*q j^2) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (ha j).2 (sq_nonneg _)) (by norm_num)
      _ = _ := by ring
  have hA : (∑ j,|p j|)^2≤3*(∑ j,p j^2) := by
    simp only [Fin.sum_univ_three]
    nlinarith [sq_nonneg (|p 0|-|p 1|),sq_nonneg (|p 0|-|p 2|),sq_nonneg (|p 1|-|p 2|),
      sq_abs (p 0),sq_abs (p 1),sq_abs (p 2)]
  have hMsq : M^2=(Real.exp 2)^2*(2*(k:ℝ))*(C*S) := by
    dsimp [M]
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity)]
    push_cast
    ring
  have hB : 6*ν⁻¹*(8*(∑ j,|p j|)*M)^2≤2304*(Real.exp 2)^2*C*(k:ℝ)*S*(∑ j,p j^2) := by
    rw [mul_pow,mul_pow,hMsq]
    calc
      _ ≤ 6*1*(8^2*(3*(∑ j,p j^2))*((Real.exp 2)^2*(2*(k:ℝ))*(C*S))) := by
        gcongr
        exact inv_le_one_of_one_le₀ hν
      _ = _ := by ring
  have hkR : (1:ℝ)≤k := by exact_mod_cast hk
  have hP : 0≤∑ j,p j^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hQ : 0≤∑ j,q j^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hks : 1≤(k:ℝ)*S := by nlinarith
  have hqp : 2*S*(∑ j,q j^2)≤2*(k:ℝ)*S*(∑ j,q j^2) := by gcongr; linarith
  have hpp : (∑ j,p j^2)≤(k:ℝ)*S*(∑ j,p j^2) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hks hP
  calc
    _ ≤ (∑ j,p j^2)+2*S*(∑ j,q j^2)+2304*(Real.exp 2)^2*C*(k:ℝ)*S*(∑ j,p j^2) := by linarith only [hp,hq,hB]
    _ ≤ (2+2304*(Real.exp 2)^2*C)*(k:ℝ)*S*((∑ j,p j^2)+(∑ j,q j^2)) := by
      nlinarith only [hqp,hpp,mul_nonneg hQ (show 0≤2304*(Real.exp 2)^2*C*(k:ℝ)*S by positivity),
        mul_nonneg hP (show 0≤(k:ℝ)*S by positivity)]
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

private theorem prod_line_transverse_two (S ν : ℝ) (i : OrientedAxis 2) :
    (∏ j : {j : Axis // j ≠ i.1}, if (j.1 : ℕ) < 2 then S else ν)=S*ν := by
  classical
  have he : (i.1 : Axis)=0 ∨ (i.1 : Axis)=1 := by
    have hi := i.2
    have hh : i.1.val=0 ∨ i.1.val=1 := by omega
    exact hh.imp (fun h => Fin.ext h) (fun h => Fin.ext h)
  rw [show (Finset.univ : Finset {j : Axis // j ≠ i.1}) =
      (Finset.univ : Finset Axis).subtype (fun j => j ≠ i.1) by ext j; simp,
    Finset.prod_subtype_eq_prod_filter (fun j : Axis => if j.val < 2 then S else ν),
    Finset.prod_filter, Fin.prod_univ_three]
  rcases he with h|h <;> simp [h]

private theorem prod_line_transverse_three (S ν : ℝ) (i : OrientedAxis 3) :
    (∏ j : {j : Axis // j ≠ i.1}, if (j.1 : ℕ) < 3 then S else ν)=S^2 := by
  simp only [Fin.isLt,if_true,Finset.prod_const,Finset.card_univ,card_transverse_axes]

/-- The variance estimate of Section 3.1 for the coefficients of the actual full cutoff.
The logarithmic upper scale bound is stated using the outer radius five of the torus. -/
theorem norm_sq_cutoff_streamLineCoeffs_anisotropic_le
    {dfix : ℕ} (hd : dfix=2 ∨ dfix=3) {S ν H r : ℝ}
    (hν : 1≤ν) (hS : ν≤S) (hH : 0≤H) (hr : 0<r) (hr1 : r≤1)
    (hRange : if dfix=2 then Real.log (5/r)≤H*Real.sqrt ν*S*Real.sqrt S
      else Real.log (5/r)≤H*S^2) (x : Site 3) (k l : Axis) :
    let a := fun j : Axis => if j.val<dfix then S else ν
    let K := fun i : OrientedAxis dfix => ballComplCutoff (T:=2*Real.pi)
      (σ:=fun j : {j : Axis // j≠i.1} => a j.val)
      (fun j => by change 0 < (if j.val.val<dfix then S else ν); split <;> linarith) hr
    let m : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
    ‖streamLineCoeffs m x k l‖^2 ≤ 2*Real.pi*H*S*min (a k) (a l) := by
  dsimp only
  let a := fun j : Axis => if j.val<dfix then S else ν
  let σ := fun (i : OrientedAxis dfix) (j : {j : Axis // j≠i.1}) => a j.val
  have hσ (i : OrientedAxis dfix) (j : {j : Axis // j≠i.1}) : 0<σ i j := by dsimp [σ,a]; split <;> linarith
  let K := fun i => ballComplCutoff (T:=2*Real.pi) (hσ i) hr
  let m : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
  have hν0 : 0<ν := by linarith
  have hS0 : 0<S := by linarith
  have ha (j : Axis) : 0<a j := by dsimp [a]; split <;> linarith
  let V (i j : Axis) := Real.pi*H*S*min (a i) (a j)/8
  have hV i j : 0≤V i j := by dsimp [V]; positivity
  have hmult (i : OrientedAxis dfix) (j : {j : Axis // j≠i.1}) : ‖m i j‖^2≤V i.1 j.1 := by
    have h := norm_sq_ballComplCutLp_anisotropic_le (card_transverse_axes i.1) (hσ i) hr (by linarith : r≤5) j
    change ‖m i j‖^2≤_ at h
    have hi : a i.1 = S := if_pos i.2
    have hj : a j.1≤S := by dsimp [a]; split <;> linarith
    dsimp [V]
    rw [hi,min_eq_right hj]
    have hw : σ i j=a j.1 := rfl
    rw [hw] at h
    refine h.trans ?_
    have hprod : (∏ j,σ i j) = if dfix=2 then S*ν else S^2 := by
      rcases hd with h2|h3
      · subst dfix; simpa [σ,a] using prod_line_transverse_two S ν i
      · subst dfix; simpa [σ,a] using prod_line_transverse_three S ν i
    rw [hprod]
    have hlog : Real.log (5/r)≤H*S*Real.sqrt (if dfix=2 then S*ν else S^2) := by
      by_cases h2 : dfix=2
      · rw [if_pos h2] at hRange ⊢
        rw [Real.sqrt_mul hS0.le]
        convert hRange using 1; ring
      · rw [if_neg h2] at hRange ⊢
        rw [Real.sqrt_sq hS0.le]
        convert hRange using 1; ring
    have hP : 0<Real.sqrt (if dfix=2 then S*ν else S^2) := by
      apply Real.sqrt_pos.2
      split <;> positivity
    have hmul := mul_le_mul_of_nonneg_left hlog (show 0≤a j.1/(8*Real.pi*Real.sqrt (if dfix=2 then S*ν else S^2))*Real.pi^2 by positivity)
    refine hmul.trans_eq ?_
    field_simp
  have he (i j : Axis) : ‖streamEntryLineCoeffs m x i j‖≤Real.sqrt (V i j) := by
    unfold streamEntryLineCoeffs
    split_ifs with hi hj
    · rw [norm_multiplierLineCoeffs,← translateLpC_multiplierField]
      apply (norm_realPartLp_le _).trans
      rw [(translateLpC x).norm_map,norm_multiplierField_eq]
      exact (sq_le_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _)).mp (by rw [Real.sq_sqrt (hV i j)]; exact hmult ⟨i,hi⟩ ⟨j,hj⟩)
    · simp
    · simp
  have hv : V l k=V k l := by simp [V,min_comm]
  have hn : ‖streamLineCoeffs m x k l‖≤4*Real.sqrt (V k l) := by
    rw [streamLineCoeffs,norm_smul,show ‖(2:ℝ)‖=2 by norm_num]
    have hh := he l k
    rw [hv] at hh
    linarith [norm_sub_le (streamEntryLineCoeffs m x l k) (streamEntryLineCoeffs m x k l),he k l]
  have hh := pow_le_pow_left₀ (norm_nonneg _) hn 2
  rw [mul_pow,Real.sq_sqrt (hV k l)] at hh
  change ‖streamLineCoeffs m x k l‖^2≤_
  dsimp [V] at hh
  linarith only [hh]

/-- The first bound of (rough) for the full cutoff and all deterministic restrictions
of the actual line coefficient arrays, with the normalization of (delta). -/
theorem lpNorm_cutoff_normalized_coarseForm_le (U : Box 3) (hsize : ∀ j, 0<U.size j)
    {dfix : ℕ} (hd : dfix=2 ∨ dfix=3) {S ν H r : ℝ}
    (hν : 1≤ν) (hS : ν≤S) (hH : 0≤H) (hr : 0<r) (hr1 : r≤1)
    (hRange : if dfix=2 then Real.log (5/r)≤H*Real.sqrt ν*S*Real.sqrt S
      else Real.log (5/r)≤H*S^2)
    (A : Set (LineIndex dfix)) (k : ℕ) (hk : 1≤k) (p q : Axis→ℝ) :
    let a := fun j : Axis => if j.val<dfix then S else ν
    let K := fun i : OrientedAxis dfix => ballComplCutoff (T:=2*Real.pi)
      (σ:=fun j : {j : Axis // j≠i.1} => a j.val)
      (fun j => by change 0 < (if j.val.val<dfix then S else ν); split <;> linarith) hr
    let m : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
    let κ := fun (ω : Environment dfix) x i j =>
      lineField dfix (streamLineCoeffs m x i j-omittedLineCoeffs A (streamLineCoeffs m x i j)) ω
    let p' := fun j => p j/Real.sqrt (a j)
    let q' := fun j => Real.sqrt (a j)*q j
    MemLp (fun ω => U.coarseForm (fun _ _ => ν) (κ ω) p' q') k (environmentLaw dfix) ∧
    lpNorm (fun ω => U.coarseForm (fun _ _ => ν) (κ ω) p' q') k (environmentLaw dfix) ≤
      (2+2304*(Real.exp 2)^2*(2*Real.pi*H))*(k:ℝ)*S*((∑ j,p j^2)+(∑ j,q j^2)) := by
  dsimp only
  let a := fun j : Axis => if j.val<dfix then S else ν
  let σ := fun (i : OrientedAxis dfix) (j : {j : Axis // j≠i.1}) => a j.val
  have hσ (i : OrientedAxis dfix) (j : {j : Axis // j≠i.1}) : 0<σ i j := by dsimp [σ,a]; split <;> linarith
  let K := fun i => ballComplCutoff (T:=2*Real.pi) (hσ i) hr
  let m : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
  let b := fun x i j => streamLineCoeffs m x i j-omittedLineCoeffs A (streamLineCoeffs m x i j)
  have ha j : ν≤a j ∧ a j≤S := by dsimp [a]; split <;> constructor <;> linarith
  have hv x i j : ‖b x i j‖^2≤(2*Real.pi*H)*S*min (a i) (a j) :=
    (pow_le_pow_left₀ (norm_nonneg _) (norm_retainedLineCoeffs_le A (streamLineCoeffs m x i j)) 2).trans
      (norm_sq_cutoff_streamLineCoeffs_anisotropic_le hd hν hS hH hr hr1 hRange x i j)
  exact lpNorm_normalized_coarseForm_le U hsize hν hS (by positivity) a ha b hv k hk p q

/-- A uniform logarithmic maximum estimate on an arbitrary finite collection of
actual, possibly restricted, line coefficient arrays. -/
theorem lpNorm_retained_lineField_max_le {J : Type*} (s : Finset J) (hs : s.Nonempty)
    (b : J→lp (fun _ : LineIndex dfix => ℝ) 2) (A : Set (LineIndex dfix))
    {V : NNReal} (hV : 0<V) (hb : ∀ j∈s, ‖b j‖^2≤V) {k : ℕ} (hk : 1≤k) :
    lpNorm (fun ω => s.sup' hs fun j =>
      |(lineField dfix (b j-omittedLineCoeffs A (b j))) ω|) k (environmentLaw dfix) ≤
      Real.exp 2*Real.sqrt ((V:ℝ)*(k+Real.log (2*s.card:ℝ)+1)) := by
  apply lpNorm_finset_sup_abs_le_log hV s hs _ hk
  intro j hj
  let c := b j-omittedLineCoeffs A (b j)
  let h := hasSubgaussianMGF_lineField c
  refine ⟨h.integrable_exp_mul,fun t => (h.mgf_le t).trans ?_⟩
  apply Real.exp_le_exp.mpr
  have hc : ((‖c‖₊^2:NNReal):ℝ)≤V := by
    push_cast
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_retainedLineCoeffs_le A (b j)) 2).trans (hb j hj)
  gcongr

/-- The upper bounds in (range) are valid also for the logarithm with outer radius five. -/
theorem log_cutoff_range {S ν C R : ℝ} (hν : 1≤ν) (hS : ν≤S)
    (hR : 1≤R) (_hC : 0≤C) {dfix : ℕ}
    (hRange : if dfix=2 then 1+Real.log R≤C*Real.sqrt ν*S^(3/2:ℝ)
      else 1+Real.log R≤C*S^2) :
    if dfix=2 then Real.log (5/(1/R))≤(5*C)*Real.sqrt ν*S*Real.sqrt S
    else Real.log (5/(1/R))≤(5*C)*S^2 := by
  have hR0 : 0<R := by linarith
  have hS0 : 0<S := by linarith
  have hlog : Real.log (5/(1/R))≤5*(1+Real.log R) := by
    rw [div_div_eq_mul_div,div_one,Real.log_mul (by norm_num) hR0.ne']
    linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5),Real.log_nonneg hR]
  by_cases hd : dfix=2
  · rw [if_pos hd] at hRange ⊢
    have hs : S^(3/2:ℝ)=S*Real.sqrt S := by
      rw [Real.sqrt_eq_rpow,show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add hS0,Real.rpow_one]
    rw [hs] at hRange
    nlinarith only [hlog,mul_le_mul_of_nonneg_left hRange (by norm_num : (0:ℝ)≤5)]
  · rw [if_neg hd] at hRange ⊢
    nlinarith only [hlog,mul_le_mul_of_nonneg_left hRange (by norm_num : (0:ℝ)≤5)]

theorem card_plaquettes_le_volume (U : Box 3) (hsize : ∀ j, 0<U.size j) :
    U.plaquettes.card≤72*U.volume := by
  classical
  have hv : U.vertices.card = ∏ j, (U.size j+1) := by
    rw [Box.vertices,Fintype.card_piFinset]
    apply Finset.prod_congr rfl
    intro j _
    rw [Int.card_Icc]
    omega
  have hv' : U.vertices.card≤8*U.volume := by
    rw [hv,Box.volume]
    calc
      _ ≤ ∏ j : Axis,2*U.size j := Finset.prod_le_prod' fun j _ => by have := hsize j; omega
      _ = _ := by simp [Finset.prod_mul_distrib]
  unfold Box.plaquettes
  refine (Finset.card_filter_le _ _).trans ?_
  rw [Finset.card_product,Finset.card_product]
  simp only [Finset.card_univ,Fintype.card_fin]
  omega

/-- The second estimate in (rough) for all deterministic restrictions of the cutoff stream. -/
theorem lpNorm_cutoff_plaquette_max_le (U : Box 3) (hsize : ∀ j, 0<U.size j)
    (hn : U.plaquettes.Nonempty) {dfix : ℕ} (hd : dfix=2 ∨ dfix=3)
    {S ν H r : ℝ} (hν : 1≤ν) (hS : ν≤S) (hH : 0<H) (hr : 0<r) (hr1 : r≤1)
    (hRange : if dfix=2 then Real.log (5/r)≤H*Real.sqrt ν*S*Real.sqrt S
      else Real.log (5/r)≤H*S^2)
    (A : Set (LineIndex dfix)) (k : ℕ) (hk : 1≤k) :
    let a := fun j : Axis => if j.val<dfix then S else ν
    let K := fun i : OrientedAxis dfix => ballComplCutoff (T:=2*Real.pi)
      (σ:=fun j : {j : Axis // j≠i.1} => a j.val)
      (fun j => by change 0 < (if j.val.val<dfix then S else ν); split <;> linarith) hr
    let m : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
    lpNorm (fun ω => U.plaquettes.sup' hn fun p =>
      |(lineField dfix (streamLineCoeffs m p.1 p.2.1 p.2.2-
        omittedLineCoeffs A (streamLineCoeffs m p.1 p.2.1 p.2.2))) ω|) k (environmentLaw dfix) ≤
      Real.exp 2*Real.sqrt (290*Real.pi*H)*S*Real.sqrt ((k:ℝ)+Real.log (2+U.volume:ℝ)) := by
  dsimp only
  let a := fun j : Axis => if j.val<dfix then S else ν
  let σ := fun (i : OrientedAxis dfix) (j : {j : Axis // j≠i.1}) => a j.val
  have hσ (i : OrientedAxis dfix) (j : {j : Axis // j≠i.1}) : 0<σ i j := by dsimp [σ,a]; split <;> linarith
  let K := fun i => ballComplCutoff (T:=2*Real.pi) (hσ i) hr
  let m : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
  let b := fun (p : Site 3×Axis×Axis) => streamLineCoeffs m p.1 p.2.1 p.2.2
  have hS0 : 0<S := by linarith
  let V : NNReal := ⟨2*Real.pi*H*S^2,by positivity⟩
  have hV : 0<V := by change 0<2*Real.pi*H*S^2; positivity
  have hv p (_hp : p∈U.plaquettes) : ‖b p‖^2≤V := by
    have hh := norm_sq_cutoff_streamLineCoeffs_anisotropic_le hd hν hS hH.le hr hr1 hRange p.1 p.2.1 p.2.2
    refine hh.trans ?_
    have ha j : a j≤S := by dsimp [a]; split <;> linarith
    change 2*Real.pi*H*S*min (a p.2.1) (a p.2.2)≤2*Real.pi*H*S^2
    rw [pow_two,← mul_assoc]
    exact mul_le_mul_of_nonneg_left ((min_le_left _ _).trans (ha _)) (by positivity)
  refine (lpNorm_retained_lineField_max_le U.plaquettes hn b A hV hv hk).trans ?_
  have hcard : (U.plaquettes.card:ℝ)≤72*(U.volume:ℝ) := by exact_mod_cast card_plaquettes_le_volume U hsize
  have hcard0 : 0<(U.plaquettes.card:ℝ) := by exact_mod_cast hn.card_pos
  have hU0 : 0<(U.volume:ℝ) := by exact_mod_cast U.volume_pos_iff.mpr hsize
  have hl : Real.log (2*U.plaquettes.card:ℝ)≤Real.log 144+Real.log (2+U.volume:ℝ) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith)
  have hl144 : Real.log 144≤143 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<144)]
  have hkR : (1:ℝ)≤k := by exact_mod_cast hk
  have hlog : 0≤Real.log (2+U.volume:ℝ) := Real.log_nonneg (by linarith)
  have hb : (k:ℝ)+Real.log (2*U.plaquettes.card:ℝ)+1≤145*((k:ℝ)+Real.log (2+U.volume:ℝ)) := by linarith
  calc
    _ ≤ Real.exp 2*Real.sqrt ((V:ℝ)*(145*((k:ℝ)+Real.log (2+U.volume:ℝ)))) := by gcongr
    _ = _ := by
      rw [show (V:ℝ)*(145*((k:ℝ)+Real.log (2+U.volume:ℝ)))=
        (290*Real.pi*H)*S^2*((k:ℝ)+Real.log (2+U.volume:ℝ)) from by change (2*Real.pi*H*S^2)*(145*((k:ℝ)+Real.log (2+U.volume:ℝ)))=_; ring,
        Real.sqrt_mul (by positivity : 0≤(290*Real.pi*H)*S^2),
        Real.sqrt_mul (by positivity : 0≤290*Real.pi*H),Real.sqrt_sq hS0.le]
      ring

/-- The unrestricted coefficient representation agrees with the stationary cutoff
stream simultaneously at every plaquette. -/
theorem ae_retained_univ_eq_stationaryPlaquette {dfix : ℕ} (m : StreamMultipliers dfix (2*Real.pi)) :
    ∀ᵐ ω ∂environmentLaw dfix, ∀ x i j,
      lineField dfix (streamLineCoeffs m x i j -
        omittedLineCoeffs Set.univ (streamLineCoeffs m x i j)) ω =
      stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m i j))) ω x i j := by
  have hz (a : lp (fun _ : LineIndex dfix => ℝ) 2) : omittedLineCoeffs Set.univ a=0 := by
    ext b
    simp [omittedLineCoeffs_apply]
  refine ae_all_iff.mpr fun x => ae_all_iff.mpr fun i => ae_all_iff.mpr fun j => ?_
  filter_upwards [ae_lineField_streamLineCoeffs m x i j] with ω hω
  rw [hz,sub_zero]
  exact hω

/-- The first estimate of (rough) in the actual stationary cutoff representation. -/
theorem lpNorm_stationary_cutoff_normalized_coarseForm_le (U : Box 3) (hsize : ∀ j, 0<U.size j)
    {dfix : ℕ} (hd : dfix=2 ∨ dfix=3) {S ν H r : ℝ}
    (hν : 1≤ν) (hS : ν≤S) (hH : 0≤H) (hr : 0<r) (hr1 : r≤1)
    (hRange : if dfix=2 then Real.log (5/r)≤H*Real.sqrt ν*S*Real.sqrt S
      else Real.log (5/r)≤H*S^2)
    (k : ℕ) (hk : 1≤k) (p q : Axis→ℝ) :
    let a := fun j : Axis => if j.val<dfix then S else ν
    let K := fun i : OrientedAxis dfix => ballComplCutoff (T:=2*Real.pi)
      (σ:=fun j : {j : Axis // j≠i.1} => a j.val)
      (fun j => by change 0 < (if j.val.val<dfix then S else ν); split <;> linarith) hr
    let m : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
    let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m i j)))
    let p' := fun j => p j/Real.sqrt (a j)
    let q' := fun j => Real.sqrt (a j)*q j
    MemLp (fun ω => U.coarseForm (fun _ _ => ν) (κ ω) p' q') k (environmentLaw dfix) ∧
    lpNorm (fun ω => U.coarseForm (fun _ _ => ν) (κ ω) p' q') k (environmentLaw dfix) ≤
      (2+2304*(Real.exp 2)^2*(2*Real.pi*H))*(k:ℝ)*S*((∑ j,p j^2)+(∑ j,q j^2)) := by
  dsimp only
  let a := fun j : Axis => if j.val<dfix then S else ν
  let σ := fun (i : OrientedAxis dfix) (j : {j : Axis // j≠i.1}) => a j.val
  have hσ (i : OrientedAxis dfix) (j : {j : Axis // j≠i.1}) : 0<σ i j := by dsimp [σ,a]; split <;> linarith
  let K := fun i => ballComplCutoff (T:=2*Real.pi) (hσ i) hr
  let m : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
  let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m i j)))
  let κ' := fun (ω : Environment dfix) x i j =>
    lineField dfix (streamLineCoeffs m x i j-omittedLineCoeffs Set.univ (streamLineCoeffs m x i j)) ω
  let p' := fun j => p j/Real.sqrt (a j)
  let q' := fun j => Real.sqrt (a j)*q j
  have hae : (fun ω => U.coarseForm (fun _ _ => ν) (κ ω) p' q') =ᵐ[environmentLaw dfix]
      (fun ω => U.coarseForm (fun _ _ => ν) (κ' ω) p' q') := by
    filter_upwards [ae_retained_univ_eq_stationaryPlaquette m] with ω hω
    congr 1
    funext x i j
    exact (hω x i j).symm
  have h := lpNorm_cutoff_normalized_coarseForm_le U hsize hd hν hS hH hr hr1 hRange Set.univ k hk p q
  exact ⟨(memLp_congr_ae hae).2 h.1,(lpNorm_congr_ae_line hae h.1).le.trans h.2⟩

end OrientedLines

open MeasureTheory
open scoped ENNReal
namespace OrientedLines
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Passing from integer moment orders to arbitrary real orders costs at most a factor two. -/
theorem lpNorm_real_le_of_nat_linear {f : Ω→ℝ} {D : ℝ} (hD : 0≤D)
    (h : ∀ n : ℕ, 1≤n → MemLp f n μ ∧ lpNorm f n μ≤D*n)
    {k : ℝ} (hk : 1≤k) :
    MemLp f (ENNReal.ofReal k) μ ∧ lpNorm f (ENNReal.ofReal k) μ≤2*D*k := by
  let n := ⌈k⌉₊
  have hn : 1≤n := by exact_mod_cast hk.trans (Nat.le_ceil k)
  have hkn : ENNReal.ofReal k≤(n:ℝ≥0∞) := ENNReal.ofReal_le_natCast.2 (Nat.le_ceil k)
  have hh := h n hn
  refine ⟨hh.1.mono_exponent hkn,?_⟩
  rw [← toReal_eLpNorm hh.1.aestronglyMeasurable]
  calc
    _ ≤ (eLpNorm f n μ).toReal := ENNReal.toReal_mono hh.1.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le hkn hh.1.aestronglyMeasurable)
    _ = lpNorm f n μ := toReal_eLpNorm hh.1.aestronglyMeasurable
    _ ≤ D*n := hh.2
    _ ≤ 2*D*k := by
      have hn' := Nat.ceil_lt_add_one (show 0≤k by linarith)
      dsimp [n] at *
      nlinarith [mul_le_mul_of_nonneg_left hn'.le hD,mul_nonneg hD (show 0≤k-1 by linarith)]

/-- The analogous passage for a square-root growth bound with a nonnegative offset. -/
theorem lpNorm_real_le_of_nat_sqrt {f : Ω→ℝ} {D L : ℝ} (hD : 0≤D) (hL : 0≤L)
    (h : ∀ n : ℕ, 1≤n → MemLp f n μ ∧ lpNorm f n μ≤D*Real.sqrt (n+L))
    {k : ℝ} (hk : 1≤k) :
    MemLp f (ENNReal.ofReal k) μ ∧ lpNorm f (ENNReal.ofReal k) μ≤
      Real.sqrt 2*D*Real.sqrt (k+L) := by
  let n := ⌈k⌉₊
  have hn : 1≤n := by exact_mod_cast hk.trans (Nat.le_ceil k)
  have hkn : ENNReal.ofReal k≤(n:ℝ≥0∞) := ENNReal.ofReal_le_natCast.2 (Nat.le_ceil k)
  have hh := h n hn
  refine ⟨hh.1.mono_exponent hkn,?_⟩
  rw [← toReal_eLpNorm hh.1.aestronglyMeasurable]
  calc
    _ ≤ (eLpNorm f n μ).toReal := ENNReal.toReal_mono hh.1.eLpNorm_ne_top
      (eLpNorm_le_eLpNorm_of_exponent_le hkn hh.1.aestronglyMeasurable)
    _ = lpNorm f n μ := toReal_eLpNorm hh.1.aestronglyMeasurable
    _ ≤ D*Real.sqrt (n+L) := hh.2
    _ ≤ D*Real.sqrt (2*(k+L)) := by
      have hn' := Nat.ceil_lt_add_one (show 0≤k by linarith)
      dsimp [n] at *
      gcongr
      linarith
    _ = _ := by rw [Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]; ring
end OrientedLines
