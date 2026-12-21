module

public import OrientedLines.Model.LowDriftJoint

/-! # Uniform cell maximum of the low-frequency drift -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}


open scoped Topology

/-- Weighted square of a profile maximum, using the simultaneous joint
second-moment estimates on its normalized coefficients. -/
theorem integral_profile_max_square_mul_le {Ω X : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (s : Finset X) (hs : s.Nonempty)
    (e : ℕ ≃ ℕ×ℕ×ℕ) (f : X→Ω→ℝ) (Z : ℕ→Ω→ℝ) (w : ℕ→X→ℝ)
    (hw : ∀ n x, |w n x|≤1)
    (hf : ∀ x∈s, ∀ᵐ ω ∂μ, HasSum (fun n=>lineProfileWeight e n*w n x*Z n ω) (f x ω))
    (Δ : Ω→ℝ) (hΔ : ∀ ω,0≤Δ ω) (hΔm : MemLp Δ 2 μ)
    {B : ℝ} (hB : 0≤B) (hZ : ∀ n,MemLp (fun ω=>Z n ω^2) 2 μ)
    (hjoint : ∀ n,(∫ ω,Δ ω*Z n ω^2 ∂μ)≤B)
    (hM : MemLp (fun ω=>s.sup' hs (fun x=>|f x ω|)) 4 μ) :
    (∫ ω,Δ ω*(s.sup' hs (fun x=>|f x ω|))^2 ∂μ)≤(Real.exp 3)^2*B := by
  classical
  let t := lineProfileWeight e
  let M := fun ω=>s.sup' hs (fun x=>|f x ω|)
  let Y := fun n ω=>t n*(Δ ω*Z n ω^2)
  have ht (n) : 0≤t n := (lineProfileWeight_pos e n).le
  have ht' := hasSum_lineProfileWeight e
  have hY (n) : Integrable (Y n) μ := (hΔm.integrable_mul (hZ n)).const_mul _
  have hY0 (n ω) : 0≤Y n ω := mul_nonneg (ht n) (mul_nonneg (hΔ ω) (sq_nonneg _))
  have hYb (n) : lpNorm (Y n) 1 μ≤t n*B := by
    rw [lpNorm_one_eq_integral_norm (hY n).aestronglyMeasurable]
    simp_rw [Real.norm_of_nonneg (hY0 n _)]
    dsimp only [Y]
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (hjoint n) (ht n)
  obtain ⟨G,hG,hGn⟩ := exists_profile_tail_majorant (p:=1) le_rfl Y (fun n=>t n*B)
    (fun n=>mul_nonneg (ht n) hB) (ht'.mul_right B).summable
    (fun n=>memLp_one_iff_integrable.mpr (hY n)) hYb
  have hM2 : MemLp (fun ω=>M ω^2) 2 μ := by
    let : ENNReal.HolderTriple 4 4 2 := ⟨by
      rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<4), ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num⟩
    simpa only [pow_two] using hM.mul' hM
  have hI := hΔm.integrable_mul hM2
  have hGI : Integrable G μ := memLp_one_iff_integrable.mp (Lp.memLp G)
  have hpt : ∀ᵐ ω ∂μ, Δ ω*M ω^2≤Real.exp 3*G ω := by
    filter_upwards [hG,(ae_ball_iff s.countable_toSet).2 hf] with ω hω hsum
    obtain ⟨x,hx,hmax⟩ := s.exists_mem_eq_sup' hs (fun x=>|f x ω|)
    have hlim := ((hsum x hx).tendsto_sum_nat.pow 2).const_mul (Δ ω)
    have hpt' (m : ℕ) : Δ ω*(∑ n∈range m,t n*w n x*Z n ω)^2≤Real.exp 3*G ω := by
      have h1 : (∑ n∈range m,t n*w n x*Z n ω)^2≤Real.exp 3*∑ n∈range m,t n*Z n ω^2 := by
        have h := ht'.summable.sum_le_tsum (range m) (fun n _=>ht n)
        rw [ht'.tsum_eq] at h
        refine le_trans ?_ (mul_le_mul_of_nonneg_right h (sum_nonneg fun n _=>mul_nonneg (ht n) (sq_nonneg _)))
        apply sum_sq_le_sum_mul_sum_of_sq_le_mul
        · exact fun n _=>ht n
        · exact fun n _=>mul_nonneg (ht n) (sq_nonneg _)
        · intro n _
          rw [mul_pow,mul_pow,←mul_assoc,←pow_two]
          have hh : (w n x)^2≤1 := by nlinarith [sq_abs (w n x),hw n x,abs_nonneg (w n x)]
          exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) hh) (sq_nonneg _)
      refine (mul_le_mul_of_nonneg_left h1 (hΔ ω)).trans ?_
      rw [mul_left_comm,Finset.mul_sum]
      have he : (∑ n∈range m,Δ ω*(t n*Z n ω^2))=∑ n∈range m,|Y n ω| := by
        apply sum_congr rfl
        intro n hn
        rw [abs_of_nonneg (hY0 n ω)]
        dsimp [Y]; ring
      rw [he,hω.2]
      exact mul_le_mul_of_nonneg_left (hω.1.sum_le_tsum _ (fun n _=>abs_nonneg _)) (Real.exp_pos _).le
    change Δ ω*(s.sup' hs fun x=>|f x ω|)^2≤_
    rw [hmax,sq_abs]
    exact le_of_tendsto hlim (Eventually.of_forall hpt')
  have hmean := integral_mono_ae hI (hGI.const_mul _) hpt
  rw [integral_const_mul] at hmean
  have hGmean : (∫ ω,G ω ∂μ)≤‖G‖ := by
    refine le_trans (le_abs_self _) ?_
    rw [← Real.norm_eq_abs]
    exact (norm_integral_le_integral_norm G).trans_eq (by
      rw [Lp.norm_def,toReal_eLpNorm (Lp.memLp G).aestronglyMeasurable,lpNorm_one_eq_integral_norm (Lp.memLp G).aestronglyMeasurable])
  rw [(ht'.mul_right B).tsum_eq] at hGn
  exact hmean.trans ((mul_le_mul_of_nonneg_left (hGmean.trans hGn) (Real.exp_pos _).le).trans_eq (by ring))

/-- The sum of the scaled maxima of the individual oriented drifts. -/
noncomputable def cellScaledLowDriftMax (U : Box 3) (R : ℝ)
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    (K : ∀ i,Cutoff (σ i) (2*Real.pi)) (ω : Environment dfix) : ℝ :=
  ∑ i : OrientedAxis dfix,U.vertices.sup' U.vertices_nonempty
    (fun x=>|R*cutoffLowDrift σ K (translate x ω) i.1|)

theorem cellScaledLowDriftMax_nonneg (U : Box 3) (R : ℝ)
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    (K : ∀ i,Cutoff (σ i) (2*Real.pi)) (ω : Environment dfix) :
    0≤cellScaledLowDriftMax U R σ K ω := by
  unfold cellScaledLowDriftMax
  obtain ⟨x,hx⟩ := U.vertices_nonempty
  exact sum_nonneg fun i _=> (abs_nonneg _).trans
    (Finset.le_sup' (fun x=>|R*cutoffLowDrift σ K (translate x ω) i.1|) hx)

theorem abs_scaled_low_drift_le_max (U : Box 3) (R : ℝ)
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    (K : ∀ i,Cutoff (σ i) (2*Real.pi)) (ω : Environment dfix)
    (x : Site 3) (hx : x∈U.vertices) (i : Axis) :
    |R*cutoffLowDrift σ K (translate x ω) i|≤cellScaledLowDriftMax U R σ K ω := by
  by_cases hi : i.val<dfix
  · let j : OrientedAxis dfix := ⟨i,hi⟩
    have h : |R*cutoffLowDrift σ K (translate x ω) i|≤
        U.vertices.sup' U.vertices_nonempty (fun y=>|R*cutoffLowDrift σ K (translate y ω) j.1|) :=
      Finset.le_sup' (fun y=>|R*cutoffLowDrift σ K (translate y ω) j.1|) hx
    unfold cellScaledLowDriftMax
    exact h.trans (Finset.single_le_sum (f:=fun k : OrientedAxis dfix=>U.vertices.sup' U.vertices_nonempty
      (fun y=>|R*cutoffLowDrift σ K (translate y ω) k.1|))
      (fun k _=>(abs_nonneg _).trans (Finset.le_sup' (fun y=>|R*cutoffLowDrift σ K (translate y ω) k.1|) hx)) (mem_univ j))
  · simp only [cutoffLowDrift,dif_neg hi,mul_zero,abs_zero]
    exact cellScaledLowDriftMax_nonneg U R σ K ω

/-- Uniform ordinary moments of the cell maximum, and the weighted moment
against the paired defect, using the same normalized Fourier profiles. -/
theorem low_drift_max_moments (e : ℕ ≃ ℕ×ℕ×ℕ) (U : Box 3) {R : ℝ} (hR : 1≤R)
    (hsize : ∀ i,(U.size i:ℝ)≤R)
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ) (hσ : ∀ i j,0<σ i j)
    (Δ : Environment dfix→ℝ) (hΔ : ∀ ω,0≤Δ ω) (hΔm : MemLp Δ 2 (environmentLaw dfix))
    {B : ℝ} (hB : 0≤B)
    (hjoint : ∀ (a : lp (fun _ : LineIndex dfix=>ℝ) 2), ‖a‖^2≤1 →
      (∀ b,|a b|≤1/R) →
      (∀ x i j,⟪a,streamLineCoeffs (lineCutoffMultipliers σ hσ
        (inv_pos.mpr (zero_lt_one.trans_le hR))) x i j⟫=0) →
      (∫ ω,Δ ω*lineField dfix a ω^2 ∂environmentLaw dfix)≤B) :
    let K := fun i=>ballComplCutoff (T:=2*Real.pi) (hσ i) (inv_pos.mpr (zero_lt_one.trans_le hR))
    let M := cellScaledLowDriftMax U R σ K
    (∀ k : ℝ,1≤k→MemLp M (ENNReal.ofReal k) (environmentLaw dfix) ∧
      lpNorm M (ENNReal.ofReal k) (environmentLaw dfix)≤3*Real.exp 2*Real.sqrt (2*k)*Real.exp 3) ∧
    (∫ ω,Δ ω*M ω^2 ∂environmentLaw dfix)≤9*(Real.exp 3)^2*B := by
  classical
  dsimp only
  let μ := environmentLaw dfix
  let K := fun i=>ballComplCutoff (T:=2*Real.pi) (hσ i) (inv_pos.mpr (zero_lt_one.trans_le hR))
  let f := fun (i : OrientedAxis dfix) (x : ↥U.vertices) ω=>R*cutoffLowDrift σ K (translate x.val ω) i.1
  let M := fun i ω=>(univ : Finset ↥U.vertices).sup' (by
    obtain ⟨x,hx⟩ := U.vertices_nonempty
    exact ⟨⟨x,hx⟩,mem_univ _⟩) (fun x=>|f i x ω|)
  have hM_eq (i : OrientedAxis dfix) (ω : Environment dfix) : M i ω=
      U.vertices.sup' U.vertices_nonempty (fun x=>|R*cutoffLowDrift σ K (translate x ω) i.1|) := by
    change (univ : Finset ↥U.vertices).sup' _ (fun x=>|f i x ω|)=_
    apply le_antisymm
    · apply Finset.sup'_le
      intro x hx
      exact Finset.le_sup' (fun y=>|R*cutoffLowDrift σ K (translate y ω) i.1|) x.property
    · apply Finset.sup'_le
      intro x hx
      exact Finset.le_sup' (fun y=>|f i y ω|) (mem_univ (⟨x,hx⟩ : ↥U.vertices))
  have hcard : Fintype.card (OrientedAxis dfix)≤3 :=
    (Fintype.card_le_of_injective Subtype.val Subtype.val_injective).trans (by decide)
  have hcard' : (Fintype.card (OrientedAxis dfix):ℝ)≤3 := by exact_mod_cast hcard
  have hunit (i : OrientedAxis dfix) :
      (∀ k : ℝ,1≤k→MemLp (M i) (ENNReal.ofReal k) μ ∧
        lpNorm (M i) (ENNReal.ofReal k) μ≤Real.exp 2*Real.sqrt (2*k)*Real.exp 3) ∧
      (∫ ω,Δ ω*M i ω^2 ∂μ)≤(Real.exp 3)^2*B := by
    obtain ⟨a,w,ha,hb,hc,hw,hf⟩ := exists_ae_scaled_low_drift_profiles e U hR hsize σ hσ i
    let t := lineProfileWeight e
    let a' := fun n=>t n • a n
    have hnorm (n) : ‖a' n‖≤t n := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (lineProfileWeight_pos e n).le]
      exact mul_le_of_le_one_right (lineProfileWeight_pos e n).le (by nlinarith [ha n,norm_nonneg (a n)])
    have hs : (univ : Finset ↥U.vertices).Nonempty := by
      obtain ⟨x,hx⟩ := U.vertices_nonempty
      exact ⟨⟨x,hx⟩,mem_univ _⟩
    have hAe : (fun ω=>univ.sup' hs (fun x=>|∑' n,w n x*lineField dfix (a' n) ω|)) =ᵐ[μ] M i := by
      have hco : ∀ᵐ ω ∂μ,∀ n,lineField dfix (a' n) ω=t n*lineField dfix (a n) ω :=
        ae_all_iff.2 fun n=>by
          rw [show lineField dfix (a' n)=t n • lineField dfix (a n) from map_smul _ _ _]
          filter_upwards [Lp.coeFn_smul (t n) (lineField dfix (a n))] with ω hω
          exact hω
      filter_upwards [ae_all_iff.2 hf,hco] with ω hω hc
      change univ.sup' hs (fun x=>|∑' n,w n x*lineField dfix (a' n) ω|)=univ.sup' hs (fun x=>|f i x ω|)
      apply Finset.sup'_congr hs rfl
      intro x _
      congr 1
      refine Eq.trans ?_ (hω x).tsum_eq
      apply tsum_congr
      intro n
      rw [hc n]; ring
    have hordinary (k : ℝ) (hk : 1≤k) : MemLp (M i) (ENNReal.ofReal k) μ ∧
        lpNorm (M i) (ENNReal.ofReal k) μ≤Real.exp 2*Real.sqrt (2*k)*Real.exp 3 := by
      obtain ⟨hm,hbd⟩ := lpNorm_line_profile_tail_max_le univ hs a' t
        (fun n=>(lineProfileWeight_pos e n).le) (hasSum_lineProfileWeight e).summable
        hnorm (fun x n=>w n x) (fun x n=>hw n x) k hk
      refine ⟨(memLp_congr_ae hAe).mp hm,?_⟩
      rw [←lpNorm_congr_ae_line hAe ((memLp_congr_ae hAe).mp hm)]
      exact hbd.trans_eq (by rw [(hasSum_lineProfileWeight e).tsum_eq])
    refine ⟨hordinary,?_⟩
    have hm4 : MemLp (M i) 4 μ := by simpa using (hordinary 4 (by norm_num)).1
    exact integral_profile_max_square_mul_le univ hs e (f i) (fun n ω=>lineField dfix (a n) ω) w hw
      (fun x _=>hf x) Δ hΔ hΔm hB (fun n=>memLp_lineField_sq (a n))
      (fun n=>hjoint (a n) (ha n) (hb n) (hc n)) hm4
  have hsum : cellScaledLowDriftMax U R σ K = fun ω=>∑ i,M i ω := by
    funext ω; unfold cellScaledLowDriftMax
    exact sum_congr rfl fun i _=>(hM_eq i ω).symm
  rw [hsum]
  have hordinary (k : ℝ) (hk : 1≤k) : MemLp (fun ω=>∑ i,M i ω) (ENNReal.ofReal k) μ ∧
      lpNorm (fun ω=>∑ i,M i ω) (ENNReal.ofReal k) μ≤3*Real.exp 2*Real.sqrt (2*k)*Real.exp 3 := by
    refine ⟨memLp_finsetSum _ fun i _=>((hunit i).1 k hk).1,?_⟩
    rw [show (fun ω=>∑ i,M i ω)=(∑ i,M i) from funext fun ω=>(Finset.sum_apply _ _ _).symm]
    refine (lpNorm_sum_le (s:=univ) (f:=M) (fun i _=>((hunit i).1 k hk).1) (ENNReal.one_le_ofReal.mpr hk)).trans ?_
    refine (sum_le_sum (fun i _=>((hunit i).1 k hk).2)).trans ?_
    rw [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right hcard' (by positivity)).trans_eq (by ring)
  refine ⟨hordinary,?_⟩
  let : ENNReal.HolderTriple 4 4 2 := ⟨by
      rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<4), ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num⟩
  have h4 : MemLp (fun ω=>∑ i,M i ω) 4 μ := by simpa using (hordinary 4 (by norm_num)).1
  have h22 : MemLp (fun ω=>(∑ i,M i ω)^2) 2 μ := by simpa only [pow_two] using h4.mul' h4
  have hI (i : OrientedAxis dfix) : Integrable (fun ω=>Δ ω*M i ω^2) μ := by
    have h4i : MemLp (M i) 4 μ := by simpa using ((hunit i).1 4 (by norm_num)).1
    have hi : MemLp (fun ω=>M i ω^2) 2 μ := by simpa only [pow_two] using h4i.mul' h4i
    exact hΔm.integrable_mul hi
  have hpt (ω) : Δ ω*(∑ i,M i ω)^2≤3*∑ i,Δ ω*M i ω^2 := by
    have h := sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset (OrientedAxis dfix))
      (r:=fun i=>M i ω) (f:=fun _=>1) (g:=fun i=>M i ω^2)
      (fun _ _=>zero_le_one) (fun _ _=>sq_nonneg _) (fun _ _=>by rw [one_mul])
    simp only [sum_const,nsmul_eq_mul,mul_one,card_univ] at h
    refine (mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_right hcard'
      (sum_nonneg fun i _=>sq_nonneg _))) (hΔ ω)).trans_eq ?_
    rw [mul_left_comm,Finset.mul_sum]
  have h := integral_mono (hΔm.integrable_mul h22)
    ((integrable_finsetSum _ fun i _=>hI i).const_mul 3) hpt
  rw [integral_const_mul,integral_finsetSum _ (fun i _=>hI i)] at h
  refine h.trans (mul_le_mul_of_nonneg_left (sum_le_sum fun i _=>(hunit i).2) (by norm_num) |>.trans ?_)
  rw [sum_const,nsmul_eq_mul]
  simp only [card_univ]
  nlinarith only [mul_le_mul_of_nonneg_right hcard' (mul_nonneg (sq_nonneg (Real.exp 3)) hB)]

end OrientedLines

