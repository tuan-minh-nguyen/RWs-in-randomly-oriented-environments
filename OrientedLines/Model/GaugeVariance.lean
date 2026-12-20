module

public import OrientedLines.Model.StreamBandVariance

/-! # Relative Fourier multiplier and stream variance estimates for changes of parameter -/

@[expose] public section

namespace OrientedLines.Analysis
open MeasureTheory Filter Finset AddCircle
open scoped ENNReal
variable {ι : Type*} [Fintype ι] {T : ℝ} [Fact (0<T)]

theorem abs_sub_le_two_log_ratio {s t : ℝ} (hs : 0<s) (ht : 0<t)
    (hlo : 1/2≤t/s) (hhi : t/s≤2) :
    |t-s|≤2*|Real.log (t/s)| *s := by
  have hl := Real.log_le_sub_one_of_pos (div_pos hs ht)
  have hu := Real.log_le_sub_one_of_pos (div_pos ht hs)
  have hlog : Real.log (s/t)= -Real.log (t/s) := by
    rw [Real.log_div hs.ne' ht.ne',Real.log_div ht.ne' hs.ne']; ring
  rw [hlog] at hl
  have hts : t≤2*s := by rwa [div_le_iff₀ hs] at hhi
  have hst : s≤2*t := by
    rw [le_div_iff₀ hs] at hlo
    linarith
  by_cases h : s≤t
  · have hpos : 0≤Real.log (t/s) := Real.log_nonneg (by rwa [le_div_iff₀ hs,one_mul])
    rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonneg hpos]
    have hx : t-s≤t*Real.log (t/s) := by
      rw [mul_comm t]
      apply (div_le_iff₀ ht).mp
      rw [sub_div,div_self ht.ne']
      linarith
    exact hx.trans (by nlinarith [mul_nonneg (sub_nonneg.mpr hts) hpos])
  · have h' : t≤s := le_of_not_ge h
    have hneg : Real.log (t/s)≤0 := Real.log_nonpos (by positivity) (by rwa [div_le_one hs])
    rw [abs_of_nonpos (sub_nonpos.mpr h'),abs_of_nonpos hneg]
    have hx : s-t≤s*(-Real.log (t/s)) := by
      rw [mul_comm s]
      apply (div_le_iff₀ hs).mp
      rw [sub_div,div_self hs.ne']
      linarith
    nlinarith [mul_nonneg hs.le (neg_nonneg.mpr hneg)]

omit [Fact (0<T)] in
theorem denom_sub_le {σ τ : ι→ℝ} {δ : ℝ}
    (hδ : ∀ j,|τ j-σ j|≤δ*σ j) (θ : ι→AddCircle T) :
    |denom τ θ-denom σ θ|≤δ*denom σ θ := by
  unfold denom
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ j,|(τ j*‖1-fourier 1 (θ j)‖^2)-(σ j*‖1-fourier 1 (θ j)‖^2)| := abs_sum_le_sum_abs _ _
    _ = ∑ j,|τ j-σ j| *‖1-fourier 1 (θ j)‖^2 := by
      apply Finset.sum_congr rfl
      intro j _
      rw [← sub_mul,abs_mul,abs_of_nonneg (sq_nonneg ‖1-fourier 1 (θ j)‖)]
    _ ≤ ∑ j,(δ*σ j)*‖1-fourier 1 (θ j)‖^2 :=
      Finset.sum_le_sum fun j _=>mul_le_mul_of_nonneg_right (hδ j) (sq_nonneg _)
    _ = _ := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _=>by ring

omit [Fact (0<T)] in
theorem denom_half_le {σ τ : ι→ℝ} (hτ : ∀ j,σ j/2≤τ j) (θ : ι→AddCircle T) :
    denom σ θ/2≤denom τ θ := by
  unfold denom
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro j _
  rw [show σ j*‖1-fourier 1 (θ j)‖^2/2=σ j/2*‖1-fourier 1 (θ j)‖^2 by ring]
  exact mul_le_mul_of_nonneg_right (hτ j) (sq_nonneg _)

omit [Fact (0<T)] in
/-- Relative variation of the Fourier multiplier when all diagonal coefficients change
by at most a relative amount δ and the new coefficients are at least half the old. -/
theorem norm_cutMul_sub_le {σ τ : ι→ℝ} (hσ : ∀ j,0<σ j) {δ : ℝ} (hδ₀ : 0≤δ)
    (hδ : ∀ j,|τ j-σ j|≤δ*σ j) (hτ : ∀ j,σ j/2≤τ j)
    (S : Set (ι→AddCircle T)) (j : ι) (θ : ι→AddCircle T) (hpos : θ∈S→0<denom σ θ) :
    ‖cutMul τ S j θ-cutMul σ S j θ‖≤4*δ*‖cutMul σ S j θ‖ := by
  by_cases hθ : θ∈S
  · let D := denom σ θ
    let D' := denom τ θ
    have hD : 0<D := hpos hθ
    have hD' : 0<D' := (half_pos hD).trans_le (denom_half_le hτ θ)
    have hhalf : D/2≤D' := denom_half_le hτ θ
    have hd := denom_sub_le hδ θ
    have heq : τ j/D'-σ j/D=(τ j-σ j)/D'+σ j*(D-D')/(D'*D) := by field_simp [hD.ne',hD'.ne']; ring
    have hr : |τ j/D'-σ j/D|≤4*δ*(σ j/D) := by
      rw [heq]
      calc
        _ ≤ |(τ j-σ j)/D'|+|σ j*(D-D')/(D'*D)| := abs_add_le _ _
        _ = |τ j-σ j|/D'+σ j*|D'-D|/(D'*D) := by
          rw [abs_div,abs_div,abs_mul,abs_of_pos hD',abs_of_pos (mul_pos hD' hD),
            abs_of_pos (hσ j),abs_sub_comm D D']
        _ ≤ (δ*σ j)/D'+σ j*(δ*D)/(D'*D) := by
          have hσj := (hσ j).le
          have hδj := hδ j
          gcongr
        _ = 2*δ*σ j/D' := by field_simp [hD.ne',hD'.ne']; ring
        _ ≤ 2*δ*σ j/(D/2) := div_le_div_of_nonneg_left (by have := hσ j; positivity) (by positivity) hhalf
        _ = _ := by ring
    rw [cutMul,cutMul,Set.indicator_of_mem hθ,Set.indicator_of_mem hθ]
    have ha : (τ j:ℂ)*(1-fourier 1 (θ j))/(D':ℂ)-(σ j:ℂ)*(1-fourier 1 (θ j))/(D:ℂ)=
        ((τ j/D'-σ j/D:ℝ):ℂ)*(1-fourier 1 (θ j)) := by
      push_cast
      ring
    have hb : (σ j:ℂ)*(1-fourier 1 (θ j))/(D:ℂ)=
        ((σ j/D:ℝ):ℂ)*(1-fourier 1 (θ j)) := by push_cast; ring
    change ‖(τ j:ℂ)*(1-fourier 1 (θ j))/(D':ℂ)-(σ j:ℂ)*(1-fourier 1 (θ j))/(D:ℂ)‖≤_
    rw [ha]
    change _≤4*δ*‖(σ j:ℂ)*(1-fourier 1 (θ j))/(D:ℂ)‖
    rw [hb,norm_mul,norm_mul,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_pos (div_pos (hσ j) hD),← mul_assoc]
    exact mul_le_mul_of_nonneg_right hr (norm_nonneg _)
  · simp [cutMul,Set.indicator_of_notMem hθ]

theorem norm_cutLp_sub_le {σ τ : ι→ℝ} (K : Cutoff σ T) (K' : Cutoff τ T)
    (hset : K.set=K'.set) (hσ : ∀ j,0<σ j) {δ : ℝ} (hδ₀ : 0≤δ)
    (hδ : ∀ j,|τ j-σ j|≤δ*σ j) (hτ : ∀ j,σ j/2≤τ j) (j : ι) :
    ‖cutLp K' j-cutLp K j‖≤4*δ*‖cutLp K j‖ := by
  have h := K.le_denom
  have hAE : ∀ᵐ θ ∂torusMeasure ι T, ‖(cutLp K' j-cutLp K j) θ‖≤4*δ*‖cutLp K j θ‖ := by
    filter_upwards [Lp.coeFn_sub (cutLp K' j) (cutLp K j),
      (memLp_cutMul _ K.measurableSet' K.bound_pos K.le_denom j 2).coeFn_toLp,
      (memLp_cutMul _ K'.measurableSet' K'.bound_pos K'.le_denom j 2).coeFn_toLp] with θ h₁ h₂ h₃
    change cutLp K j θ=cutMul σ K.set j θ at h₂
    change cutLp K' j θ=cutMul τ K'.set j θ at h₃
    rw [h₁,Pi.sub_apply,h₂,h₃,← hset]
    exact norm_cutMul_sub_le hσ hδ₀ hδ hτ K.set j θ (fun hθ=>K.bound_pos.trans_le (h θ hθ))
  have hc : ∀ᵐ θ ∂torusMeasure ι T, ‖(cutLp K' j-cutLp K j) θ‖≤‖((4*δ:ℝ) • cutLp K j) θ‖ := by
    filter_upwards [hAE,Lp.coeFn_smul (4*δ:ℝ) (cutLp K j)] with θ hθ hsm
    rw [hsm,Pi.smul_apply,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)]
    exact hθ
  exact (Lp.norm_le_norm_of_ae_le hc).trans_eq (by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)])

end OrientedLines.Analysis


namespace OrientedLines
open MeasureTheory Filter Finset Discrete Analysis
open scoped ENNReal NNReal RealInnerProductSpace
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem norm_streamEntryLineCoeffs_zero_le_of_relative
    (m m' : StreamMultipliers dfix (2*Real.pi)) (δ : ℝ) (_hδ : 0≤δ)
    (hre : ∀ a j,∀ᵐ ω ∂environmentLaw dfix,(multiplierField a (m a j) ω).im=0)
    (hrel : ∀ a j,‖m' a j-m a j‖≤δ*‖m a j‖) (k l : Axis) :
    ‖streamEntryLineCoeffs (m'-m) 0 k l‖≤δ*‖streamEntryLineCoeffs m 0 k l‖ := by
  unfold streamEntryLineCoeffs
  split_ifs with hk hl
  · have hx : transversePart k (0:Site 3)=0 := by rfl
    rw [hx,charMul_zero,charMul_zero,norm_multiplierLineCoeffs,norm_multiplierLineCoeffs,
      norm_realPartLp_eq _ (hre ⟨k,hk⟩ ⟨l,hl⟩),norm_multiplierField_eq]
    exact (norm_realPartLp_le _).trans (by rw [norm_multiplierField_eq]; exact hrel _ _)
  · simp
  · simp

theorem inner_streamEntryLineCoeffs_reverse_eq_zero
    (m : StreamMultipliers dfix (2*Real.pi)) (x : Site 3) (k l : Axis) :
    ⟪streamEntryLineCoeffs m x k l,streamEntryLineCoeffs m x l k⟫=0 := by
  unfold streamEntryLineCoeffs
  split_ifs with hk hkl hl hlk
  · apply inner_multiplierLineCoeffs_other_axis
    intro h
    exact hkl (congrArg Subtype.val h).symm
  all_goals simp

theorem norm_sq_streamLineCoeffs_eq_entries
    (m : StreamMultipliers dfix (2*Real.pi)) (x : Site 3) (k l : Axis) :
    ‖streamLineCoeffs m x k l‖^2=4*(‖streamEntryLineCoeffs m x l k‖^2+
      ‖streamEntryLineCoeffs m x k l‖^2) := by
  rw [streamLineCoeffs,norm_smul,Real.norm_eq_abs,abs_of_nonneg (by norm_num : (0:ℝ)≤2),
    mul_pow,norm_sub_sq_real,inner_streamEntryLineCoeffs_reverse_eq_zero]
  norm_num

theorem integral_multiplierPlaquette_change_sq_le
    (m m' : StreamMultipliers dfix (2*Real.pi)) (δ : ℝ) (hδ : 0≤δ)
    (hre : ∀ a j,∀ᵐ ω ∂environmentLaw dfix,(multiplierField a (m a j) ω).im=0)
    (hrel : ∀ a j,‖m' a j-m a j‖≤δ*‖m a j‖) (k l : Axis) :
    (∫ ω,(multiplierPlaquette (m'-m) ω 0 k l)^2 ∂environmentLaw dfix)≤
      δ^2*(∫ ω,(multiplierPlaquette m ω 0 k l)^2 ∂environmentLaw dfix) := by
  unfold multiplierPlaquette
  rw [integral_stationaryPlaquette_sq,integral_stationaryPlaquette_sq,
    norm_sq_streamLineCoeffs_eq_entries,norm_sq_streamLineCoeffs_eq_entries]
  have h₁ := pow_le_pow_left₀ (norm_nonneg _) (norm_streamEntryLineCoeffs_zero_le_of_relative m m' δ hδ hre hrel l k) 2
  have h₂ := pow_le_pow_left₀ (norm_nonneg _) (norm_streamEntryLineCoeffs_zero_le_of_relative m m' δ hδ hre hrel k l) 2
  rw [mul_pow] at h₁ h₂
  nlinarith

theorem streamBandVariance_change_le (m m' : StreamMultipliers dfix (2*Real.pi)) (δ : ℝ) (hδ : 0≤δ)
    (hre : ∀ a j,∀ᵐ ω ∂environmentLaw dfix,(multiplierField a (m a j) ω).im=0)
    (hrel : ∀ a j,‖m' a j-m a j‖≤δ*‖m a j‖) (p : Axis → ℝ) :
    streamBandVariance (m'-m) p≤δ^2*streamBandVariance m p := by
  unfold streamBandVariance
  simp_rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  apply Finset.sum_le_sum
  intro l _
  calc
    _ ≤ p l^2*(δ^2*(∫ ω,(multiplierPlaquette m ω 0 k l)^2 ∂environmentLaw dfix)) :=
      mul_le_mul_of_nonneg_left (integral_multiplierPlaquette_change_sq_le m m' δ hδ hre hrel k l) (sq_nonneg _)
    _ = _ := by ring
end OrientedLines


namespace OrientedLines
open MeasureTheory Filter Finset Discrete Analysis
open scoped ENNReal NNReal
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem norm_dyadicStreamBand_change_le {s t ν : ℝ} (hs : 0<s) (ht : 0<t) (hν : 0<ν)
    (hlo : 1/2≤t/s) (hhi : t/s≤2) (b : ℕ) (a : OrientedAxis 2) (j : {j : Axis // j≠a.1}) :
    ‖dyadicStreamBand (lineStreamDiagonal 2 t ν) (lineStreamDiagonal_pos ht hν) b a j-
      dyadicStreamBand (lineStreamDiagonal 2 s ν) (lineStreamDiagonal_pos hs hν) b a j‖≤
        8*|Real.log (t/s)| * ‖dyadicStreamBand (lineStreamDiagonal 2 s ν) (lineStreamDiagonal_pos hs hν) b a j‖ := by
  have hhalf : s/2≤t := by rw [le_div_iff₀ hs] at hlo; linarith
  let σ := lineStreamDiagonal 2 s ν
  let τ := lineStreamDiagonal 2 t ν
  let hσ := lineStreamDiagonal_pos (dfix:=2) hs hν
  let hτ := lineStreamDiagonal_pos (dfix:=2) ht hν
  let δ := 2*|Real.log (t/s)|
  have hδ : ∀ i, |τ a i-σ a i|≤δ*σ a i := by
    intro i
    dsimp [σ,τ,lineStreamDiagonal]
    split
    · exact abs_sub_le_two_log_ratio hs ht hlo hhi
    · rw [sub_self,abs_zero]; dsimp [δ]; positivity
  have hhalf' : ∀ i, σ a i/2≤τ a i := by
    intro i
    dsimp [σ,τ,lineStreamDiagonal]
    split <;> linarith
  change ‖dyadicStreamBand τ hτ b a j-dyadicStreamBand σ hσ b a j‖≤_
  have h₀ : 0≤δ := by dsimp [δ]; positivity
  cases b with
  | zero =>
    have h := norm_cutLp_sub_le (T:=2*Real.pi) (ballComplCutoff (hσ a) (show 0<(1:ℝ) by norm_num))
      (ballComplCutoff (hτ a) (show 0<(1:ℝ) by norm_num)) (by simp) (hσ a) h₀ hδ hhalf' j
    exact h.trans_eq (by dsimp [δ,σ,hσ,dyadicStreamBand,lineCutoffMultipliers]; ring)
  | succ b =>
    have hr : 0<(2:ℝ)⁻¹^(b+1) := by positivity
    have h := norm_cutLp_sub_le (T:=2*Real.pi) (annulusCutoff (hσ a) hr ((2:ℝ)⁻¹^b))
      (annulusCutoff (hτ a) hr ((2:ℝ)⁻¹^b)) (by simp only [annulusCutoff_set]) (hσ a) h₀ hδ hhalf' j
    exact h.trans_eq (by dsimp [δ,σ,hσ,dyadicStreamBand,lineAnnulusMultipliers]; ring)

/-- The weighted variance of each band of the change of stream. -/
theorem streamBandVariance_dyadic_change_two_le {s t ν : ℝ} (hs : 0<s) (ht : 0<t) (hν : 0<ν)
    (hνs : ν≤s) (hlo : 1/2≤t/s) (hhi : t/s≤2) (b : ℕ) (p : Axis → ℝ) :
    streamBandVariance
      (dyadicStreamBand (lineStreamDiagonal 2 t ν) (lineStreamDiagonal_pos ht hν) b-
       dyadicStreamBand (lineStreamDiagonal 2 s ν) (lineStreamDiagonal_pos hs hν) b)
      (fun i=>p i/Real.sqrt (if (i:ℕ)<2 then s else ν)) ≤
      (8*|Real.log (t/s)|)^2*(4*Real.pi*Real.log 5*(Real.sqrt (s*ν))⁻¹*(∑ i,p i^2)) := by
  refine (streamBandVariance_change_le _ _ _ (by positivity) (ae_im_dyadicStreamBand _ _ b)
    (norm_dyadicStreamBand_change_le hs ht hν hlo hhi b) _).trans ?_
  gcongr
  exact streamBandVariance_dyadic_two_le hs hν hνs b p

/-- The expected squared projection of the change of stream on a cube. -/
theorem exists_gauge_projection_constant :
    ∃ C : ℝ,0≤C ∧ ∀ (U : Box 3) (n N : ℕ), (∀ i,U.size i=n) → 2^N≤n →
      ∀ (s t ν : ℝ) (hs : 0<s) (ht : 0<t) (hν : 0<ν), ν≤s → 1/2≤t/s → t/s≤2 →
      ∀ p : Axis→ℝ,
      let m := dyadicStreamCutoff (lineStreamDiagonal 2 s ν) (lineStreamDiagonal_pos hs hν) N
      let m' := dyadicStreamCutoff (lineStreamDiagonal 2 t ν) (lineStreamDiagonal_pos ht hν) N
      let p₀ := fun i : Axis=>p i/Real.sqrt (if (i:ℕ)<2 then s else ν)
      ν⁻¹*(∫ ω,‖U.gradientProjection (U.weightedEdgeRestrict
        (U.streamOp (multiplierPlaquette (m'-m) ω) (constField p₀)))‖^2 ∂environmentLaw 2)≤
        C*|Real.log (t/s)| ^2*(Real.sqrt (s*ν))⁻¹*ν⁻¹*(∑ i,p i^2) := by
  obtain ⟨C₀,hC₀,hproj⟩ := exists_dyadicStreamChange_projection_constant (dfix:=2)
  refine ⟨(C₀*(2+Real.sqrt 2))^2*64*(4*Real.pi*Real.log 5),by positivity,?_⟩
  intro U n N hn hN s t ν hs ht hν hνs hlo hhi p
  dsimp only
  let σ := lineStreamDiagonal 2 s ν
  let τ := lineStreamDiagonal 2 t ν
  let hσ := lineStreamDiagonal_pos (dfix:=2) hs hν
  let hτ := lineStreamDiagonal_pos (dfix:=2) ht hν
  let p₀ := fun i : Axis=>p i/Real.sqrt (if (i:ℕ)<2 then s else ν)
  have hn₀ : 0<n := (pow_pos (by decide : 0<(2:ℕ)) N).trans_le hN
  let A := (8*|Real.log (t/s)|)^2*(4*Real.pi*Real.log 5*(Real.sqrt (s*ν))⁻¹*(∑ i,p i^2))
  have hA : 0≤A := by dsimp [A]; positivity
  have hv (b : ℕ) (_ : b∈range (N+1)) :
      streamBandVariance (dyadicStreamBand τ hτ b-dyadicStreamBand σ hσ b) p₀≤A :=
    streamBandVariance_dyadic_change_two_le hs ht hν hνs hlo hhi b p
  have hsum := sum_sqrt_dyadic_variance_le N hN _ A hv
  have h := (hproj U n hn hn₀ σ τ hσ hτ N p₀).trans (mul_le_mul_of_nonneg_left hsum hC₀)
  let E := ∫ ω,‖U.gradientProjection (U.weightedEdgeRestrict
        (U.streamOp (multiplierPlaquette (dyadicStreamCutoff τ hτ N-dyadicStreamCutoff σ hσ N) ω) (constField p₀)))‖^2 ∂environmentLaw 2
  have hE : 0≤E := integral_nonneg fun _=>sq_nonneg _
  have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg E) h 2
  rw [Real.sq_sqrt hE] at hsq
  change E≤(C₀*((2+Real.sqrt 2)*Real.sqrt A))^2 at hsq
  rw [mul_pow,mul_pow,Real.sq_sqrt hA] at hsq
  change ν⁻¹*E≤_
  exact (mul_le_mul_of_nonneg_left hsq (inv_nonneg.mpr hν.le)).trans_eq (by dsimp [A]; ring)

end OrientedLines
