module

public import OrientedLines.Model.StreamBandDivergence
public import OrientedLines.Analysis.DyadicSums

/-! # Projection of a sum of Fourier bands -/

@[expose] public section

namespace OrientedLines.Discrete.Box
open Finset
variable {d : ℕ} (U : Box d)

theorem streamOp_sum_coeff {J : Type*} (s : Finset J)
    (κ : J → Site d → Fin d → Fin d → ℝ) (Q : Site d → Fin d → ℝ) :
    U.streamOp (∑ j∈s,κ j) Q=∑ j∈s,U.streamOp (κ j) Q := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    funext x i
    simp [streamOp,streamNum]
  | insert j s hj ih =>
    rw [Finset.sum_insert hj,Finset.sum_insert hj,U.streamOp_add_coeff,ih]

end OrientedLines.Discrete.Box

namespace OrientedLines
open Discrete MeasureTheory Filter Finset Analysis
open scoped ENNReal NNReal
variable {dfix : ℕ}
local notation "μ" => environmentLaw dfix
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem memLp_weightedEdgeRestrict (U : Box 3)
    (F : Environment dfix → Site 3 → Axis → ℝ)
    (hF : ∀ x i,MemLp (fun ω=>F ω x i) 2 μ) :
    MemLp (fun ω=>U.weightedEdgeRestrict (F ω)) 2 μ := by
  apply (memLp_two_iff_integrable_sq_norm
    (aestronglyMeasurable_weightedEdgeRestrict U F (fun x i=>(hF x i).1))).2
  simp_rw [U.norm_sq_weightedEdgeRestrict]
  have hI (e : Site 3 × Axis) : Integrable (fun ω=>U.edgeWeight e.1 e.2*(F ω e.1 e.2)^2) μ :=
    ((hF e.1 e.2).integrable_sq).const_mul _
  apply ((integrable_finsetSum U.edges (fun e _=>hI e)).div_const (U.volume:ℝ)).congr
  exact Eventually.of_forall fun ω=>by
    simp only [Box.edgeInner]
    congr 1
    exact Finset.sum_congr rfl fun e _=>by ring

theorem memLp_projectedMultiplierStream (U : Box 3) (m : StreamMultipliers dfix (2*Real.pi))
    (p : Axis → ℝ) :
    MemLp (fun ω=>U.gradientProjection (U.weightedEdgeRestrict
      (U.streamOp (multiplierPlaquette m ω) (constField p)))) 2 μ := by
  apply U.gradientProjection.comp_memLp'
  apply memLp_weightedEdgeRestrict
  intro x i
  have hh := (U.memLp_streamOp_constField_sub_streamFull (multiplierPlaquette m)
    (multiplierPlaquette_antisymm m) (memLp_multiplierPlaquette m) p x i).add
      (Box.memLp_streamFull_constField (multiplierPlaquette m) (memLp_multiplierPlaquette m) p x i)
  apply (memLp_congr_ae ?_).mp hh
  exact Eventually.of_forall fun ω=>by simp [Pi.add_apply]

/-- The orthogonal projection of a finite-cell Fourier stream in the environment L² space. -/
noncomputable def projectedMultiplierStreamLp (U : Box 3)
    (m : StreamMultipliers dfix (2*Real.pi)) (p : Axis → ℝ) : Lp U.EdgeSpace 2 μ :=
  (memLp_projectedMultiplierStream U m p).toLp _

theorem norm_sq_projectedMultiplierStreamLp (U : Box 3)
    (m : StreamMultipliers dfix (2*Real.pi)) (p : Axis → ℝ) :
    ‖projectedMultiplierStreamLp U m p‖^2 =
      ∫ ω,‖U.gradientProjection (U.weightedEdgeRestrict
        (U.streamOp (multiplierPlaquette m ω) (constField p)))‖^2 ∂μ := by
  rw [l2_norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [(memLp_projectedMultiplierStream U m p).coeFn_toLp] with ω hω
  rw [projectedMultiplierStreamLp,hω]

noncomputable def streamBandVariance (m : StreamMultipliers dfix (2*Real.pi)) (p : Axis → ℝ) : ℝ :=
  ∑ i,∑ j,(p j)^2*(∫ ω,(multiplierPlaquette m ω 0 i j)^2 ∂μ)

theorem streamBandVariance_nonneg (m : StreamMultipliers dfix (2*Real.pi)) (p : Axis → ℝ) :
    0≤streamBandVariance m p :=
  Finset.sum_nonneg fun _i _=>Finset.sum_nonneg fun _j _=>
    mul_nonneg (sq_nonneg _) (integral_nonneg fun _=>sq_nonneg _)

theorem projectedMultiplierStreamLp_eq_sum {J : Type*} (U : Box 3) (s : Finset J)
    (m : StreamMultipliers dfix (2*Real.pi)) (b : J → StreamMultipliers dfix (2*Real.pi))
    (p : Axis → ℝ)
    (hm : ∀ᵐ ω ∂μ,multiplierPlaquette m ω=∑ j∈s,multiplierPlaquette (b j) ω) :
    projectedMultiplierStreamLp U m p=∑ j∈s,projectedMultiplierStreamLp U (b j) p := by
  apply Lp.ext
  have hb (j : J) := (memLp_projectedMultiplierStream U (b j) p).coeFn_toLp
  have hh := ae_all_iff.2 (fun j : ↥s=>hb j.1)
  filter_upwards [(memLp_projectedMultiplierStream U m p).coeFn_toLp,
    Lp.coeFn_finsetSum s (fun j=>projectedMultiplierStreamLp U (b j) p),hh,hm] with ω h₁ h₂ h₃ h₄
  rw [projectedMultiplierStreamLp,h₁,h₄,U.streamOp_sum_coeff,map_sum,map_sum,h₂]
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j hj
  exact (h₃ ⟨j,hj⟩).symm

/-- Minkowski's inequality for a collection of divergence-free Fourier bands, in the
weighted edge inner product. -/
theorem exists_multiplierPlaquette_sum_projection_constant {J : Type*} :
    ∃ C : ℝ, 0≤C ∧ ∀ (U : Box 3) (n : ℕ), (∀ i,U.size i=n) → 0<n →
      ∀ (s : Finset J) (ρ : J → ℕ) (m : StreamMultipliers dfix (2*Real.pi))
      (b : J → StreamMultipliers dfix (2*Real.pi)) (p : Axis → ℝ),
      (∀ j∈s,0<ρ j) →
      (∀ j∈s,∀ a l,supportedOnBand (ρ j:ℝ) (b j a l)) →
      (∀ j∈s,∀ a l,∀ᵐ ω ∂μ,(multiplierField a (b j a l) ω).im=0) →
      (∀ j∈s,∀ᵐ ω ∂μ,adjDivFull (streamFull (multiplierPlaquette (b j) ω) (constField p)) 0=0) →
      (∀ᵐ ω ∂μ,multiplierPlaquette m ω=∑ j∈s,multiplierPlaquette (b j) ω) →
      Real.sqrt (∫ ω,‖U.gradientProjection (U.weightedEdgeRestrict
        (U.streamOp (multiplierPlaquette m ω) (constField p)))‖^2 ∂μ)≤
        C*∑ j∈s,Real.sqrt ((ρ j:ℝ)/n)*Real.sqrt (streamBandVariance (b j) p) := by
  obtain ⟨C₀,hC₀,hband⟩ := exists_multiplierPlaquette_band_projection_constant (dfix:=dfix)
  refine ⟨Real.sqrt C₀,Real.sqrt_nonneg _,fun U n hn hn₀ s ρ m b p hρ hsup hre hdiv hm=>?_⟩
  rw [← norm_sq_projectedMultiplierStreamLp,Real.sqrt_sq (norm_nonneg _),
    projectedMultiplierStreamLp_eq_sum U s m b p hm]
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro j hj
  have h := hband U n (ρ j) hn hn₀ (hρ j hj) (b j) p (hsup j hj) (hre j hj) (hdiv j hj)
  rw [← norm_sq_projectedMultiplierStreamLp] at h
  change ‖projectedMultiplierStreamLp U (b j) p‖^2≤C₀*(ρ j:ℝ)/n*streamBandVariance (b j) p at h
  have hh := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (norm_nonneg _),show C₀*(ρ j:ℝ)/n*streamBandVariance (b j) p=
    C₀*(((ρ j:ℝ)/n)*streamBandVariance (b j) p) by ring,
    Real.sqrt_mul hC₀,Real.sqrt_mul (by positivity)] at hh
  exact hh.trans_eq (by ring)

end OrientedLines

namespace OrientedLines
open MeasureTheory Filter Finset Discrete Analysis
open scoped ENNReal NNReal
variable {dfix : ℕ}
local notation "μ" => environmentLaw dfix
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable (σ τ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
variable (hσ : ∀ i j,0<σ i j) (hτ : ∀ i j,0<τ i j)

/-- Number the initial band by zero and shrinking annuli by positive integers. -/
noncomputable def dyadicStreamBand : ℕ → StreamMultipliers dfix (2*Real.pi)
  | 0 => lineCutoffMultipliers σ hσ (show 0<(1:ℝ) by norm_num)
  | b+1 => lineAnnulusMultipliers σ hσ (show 0<(2:ℝ)⁻¹^(b+1) by positivity) ((2:ℝ)⁻¹^b)

noncomputable def dyadicStreamCutoff (N : ℕ) : StreamMultipliers dfix (2*Real.pi) :=
  lineCutoffMultipliers σ hσ (show 0<(2:ℝ)⁻¹^N by positivity)

theorem supportedOnBand_dyadicStreamBand (b : ℕ) (a : OrientedAxis dfix) (j : {j : Axis // j≠a.1}) :
    supportedOnBand ((2:ℝ)^b) (dyadicStreamBand σ hσ b a j) := by
  cases b with
  | zero => simpa [dyadicStreamBand] using supportedOnBand_lineCutoffMultipliers_one σ hσ a j
  | succ b =>
    have h : (2:ℝ)/(2^(b+1))=2⁻¹^b := by rw [pow_succ,inv_pow]; field_simp
    simpa only [dyadicStreamBand, h, inv_pow] using
      supportedOnBand_lineAnnulusMultipliers σ hσ ((2:ℝ)^(b+1)) (by positivity) a j

theorem ae_im_dyadicStreamBand (b : ℕ) (a : OrientedAxis dfix) (j : {j : Axis // j≠a.1}) :
    ∀ᵐ ω ∂μ,(multiplierField a (dyadicStreamBand σ hσ b a j) ω).im=0 := by
  cases b with
  | zero => exact ae_im_lineCutoffMultipliers σ hσ _ a j
  | succ b => exact ae_im_lineAnnulusMultipliers σ hσ _ _ a j

theorem ae_dyadicStreamCutoff_eq_sum (N : ℕ) :
    ∀ᵐ ω ∂μ,multiplierPlaquette (dyadicStreamCutoff σ hσ N) ω =
      ∑ b∈range (N+1), multiplierPlaquette (dyadicStreamBand σ hσ b) ω := by
  have h := ae_all_iff.2 (fun x=>ae_all_iff.2 fun k=>ae_all_iff.2 fun l=>
    ae_stationaryPlaquette_dyadic_sum σ hσ N x k l)
  filter_upwards [h] with ω hω
  funext x k l
  simp only [Finset.sum_apply, Finset.sum_range_succ']
  rw [add_comm]
  exact hω x k l

theorem ae_div_dyadicStreamBand_free (p : Axis → ℝ) (hp : ∀ i : Axis,(i:ℕ)<dfix → p i=0)
    (b : ℕ) :
    ∀ᵐ ω ∂μ,adjDivFull (streamFull (multiplierPlaquette (dyadicStreamBand σ hσ b) ω) (constField p)) 0=0 := by
  cases b with
  | zero =>
    exact ae_div_multiplierPlaquette_cutoff_free σ
      (fun i=>ballComplCutoff (hσ i) (show 0<(1:ℝ) by norm_num)) p hp
  | succ b =>
    exact ae_div_multiplierPlaquette_cutoff_free σ
      (fun i=>annulusCutoff (hσ i) (show 0<(2:ℝ)⁻¹^(b+1) by positivity) ((2:ℝ)⁻¹^b)) p hp

theorem ae_div_dyadicStreamBand_change (p : Axis → ℝ) (b : ℕ) :
    ∀ᵐ ω ∂μ,adjDivFull (streamFull
      (multiplierPlaquette (dyadicStreamBand τ hτ b-dyadicStreamBand σ hσ b) ω) (constField p)) 0=0 := by
  cases b with
  | zero =>
    exact ae_div_multiplierPlaquette_cutoff_change σ τ
      (fun i=>ballComplCutoff (hσ i) (show 0<(1:ℝ) by norm_num))
      (fun i=>ballComplCutoff (hτ i) (show 0<(1:ℝ) by norm_num)) (fun i=>by simp) p
  | succ b =>
    exact ae_div_multiplierPlaquette_cutoff_change σ τ
      (fun i=>annulusCutoff (hσ i) (show 0<(2:ℝ)⁻¹^(b+1) by positivity) ((2:ℝ)⁻¹^b))
      (fun i=>annulusCutoff (hτ i) (show 0<(2:ℝ)⁻¹^(b+1) by positivity) ((2:ℝ)⁻¹^b)) (fun i=>by simp) p

theorem ae_dyadicStreamCutoff_change_eq_sum (N : ℕ) :
    ∀ᵐ ω ∂μ,multiplierPlaquette (dyadicStreamCutoff τ hτ N-dyadicStreamCutoff σ hσ N) ω =
      ∑ b∈range (N+1), multiplierPlaquette (dyadicStreamBand τ hτ b-dyadicStreamBand σ hσ b) ω := by
  have h := ae_all_iff.2 (fun b=>ae_multiplierPlaquette_sub (dyadicStreamBand τ hτ b) (dyadicStreamBand σ hσ b))
  filter_upwards [ae_multiplierPlaquette_sub (dyadicStreamCutoff τ hτ N) (dyadicStreamCutoff σ hσ N),
    ae_dyadicStreamCutoff_eq_sum τ hτ N,ae_dyadicStreamCutoff_eq_sum σ hσ N,h] with ω h₁ h₂ h₃ h₄
  rw [h₁,h₂,h₃,← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun b _=> (h₄ b).symm

theorem exists_dyadicStream_projection_constant :
    ∃ C : ℝ, 0≤C ∧ ∀ (U : Box 3) (n : ℕ), (∀ i,U.size i=n) → 0<n →
      ∀ (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ) (hσ : ∀ i j,0<σ i j)
      (N : ℕ) (p : Axis → ℝ), (∀ b : ℕ, b∈range (N+1) → ∀ᵐ ω ∂μ,adjDivFull
        (streamFull (multiplierPlaquette (dyadicStreamBand σ hσ b) ω) (constField p)) 0=0) →
      Real.sqrt (∫ ω,‖U.gradientProjection (U.weightedEdgeRestrict
        (U.streamOp (multiplierPlaquette (dyadicStreamCutoff σ hσ N) ω) (constField p)))‖^2 ∂μ)≤
        C*∑ b∈range (N+1),Real.sqrt ((2:ℝ)^b/n)*Real.sqrt (streamBandVariance (dyadicStreamBand σ hσ b) p) := by
  obtain ⟨C,hC,h⟩ := exists_multiplierPlaquette_sum_projection_constant (dfix:=dfix) (J:=ℕ)
  refine ⟨C,hC,fun U n hn hn₀ σ hσ N p hp=>?_⟩
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    h U n hn hn₀ (range (N+1)) (fun b=>2^b) (dyadicStreamCutoff σ hσ N) (dyadicStreamBand σ hσ) p
      (fun b _=>by positivity)
      (fun b _ a j=>by simpa only [Nat.cast_pow,Nat.cast_ofNat] using supportedOnBand_dyadicStreamBand σ hσ b a j)
      (fun b _=>ae_im_dyadicStreamBand σ hσ b)
      hp
      (ae_dyadicStreamCutoff_eq_sum σ hσ N)

theorem exists_dyadicStreamFree_projection_constant :
    ∃ C : ℝ, 0≤C ∧ ∀ (U : Box 3) (n : ℕ), (∀ i,U.size i=n) → 0<n →
      ∀ (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ) (hσ : ∀ i j,0<σ i j)
      (N : ℕ) (p : Axis → ℝ), (∀ i : Axis,(i:ℕ)<dfix → p i=0) →
      Real.sqrt (∫ ω,‖U.gradientProjection (U.weightedEdgeRestrict
        (U.streamOp (multiplierPlaquette (dyadicStreamCutoff σ hσ N) ω) (constField p)))‖^2 ∂μ)≤
        C*∑ b∈range (N+1),Real.sqrt ((2:ℝ)^b/n)*Real.sqrt (streamBandVariance (dyadicStreamBand σ hσ b) p) := by
  obtain ⟨C,hC,h⟩ := exists_dyadicStream_projection_constant (dfix:=dfix)
  exact ⟨C,hC,fun U n hn hn₀ σ hσ N p hp=>h U n hn hn₀ σ hσ N p
    (fun b _=>ae_div_dyadicStreamBand_free σ hσ p hp b)⟩

theorem exists_dyadicStreamChange_projection_constant :
    ∃ C : ℝ, 0≤C ∧ ∀ (U : Box 3) (n : ℕ), (∀ i,U.size i=n) → 0<n →
      ∀ (σ τ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
      (hσ : ∀ i j,0<σ i j) (hτ : ∀ i j,0<τ i j) (N : ℕ) (p : Axis → ℝ),
      Real.sqrt (∫ ω,‖U.gradientProjection (U.weightedEdgeRestrict
        (U.streamOp (multiplierPlaquette (dyadicStreamCutoff τ hτ N-dyadicStreamCutoff σ hσ N) ω) (constField p)))‖^2 ∂μ)≤
        C*∑ b∈range (N+1),Real.sqrt ((2:ℝ)^b/n)*Real.sqrt (streamBandVariance
          (dyadicStreamBand τ hτ b-dyadicStreamBand σ hσ b) p) := by
  obtain ⟨C,hC,h⟩ := exists_multiplierPlaquette_sum_projection_constant (dfix:=dfix) (J:=ℕ)
  refine ⟨C,hC,fun U n hn hn₀ σ τ hσ hτ N p=>?_⟩
  simpa only [Nat.cast_pow,Nat.cast_ofNat] using
    h U n hn hn₀ (range (N+1)) (fun b=>2^b)
      (dyadicStreamCutoff τ hτ N-dyadicStreamCutoff σ hσ N)
      (fun b=>dyadicStreamBand τ hτ b-dyadicStreamBand σ hσ b) p
      (fun b _=>by positivity)
      (fun b _ a j=>by
        change supportedOnBand ((2^b:ℕ):ℝ) (dyadicStreamBand τ hτ b a j-dyadicStreamBand σ hσ b a j)
        simpa only [Nat.cast_pow,Nat.cast_ofNat] using (supportedOnBand_sub (supportedOnBand_dyadicStreamBand τ hτ b a j)
          (supportedOnBand_dyadicStreamBand σ hσ b a j)))
      (fun b _ a j=>by
        change ∀ᵐ ω ∂μ,(multiplierField a ((dyadicStreamBand τ hτ b a j)-(dyadicStreamBand σ hσ b a j)) ω).im=0
        rw [multiplierField_sub]
        exact ae_im_complexLp_sub _ _ (ae_im_dyadicStreamBand τ hτ b a j) (ae_im_dyadicStreamBand σ hσ b a j))
      (fun b _=>ae_div_dyadicStreamBand_change σ τ hσ hτ p b)
      (ae_dyadicStreamCutoff_change_eq_sum σ τ hσ hτ N)

end OrientedLines

namespace OrientedLines
open Finset
theorem sum_sqrt_dyadic_le {n : ℕ} (N : ℕ) (hn : 2^N≤n) :
    ∑ b∈range (N+1),Real.sqrt ((2:ℝ)^b/n) ≤ 2+Real.sqrt 2 := by
  rw [← Finset.sum_range_reflect]; simp only [Nat.add_sub_cancel]
  have h (b : ℕ) (hb : b∈range (N+1)) : (2:ℝ)^(N-b)/n≤
      ((2:ℝ)^N/2^b)/2^N := by
    have hb' : b≤N := by simpa [Nat.lt_succ_iff] using hb
    have hn' : (2:ℝ)^N≤n := by exact_mod_cast hn
    rw [pow_sub₀ (2:ℝ) (by norm_num) hb', ← div_eq_mul_inv]
    gcongr
  refine (Finset.sum_le_sum fun b hb=>Real.sqrt_le_sqrt (h b hb)).trans ?_
  exact sum_sqrt_ratio_le (R := (2:ℝ)^N) (by positivity) (N+1)

theorem sum_sqrt_dyadic_variance_le {n : ℕ} (N : ℕ) (hn : 2^N≤n)
    (S : ℕ → ℝ) (A : ℝ) (hS : ∀ b∈range (N+1),S b≤A) :
    ∑ b∈range (N+1),Real.sqrt ((2:ℝ)^b/n)*Real.sqrt (S b) ≤
      (2+Real.sqrt 2)*Real.sqrt A := by
  calc
    _ ≤ ∑ b∈range (N+1),Real.sqrt ((2:ℝ)^b/n)*Real.sqrt A :=
      Finset.sum_le_sum fun b hb=>mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hS b hb)) (Real.sqrt_nonneg _)
    _ = (∑ b∈range (N+1),Real.sqrt ((2:ℝ)^b/n))*Real.sqrt A := by rw [Finset.sum_mul]
    _ ≤ _ := mul_le_mul_of_nonneg_right (sum_sqrt_dyadic_le N hn) (Real.sqrt_nonneg _)
end OrientedLines
