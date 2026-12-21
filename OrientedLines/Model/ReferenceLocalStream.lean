module

public import OrientedLines.Model.ReferenceLineForms

/-! # The normalized local stream acting on the actual boundary correction -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

variable (d : ℕ) (hs : 0 < S) (hν : 0 < ν) (l n : ℕ)

/-- The annulus between inverse lengths 2^(-(l+n)) and 2^(-l). -/
noncomputable def referenceStream : StreamMultipliers d (2*Real.pi) :=
  lineAnnulusMultipliers (lineStreamDiagonal d S ν) (lineStreamDiagonal_pos hs hν)
    (by positivity : 0 < ((2:ℝ)^(l+n))⁻¹) ((2^l)⁻¹)

theorem referenceStream_eq_cutoff_sub :
    referenceStream d hs hν l n =
      dyadicStreamCutoff (lineStreamDiagonal d S ν) (lineStreamDiagonal_pos hs hν) (l+n) -
      dyadicStreamCutoff (lineStreamDiagonal d S ν) (lineStreamDiagonal_pos hs hν) l := by
  have hr : ((2:ℝ)^(l+n))⁻¹ ≤ (2^l)⁻¹ := by gcongr <;> norm_num
  apply eq_sub_of_add_eq
  rw [add_comm,referenceStream]
  have he (k : ℕ) : dyadicStreamCutoff (lineStreamDiagonal d S ν) (lineStreamDiagonal_pos hs hν) k =
      lineCutoffMultipliers (lineStreamDiagonal d S ν) (lineStreamDiagonal_pos hs hν)
        (by positivity : 0 < ((2:ℝ)^k)⁻¹) := by
    unfold dyadicStreamCutoff
    congr 1
    rw [inv_pow]
  rw [he,he]
  exact (lineCutoffMultipliers_eq_add_annulus (lineStreamDiagonal d S ν)
    (lineStreamDiagonal_pos hs hν) (by positivity) hr).symm

/-- The entrywise estimate (reference.band) on the entire annulus. -/
theorem reference_stream_coefficient_le (hd : d = 2 ∨ d = 3) (x : Lattice) (i j : Axis) :
    let a := lineWeights d S ν
    ‖streamLineCoeffs (referenceStream d hs hν l n) x i j‖^2/(a i*a j) ≤
      Real.pi^2 * meanStepB d S ν n := by
  let m := referenceStream d hs hν l n
  have he : ‖streamLineCoeffs m x i j‖^2 = ‖streamLineCoeffs m 0 i j‖^2 := by
    rw [norm_sq_streamLineCoeffs_eq,norm_sq_streamLineCoeffs_eq]
  have hr : ((2:ℝ)^(l+n))⁻¹ ≤ (2^l)⁻¹ := by gcongr <;> norm_num
  have hlog : Real.log (((2:ℝ)^l)⁻¹/((2:ℝ)^(l+n))⁻¹) = (n:ℝ)*Real.log 2 := by
    rw [inv_div_inv,log_dyadic_ratio]
  dsimp only
  rw [he]
  rcases hd with rfl|rfl
  · refine (norm_sq_streamLineCoeffs_annulus_two_normalized_le hs hν (by positivity) hr i j).trans_eq ?_
    rw [hlog,meanStepB,meanStepT,if_pos rfl]
    field_simp
  · simp only [lineWeights,if_pos i.isLt,if_pos j.isLt]
    refine (norm_sq_streamLineCoeffs_annulus_three_normalized_le hs hν (by positivity) hr i j).trans_eq ?_
    rw [hlog,meanStepB,meanStepT,if_neg (by decide : 3 ≠ 2)]
    field_simp

variable {d}

theorem integral_normalized_stream_of_lineForms (Q : Box 3) (hQ : 0 < Q.volume)
    (a : Axis → ℝ) (ha : ∀ i, 0 < a i) (m : StreamMultipliers d (2*Real.pi))
    (F : Environment d → Box.EdgeField 3) (hF : ∀ x i, IsLineForm (fun ω => F ω x i))
    {V : ℝ} (hV : 0 ≤ V)
    (hm : ∀ x i j, ‖streamLineCoeffs m x i j‖^2 / (a i*a j) ≤ V) :
    let G := fun ω x i => (Real.sqrt (a i))⁻¹ * Q.streamOp (multiplierPlaquette m ω) (F ω) x i
    let B := fun ω x i => Real.sqrt (a i)* F ω x i
    (∫ ω, Q.edgeInner (G ω) (G ω) ∂environmentLaw d) ≤
      864*V*(∫ ω, Q.edgeInner (B ω) (B ω) ∂environmentLaw d) := by
  intro G B
  choose b hb using hF
  let κ := fun ω x i j => lineField d (streamLineCoeffs m x i j) ω
  let f := fun ω x i => (0:ℝ)+lineField d (b x i) ω
  have hκ : ∀ᵐ ω ∂environmentLaw d, multiplierPlaquette m ω = κ ω := by
    filter_upwards [ae_all_iff.2 fun x => ae_all_iff.2 fun i =>
      ae_all_iff.2 fun j => ae_lineField_streamLineCoeffs m x i j] with ω h
    exact funext fun x => funext fun i => funext fun j => (h x i j).symm
  have hf : ∀ᵐ ω ∂environmentLaw d, F ω = f ω := by
    filter_upwards [ae_all_iff.2 fun x => ae_all_iff.2 (hb x)] with ω h
    exact funext fun x => funext fun i => (h x i).trans (zero_add _).symm
  have h := Q.integral_normalized_stream_le hQ a ha (streamLineCoeffs m)
    (fun _ _ => 0) b hV (fun p => hm _ _ _)
  norm_num only [Nat.cast_ofNat,show (96:ℝ)*3^2 = 864 by norm_num] at h
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · apply integral_congr_ae
    filter_upwards [hκ,hf] with ω h₁ h₂
    unfold G
    rw [h₁,h₂]
  · apply congrArg (864 * V * ·)
    apply integral_congr_ae
    filter_upwards [hf] with ω h₁
    unfold B
    rw [h₁]


variable (d) (U : Box 3) (p q : Axis → ℝ)

noncomputable def referenceDeltaF (ω : Environment d) : Box.EdgeField 3 :=
  (referenceTrialPair d U l (l+n) hs hν p q ω).1 - (dyadicReferencePair d l (l+n) hs hν p q ω).1

noncomputable def referenceLocalStreamError (Q : Box 3) (ω : Environment d) : Box.EdgeField 3 :=
  fun x i => (Real.sqrt (lineWeights d S ν i))⁻¹ *
    Q.streamOp (multiplierPlaquette (referenceStream d hs hν l n) ω)
      (referenceDeltaF d hs hν l n U p q ω) x i

/-- On each cell the normalized stream costs at most 864π²b times
the expected squared norm of the weighted gradient correction. -/
theorem reference_local_stream_le (hd : d = 2 ∨ d = 3) (Q : Box 3) (hQ : 0 < Q.volume) :
    let G := referenceLocalStreamError d hs hν l n U p q Q
    let B := fun ω => Box.mulHom (fun _ j => Real.sqrt (lineWeights d S ν j))
      (referenceDeltaF d hs hν l n U p q ω)
    (∫ ω, Q.edgeInner (G ω) (G ω) ∂environmentLaw d) ≤
      864*(Real.pi^2 * meanStepB d S ν n)*(∫ ω, Q.edgeInner (B ω) (B ω) ∂environmentLaw d) := by
  have hb : 0 ≤ meanStepB d S ν n := by
    have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have ht : 0 < meanStepT d S ν := by unfold meanStepT; split <;> positivity
    unfold meanStepB
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (mul_nonneg (by positivity) hlog.le)) hν.le) ht.le) (mul_pos Real.pi_pos hs).le
  exact integral_normalized_stream_of_lineForms Q hQ _ (lineWeights_pos d hs hν) _
    (referenceDeltaF d hs hν l n U p q) (isLineForm_referenceGradientDifference d hs hν p q U l (l+n))
    (by positivity : 0 ≤ Real.pi^2 * meanStepB d S ν n) (reference_stream_coefficient_le d hs hν l n hd)

end OrientedLines
