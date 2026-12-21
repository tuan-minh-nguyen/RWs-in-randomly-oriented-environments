module

public import OrientedLines.Model.ReferenceGradientBoundary
public import OrientedLines.Model.ReferenceDecomposition

/-! # Summing the dyadic boundary corrections in Lemma 4.6 -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S ν : ℝ}

local notation "μ" => environmentLaw dfix

/-- Minkowski's inequality suffices here since the square roots of the
boundary fractions are summable on dyadic scales. -/
theorem integral_dyadic_errors_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (l N : ℕ) (F : ℕ → Environment dfix → H) (hF : ∀ k, MemLp (F k) 2 μ)
    {A : ℝ} (hA : 0 ≤ A) (h : ∀ k ∈ Finset.Ioc l N,
      (∫ ω, ‖F k ω‖^2 ∂μ) ≤ (2:ℝ)^k / (2:ℝ)^N * A) :
    (∫ ω, ‖∑ k ∈ Finset.Ioc l N, F k ω‖^2 ∂μ) ≤ (2 + Real.sqrt 2)^2 * A := by
  let s := Finset.Ioc l N
  let V := fun k => (hF k).toLp (F k)
  have he : (∫ ω, ‖∑ k ∈ s, F k ω‖^2 ∂μ) = ‖∑ k ∈ s, V k‖^2 := by
    rw [l2_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [Lp.coeFn_finsetSum s V,ae_all_iff.2 fun k => (hF k).coeFn_toLp] with ω h₁ h₂
    rw [h₁,Finset.sum_apply]
    simp only [V,h₂]
  have hV (k : ℕ) (hk : k ∈ s) : ‖V k‖ ≤ Real.sqrt ((2:ℝ)^k / 2^N) * Real.sqrt A := by
    have he' : ‖V k‖^2 = ∫ ω, ‖F k ω‖^2 ∂μ := by
      rw [l2_norm_sq_eq_integral]
      exact integral_congr_ae ((hF k).coeFn_toLp.mono fun ω hω => congrArg (fun t : H => ‖t‖^2) hω)
    have hx := Real.sqrt_le_sqrt (he'.trans_le (h k hk))
    rwa [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul (by positivity)] at hx
  have hS : (∑ k ∈ s, Real.sqrt ((2:ℝ)^k/2^N)) ≤ 2 + Real.sqrt 2 := by
    have hsub : s ⊆ range (N+1) := fun k hk =>
      mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Ioc.mp hk).2)
    have hsum := sum_sqrt_dyadic_le (n:=2^N) N le_rfl
    push_cast at hsum
    exact (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans hsum
  rw [he]
  have hsum := norm_sum_le_of_norm_le s V _ hV
  rw [← Finset.sum_mul] at hsum
  exact (pow_le_pow_left₀ (norm_nonneg _) (hsum.trans
    (mul_le_mul_of_nonneg_right hS (Real.sqrt_nonneg _))) 2).trans_eq (by
      rw [mul_pow,Real.sq_sqrt hA])

variable (U : Box 3) (hs : 0 < S) (hν : 0 < ν) (p q : Axis → ℝ)

noncomputable def bandFluxField (k : ℕ) (ω : Environment dfix) : Box.EdgeField 3 :=
  fun x j => bandFlux dfix hs hν p k j (translate x ω)

noncomputable def bandGradientError (k : ℕ) (ω : Environment dfix) : U.EdgeSpace :=
  U.weightedEdgeRestrict (referenceGradientError U (2^k) (lineWeights dfix S ν)
    (bandCorrector dfix hs hν q k) ω)

noncomputable def bandFluxError (k : ℕ) (ω : Environment dfix) : U.EdgeSpace :=
  -U.gradientProjection (U.weightedEdgeRestrict (bandFluxField hs hν p k ω))

theorem memLp_bandGradientError (k : ℕ) :
    MemLp (bandGradientError (dfix:=dfix) U hs hν q k) 2 μ :=
  memLp_weightedEdgeRestrict U _ (memLp_referenceGradientError _ _ _ _)

theorem memLp_bandFluxError (k : ℕ) : MemLp (bandFluxError (dfix:=dfix) U hs hν p k) 2 μ := by
  have h : MemLp (fun ω => U.gradientProjection (U.weightedEdgeRestrict
      (bandFluxField hs hν p k ω))) 2 μ := by
    apply U.gradientProjection.comp_memLp'
    apply memLp_weightedEdgeRestrict
    intro x j
    exact (Lp.memLp _).ae_eq (coeFn_transLp x (bandFlux dfix hs hν p k j))
  exact h.neg


private theorem dyadic_band_ge_two {l N k : ℕ} (hk : k ∈ Finset.Ioc l N) :
    2 ≤ (2:ℕ)^k := by
  have hk' := (Finset.mem_Ioc.mp hk).1
  simpa using Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ k by omega)

private theorem gradient_sum_bound (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : Box 3) (l N : ℕ), (∀ i, Q.size i = 2^N) →
      ∀ {s v : ℝ} (h₁ : 0 < s) (h₂ : 0 < v), v ≤ s → (d = 2 ∨ d = 3) →
      ∀ q : Axis → ℝ, (∑ j, q j^2) ≤ 1 →
      (∫ ω, ‖∑ k ∈ Finset.Ioc l N, bandGradientError Q h₁ h₂ q k ω‖^2 ∂environmentLaw d) ≤
        C * meanStepT d s v := by
  obtain ⟨C,hC,hg⟩ := exists_reference_gradient_boundary_constant d
  refine ⟨(2+Real.sqrt 2)^2*C,by positivity,?_⟩
  intro Q l N hn s v h₁ h₂ hsν hd W hq
  have ht : 0 < meanStepT d s v := by unfold meanStepT; split <;> positivity
  rw [mul_assoc]
  apply integral_dyadic_errors_le l N _ (memLp_bandGradientError Q h₁ h₂ W) (by positivity)
  intro k hk
  have h := hg Q (2^N) (2^k) hn (by positivity) (dyadic_band_ge_two hk) h₁ h₂ hsν hd W hq
  dsimp only at h
  simp only [Nat.cast_pow,Nat.cast_ofNat] at h
  unfold bandGradientError bandCorrector
  exact h.trans_eq (by ring)

private noncomputable def bandProjectionEnergy (d : ℕ) (Q : Box 3)
    {s v : ℝ} (h₁ : 0 < s) (h₂ : 0 < v) (P : Axis → ℝ) (w : ℝ) (hw : 0 < w) : ℝ :=
  let V := referenceFluxLp (referenceCutoffs d h₁ h₂ (inv_pos.mpr hw) (2/w))
    (referenceGradientData d s v P)
  ∫ ω, ‖Q.gradientProjection (Q.weightedEdgeRestrict
    (fun x j => V j (translate x ω)))‖^2 ∂environmentLaw d

private theorem flux_band_eq (d : ℕ) (Q : Box 3)
    {s v : ℝ} (h₁ : 0 < s) (h₂ : 0 < v) (P : Axis → ℝ) (k : ℕ) :
    (∫ ω, ‖bandFluxError Q h₁ h₂ P k ω‖^2 ∂environmentLaw d) =
      bandProjectionEnergy d Q h₁ h₂ P ((2^k : ℕ):ℝ) (by positivity) := by
  simp only [Nat.cast_pow,Nat.cast_ofNat,bandFluxError,norm_neg]
  rfl

private theorem flux_sum_bound (d : ℕ) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ (Q : Box 3) (l N : ℕ), (∀ i, Q.size i = 2^N) →
      ∀ {s v : ℝ} (h₁ : 0 < s) (h₂ : 0 < v), v ≤ s → (d = 2 ∨ d = 3) →
      ∀ p : Axis → ℝ, (∑ j, p j^2) ≤ 1 →
      (∫ ω, ‖∑ k ∈ Finset.Ioc l N, bandFluxError Q h₁ h₂ p k ω‖^2 ∂environmentLaw d) / v ≤
        D * meanStepT d s v := by
  obtain ⟨D,hD,hv⟩ := exists_reference_band_projection_constant d
  refine ⟨(2+Real.sqrt 2)^2*D,by positivity,?_⟩
  intro Q l N hn s v h₁ h₂ hsν hd P hp
  have ht : 0 < meanStepT d s v := by unfold meanStepT; split <;> positivity
  rw [div_le_iff₀ h₂,mul_assoc,mul_assoc]
  apply integral_dyadic_errors_le l N _ (memLp_bandFluxError Q h₁ h₂ P) (by positivity)
  intro k hk
  have h : bandProjectionEnergy d Q h₁ h₂ P ((2^k:ℕ):ℝ) (by positivity) / v ≤
      D*((2^k:ℕ):ℝ)/((2^N:ℕ):ℝ)*meanStepT d s v :=
    hv Q (2^N) (2^k) hn (by positivity) (dyadic_band_ge_two hk) h₁ h₂ hsν hd P hp
  rw [flux_band_eq]
  refine ((div_le_iff₀ h₂).mp h).trans_eq ?_
  push_cast
  ring

theorem exists_reference_boundary_sum_constant (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : Box 3) (l N : ℕ), (∀ i, Q.size i = 2^N) →
      ∀ {s v : ℝ} (h₁ : 0 < s) (h₂ : 0 < v), v ≤ s → (d = 2 ∨ d = 3) →
      ∀ p q : Axis → ℝ, (∑ j, p j^2) ≤ 1 → (∑ j, q j^2) ≤ 1 →
      (∫ ω, ‖∑ k ∈ Finset.Ioc l N, bandGradientError Q h₁ h₂ q k ω‖^2 ∂environmentLaw d) +
      (∫ ω, ‖∑ k ∈ Finset.Ioc l N, bandFluxError Q h₁ h₂ p k ω‖^2 ∂environmentLaw d) / v ≤
        C * meanStepT d s v := by
  obtain ⟨C,hC,hg⟩ := gradient_sum_bound d
  obtain ⟨D,hD,hv⟩ := flux_sum_bound d
  refine ⟨C+D,by positivity,?_⟩
  intro Q l N hn s v h₁ h₂ hsν hd P W hp hq
  rw [add_mul]
  exact add_le_add (hg Q l N hn h₁ h₂ hsν hd W hq) (hv Q l N hn h₁ h₂ hsν hd P hp)

end OrientedLines
