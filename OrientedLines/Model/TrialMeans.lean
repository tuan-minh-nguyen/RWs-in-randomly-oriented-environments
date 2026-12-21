module

public import OrientedLines.Model.RectangleProjection

/-! # The canonical mean, squared potential and flux shift on translated cells -/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter Matrix
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

namespace Discrete.Box

variable (U : Box 3) (hU : 0 < U.volume) {ν : ℝ} (hν : 0 < ν)
  (m : StreamMultipliers dfix (2*Real.pi)) (a : Axis → ℝ)

/-- The defect δ of the normalized mean gradient block in Section 4. -/
noncomputable def meanGradientDefect : ℝ :=
  let B : Matrix Axis Axis ℝ := Matrix.of fun i j =>
    U.meanCoarseBil (environmentLaw dfix) hU (fun _ _ => hν) (multiplierPlaquette m)
      (Pi.single i 1,0) (Pi.single j 1,0)
  let Δ := Matrix.diagonal fun i => (Real.sqrt (a i))⁻¹
  (Δ * B * Δ - 1).trace

/-- The canonical identities and lower bound from Section 2 at the fine cutoff. -/
def CanonicalMean : Prop :=
  let A := U.meanCoarseBil (environmentLaw dfix) hU (fun _ _ => hν) (multiplierPlaquette m)
  (∀ P Q : Datum 3, A P Q = A (P.1,0) (Q.1,0) + ∑ i, (a i)⁻¹ * (P.2 i * Q.2 i)) ∧
  ∀ p : Axis → ℝ, (∑ i, a i * (p i)^2) ≤ A (p,0) (p,0)

theorem meanCoarseBil_multiplier_eq_of_size_eq (V : Box 3) (hV : 0 < V.volume)
    (hsize : U.size = V.size) :
    V.meanCoarseBil (environmentLaw dfix) hV (fun _ _ => hν) (multiplierPlaquette m) =
    U.meanCoarseBil (environmentLaw dfix) hU (fun _ _ => hν) (multiplierPlaquette m) := by
  generalize ht : V.corner - U.corner = t
  have he : U.shifted t = V := by rw [← ht]; exact U.shifted_eq_of_size_eq V hsize
  clear ht
  subst V
  funext P Q
  have h (ω : Environment dfix) :
      (U.shifted t).coarseBil hV (fun _ _ => hν) (multiplierPlaquette m ω) P Q =
        U.coarseBil hU (fun _ _ => hν) (multiplierPlaquette m (translate t ω)) P Q := by
    rw [Box.coarseBil_polarization,Box.coarseBil_polarization]
    have hκ : (fun x i j => multiplierPlaquette m ω (siteShift t x) i j) =
        multiplierPlaquette m (translate t ω) := funext fun x => funext fun i =>
      funext fun j => multiplierPlaquette_shift m t ω x i j
    simp_rw [U.coarseForm_shift t hU,hκ]
  unfold meanCoarseBil
  simp_rw [h]
  have hτ : MeasurePreserving (translateMeasurableEquiv t) (environmentLaw dfix) (environmentLaw dfix) :=
    measurePreserving_translate t
  exact hτ.integral_comp'
    (fun ω => U.coarseBil hU (fun _ _ => hν) (multiplierPlaquette m ω) P Q)

theorem canonicalMean_of_size_eq (V : Box 3) (hV : 0 < V.volume) (hsize : U.size = V.size)
    (hc : U.CanonicalMean hU hν m a) :
    V.CanonicalMean hV hν m a ∧ V.meanGradientDefect hV hν m a = U.meanGradientDefect hU hν m a := by
  unfold CanonicalMean meanGradientDefect
  rw [U.meanCoarseBil_multiplier_eq_of_size_eq hU hν m V hV hsize]
  exact ⟨hc,rfl⟩

end Discrete.Box

/-- The constant multiplying the reciprocal scale in the sum of the six
potential bounds of Lemma 4.3. -/
noncomputable def potentialBoundConstant (c : ℝ) : ℝ :=
  30 + 2688*(2/c)*(3*(2/c)+3*(2/c)^2+884736*(2/c)*(2+Real.pi^2))

theorem integral_potentialMass_canonical (Q : Box 3) (hQ : 0 < Q.volume)
    (R : ℕ) (hR : 1 ≤ R) (hsize : ∀ i, Q.size i = R) {c S ν : ℝ}
    (hc : 0 < c) (hν : 3 ≤ ν) (hS : ν ≤ S) (hr : c*S^(3/2:ℝ) ≤ 1+Real.log (R:ℝ)) :
    let hν₀ := (by linarith : 0 < ν)
    let a := fun i : Axis => if i.val < dfix then S else ν
    let σ := lineStreamDiagonal dfix S ν
    let hσ := lineStreamDiagonal_pos (dfix:=dfix) (by linarith : 0 < S) hν₀
    let m := lineCutoffMultipliers σ hσ (inv_pos.mpr (by positivity : 0 < (R:ℝ)))
    Q.CanonicalMean hQ hν₀ m a →
      0 ≤ Q.meanGradientDefect hQ hν₀ m a ∧
      (∫ ω, Q.potentialMass hQ hν₀ (multiplierPlaquette m ω) a R ∂environmentLaw dfix) ≤
        20 * Q.meanGradientDefect hQ hν₀ m a / ν + potentialBoundConstant c / S := by
  intro hν₀ a σ hσ m hcan
  have ha (i : Axis) : 1 ≤ a i := by unfold a; split <;> linarith
  have hσ₁ (i j) : 1 ≤ σ i j := ha _
  have hs (i j) : σ i j ≤ S := by unfold σ lineStreamDiagonal; split <;> linarith
  exact integral_normalizedBasisP_potential_sum_le Q R hR hsize hQ σ hc hσ₁ hs hν hS hr
    (canonical_flux_normalized Q hQ hν₀ m a (fun i => zero_lt_one.trans_le (ha i)) hcan.1)

theorem integral_bandShift_dyadic_le (Q : Box 3) (hQ : 0 < Q.volume) (N n : ℕ)
    {S ν : ℝ} (hν : 3 ≤ ν) (hS : ν ≤ S) (hd : dfix = 2 ∨ dfix = 3)
    (p : Axis → ℝ) (hp : ∑ i, (p i)^2 ≤ 1) :
    let a := fun i : Axis => if i.val < dfix then S else ν
    let σ := lineStreamDiagonal dfix S ν
    let hσ := lineStreamDiagonal_pos (dfix:=dfix) (by linarith : 0 < S) (by linarith : 0 < ν)
    let m := dyadicStreamCutoff σ hσ (N+n) - dyadicStreamCutoff σ hσ N
    let b := 2*((n:ℝ)*Real.log 2)*ν*meanStepT dfix S ν/(Real.pi*S)
    (∫ ω, ∑ i, (Q.bandShift m a p ω i)^2 ∂environmentLaw dfix) ≤ 864*Real.pi^2*b := by
  intro a σ hσ m b
  have hν₀ : 0 < ν := by linarith
  have hs : 0 < S := hν₀.trans_le hS
  have ha (i : Axis) : 0 < a i := by unfold a; split <;> assumption
  let v := 2*Real.pi*Real.log 2*ν*meanStepT dfix S ν/S
  have hv : 0 ≤ v := by unfold v meanStepT; split <;> positivity
  have hvar (j : ℕ) (_ : j ∈ range n) (i l : Axis) :
      ‖streamLineCoeffs (dyadicStreamBand σ hσ (N+j+1)) 0 i l‖^2 / (a i * a l) ≤ v :=
    normalized_dyadic_band_le_meanStepT hs hν₀ hd (N+j) i l
  refine (integral_dyadic_normalized_stream_mean_sq_le Q (Q.volume_pos_iff.mp hQ) N n
    σ hσ a ha p hv hvar).trans ((mul_le_of_le_one_right (by positivity) hp).trans_eq ?_)
  unfold v b
  field_simp

end OrientedLines
