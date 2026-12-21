module

public import OrientedLines.Model.ScaledFineEnergy

/-! # Projection bound for scaled polynomial data -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}

open Matrix MvPolynomial ProbabilityTheory

variable {K : Type} [Fintype K] [DecidableEq K]

namespace Discrete.Box

/-- The squared projected contribution of the band acting on the fine
potential for a normalized datum. -/
noncomputable def bandProjectionDatum (U : Box 3) (hU : 0 < U.volume) {ν : ℝ}
    (hν : 0 < ν) (m₀ m₁ : StreamMultipliers dfix (2*Real.pi))
    (s : Axis → ℝ) (ω : Environment dfix) (x : Axis ⊕ Axis → ℝ) : ℝ :=
  ν⁻¹*‖U.gradientProjection (U.weightedEdgeRestrict
    (U.streamOp (multiplierPlaquette (m₁-m₀) ω)
      (grad (U.minimisingPotential hU (fun _ _ => hν) (multiplierPlaquette m₀ ω)
        (datumEquiv 3 (Box.normalizationWeight s*x)) : Site 3 → ℝ))))‖^2

theorem bandProjectionDatum_scaled (U : Box 3) (hU : 0 < U.volume) {ν : ℝ}
    (hν : 0 < ν) (m₀ m₁ : StreamMultipliers dfix (2*Real.pi))
    (s : Axis → ℝ) (ω : Environment dfix) (r : ℝ) (x : Axis ⊕ Axis → ℝ) :
    U.bandProjectionDatum hU hν m₀ m₁ s ω (fun i => r*x i) =
      r^2*U.bandProjectionDatum hU hν m₀ m₁ s ω x := by
  unfold bandProjectionDatum
  rw [normalized_datum_mul, map_smul]
  change ν⁻¹*‖U.gradientProjection (U.weightedEdgeRestrict
    (U.streamOp _ (gradHom (r • (_ : Site 3 → ℝ)))))‖^2 = _
  rw [map_smul, U.streamOp_smul, map_smul, map_smul, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  rw [gradHom_apply]
  ring

end Discrete.Box

/-- The projection estimate in Step 5 with the deterministic scalar
multiplier restored in the datum. -/
theorem integral_scaled_band_projection_le
    (e : ℕ ≃ LineIndex dfix) (U : Box 3) (R : ℕ) (hR : 1 ≤ R)
    (hsize : ∀ i,U.size i=R) (hU : 0 < U.volume)
    {c s ν S : ℝ} (hc : 0 < c) (hν : 3 ≤ ν) (hνs : ν ≤ s)
    (hrange : c*s^(3/2:ℝ) ≤ 1+Real.log (R:ℝ))
    (L : ℝ) (hRL : (R:ℝ) ≤ L) (hS : 100000000 ≤ S) (hsS : s ≤ S)
    (a : K → lp (fun _ : LineIndex dfix => ℝ) 2)
    (hA₂ : ∀ k, ‖a k‖^2 ≤ 1) (hA : ∀ k b, |a k b| ≤ (R:ℝ)⁻¹)
    (p : (Axis⊕Axis) → MvPolynomial K ℝ) (b₀ : ℕ)
    (hp : ∀ i,(p i).totalDegree ≤ 2) (hcoeff : ∀ i,coeffAbsSum (p i) ≤ S^b₀)
    (r : ℝ) (X : Environment dfix → Axis ⊕ Axis → ℝ)
    (hX : ∀ᵐ ω ∂environmentLaw dfix, ∀ i, X ω i =
      r * eval (fun j => lineField dfix (a j) ω) (p i)) :
    let μ := environmentLaw dfix
    let hν₀ : 0 < ν := by linarith
    let hs₀ : 0 < s := by linarith
    let σ := lineStreamDiagonal dfix s ν
    let hσ := lineStreamDiagonal_pos (dfix:=dfix) hs₀ hν₀
    let m₀ := lineCutoffMultipliers σ hσ (inv_pos.mpr (by positivity : 0 < (R:ℝ)))
    let m₁ := lineCutoffMultipliers σ hσ (inv_pos.mpr (by
      have : 0 < (R:ℝ) := by positivity
      linarith : 0 < L))
    let a₀ := fun i : Axis => if i.val < dfix then s else ν
    let δ := U.meanGradientDefect hU hν₀ m₀ a₀
    let E := 20*δ/ν+potentialBoundConstant c/s
    (∀ i j, ‖m₀ i j‖^2 ≤ S) →
    (∀ k (q : ↥U.plaquettes),⟪a k,streamLineCoeffs m₀ q.val.1 q.val.2.1 q.val.2.2⟫=0) →
    U.CanonicalMean hU hν₀ m₀ a₀ →
    let F := fun ω => U.bandProjectionDatum hU hν₀ m₀ m₁ a₀ ω (X ω)
    0 ≤ δ ∧ Integrable F μ ∧ (∫ ω,F ω ∂μ) ≤ 12/ν*
      (405*(Real.exp 3)^2*(9*(∑ i,∫ ω,(X ω i)^2 ∂μ)+
        r^2*(6*S^(b₀+b₀+19802)*(R:ℝ)^(-(1:ℝ)/2)))*E+
        (6*Real.exp 3)^2*(r^2*(4*S^(b₀+b₀+26402)*(R:ℝ)^(-(1:ℝ)/2)))) := by
  intro μ hν₀ hs₀ σ hσ m₀ m₁ a₀ δ E hm hcancel hcan F
  let Y := fun (ω : Environment dfix) i => eval (fun j => lineField dfix (a j) ω) (p i)
  let G := fun ω => U.bandProjectionDatum hU hν₀ m₀ m₁ a₀ ω (Y ω)
  have hR₀ : 0 < (R:ℝ) := by positivity
  have hσ₁ (i j) : 1 ≤ σ i j := by unfold σ lineStreamDiagonal; split <;> linarith
  have hσs (i j) : σ i j ≤ s := by unfold σ lineStreamDiagonal; split <;> linarith
  have hflux := canonical_flux_normalized U hU hν₀ m₀ a₀
    (fun i => by unfold a₀; split <;> positivity) hcan.1
  have h := integral_normalized_band_projection_le (K:=K) e U R hR hsize hU σ hc hσ₁ hσs hν hνs
    (show 0 ≤ S by linarith) hrange a hA₂ (inv_nonneg.mpr hR₀.le) hA L 1 S hRL
    zero_le_one (by rw [one_div]) (by rw [one_div]) hS hsS le_rfl (by linarith)
    p b₀ hp hcoeff hm hcancel hflux
  change 0 ≤ δ ∧ Integrable G μ ∧ (∫ ω,G ω ∂μ) ≤ 12/ν*
      (405*(Real.exp 3)^2*(9*(∑ i,∫ ω,(Y ω i)^2 ∂μ)+
        6*S^(b₀+b₀+19802)*(R:ℝ)^(-(1:ℝ)/2))*E+
        (6*Real.exp 3)^2*(4*S^(b₀+b₀+26402)*(R:ℝ)^(-(1:ℝ)/2))) at h
  have hFG : F =ᵐ[μ] fun ω => r^2*G ω := by
    filter_upwards [hX] with ω hw
    dsimp only [F,G]
    rw [show X ω = fun i => r*Y ω i from funext hw, U.bandProjectionDatum_scaled]
  have hY (i : Axis⊕Axis) : (∫ ω,(X ω i)^2 ∂μ) =
      r^2*(∫ ω,(Y ω i)^2 ∂μ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hX] with ω hw
    rw [hw i]
    change (r*Y ω i)^2 = r^2*(Y ω i)^2
    ring
  refine ⟨h.1, (h.2.1.const_mul (r^2)).congr hFG.symm,?_⟩
  rw [integral_congr_ae hFG, integral_const_mul]
  refine (mul_le_mul_of_nonneg_left h.2.2 (sq_nonneg _)).trans_eq ?_
  simp_rw [hY, ←Finset.mul_sum]
  ring

end OrientedLines

