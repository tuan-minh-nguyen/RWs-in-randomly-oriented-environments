module

public import OrientedLines.Analysis.IndependentMoments
public import OrientedLines.Model.RectangleColors
public import OrientedLines.Model.RestrictionStability

/-! # Concentration for retained line variables

The restricted cell responses depend on finite independent tuples within
each color class. We combine the weighted even-moment bound over these classes. -/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset OrientedLines.Analysis
open scoped ENNReal RealInnerProductSpace
namespace OrientedLines
open Discrete

variable {dfix : ℕ} {T : ℝ} [Fact (0<T)]

/-- The finite array of plaquette entries obtained from the retained line values. -/
noncomputable def retainedPlaquette (m : StreamMultipliers dfix T) (U : Box 3) (D : ℝ)
    (z : (finite_retainedLines (dfix:=dfix) U D).toFinset → ℝ) :
    Site 3 → Fin 3 → Fin 3 → ℝ :=
  fun x k l => ∑ b : (finite_retainedLines (dfix:=dfix) U D).toFinset,
    streamLineCoeffs m x k l b.val * z b

theorem continuous_retainedPlaquetteRestrict (m : StreamMultipliers dfix T) (U : Box 3) (D : ℝ) :
    Continuous (fun z => U.plaquetteRestrict (retainedPlaquette m U D z)) := by
  change Continuous (fun (z : (finite_retainedLines (dfix:=dfix) U D).toFinset → ℝ) => WithLp.toLp 2 (fun p : ↥U.plaquettes =>
    ∑ b : (finite_retainedLines (dfix:=dfix) U D).toFinset,
      streamLineCoeffs m p.val.1 p.val.2.1 p.val.2.2 b.val * z b))
  exact (PiLp.continuous_toLp 2 _).comp (continuous_pi fun p =>
    continuous_finsetSum _ (fun b _ => continuous_const.mul (continuous_apply b)))

theorem ae_retainedPlaquette_eq (m : StreamMultipliers dfix T) (U : Box 3) (D : ℝ) :
    ∀ᵐ ω ∂environmentLaw dfix,
      retainedPlaquette m U D (fun b => lineVar b.val ω) =
        fun x k l => lineField dfix (streamLineCoeffs m x k l-
          omittedLineCoeffs (retainedLines U D) (streamLineCoeffs m x k l)) ω := by
  filter_upwards [ae_stationaryPlaquette_restricted_sum m U D] with ω hω
  funext x k l
  rw [hω]
  simp only [retainedPlaquette, Finset.univ_eq_attach]
  exact Finset.sum_attach (finite_retainedLines (dfix:=dfix) U D).toFinset (fun b : LineIndex dfix => streamLineCoeffs m x k l b * lineVar b ω)

/-- A quadratic form of a restricted cell response is a continuous function
of finitely many retained line values. -/
noncomputable def retainedResponseQuadratic (m : StreamMultipliers dfix T) (U : Box 3) (D ν : ℝ)
    (P : Datum 3) (B : U.ResponseSpace →L[ℝ] U.ResponseSpace)
    (z : (finite_retainedLines (dfix:=dfix) U D).toFinset → ℝ) : ℝ :=
  let Y := transformedMinimizer (U.responseVariations ν) (U.responseBase ν P)
    (1+U.responseCoefficientCLM ν (U.plaquetteRestrict (retainedPlaquette m U D z)))
  ⟪Y,B Y⟫

theorem continuous_retainedResponseQuadratic (m : StreamMultipliers dfix T) (U : Box 3) (D ν : ℝ)
    (P : Datum 3) (B : U.ResponseSpace →L[ℝ] U.ResponseSpace) :
    Continuous (retainedResponseQuadratic m U D ν P B) := by
  let Y := fun z => transformedMinimizer (U.responseVariations ν) (U.responseBase ν P)
    (1+U.responseCoefficientCLM ν (U.plaquetteRestrict (retainedPlaquette m U D z)))
  have hY : Continuous Y :=
    (U.continuous_responseMinimizer ν P).comp (continuous_retainedPlaquetteRestrict m U D)
  exact hY.inner (B.continuous.comp hY)

theorem ae_retainedResponseQuadratic_eq (m : StreamMultipliers dfix T) (U : Box 3)
    (hU : 0<U.volume) (D ν : ℝ) (P : Datum 3) (B : U.ResponseSpace →L[ℝ] U.ResponseSpace) :
    ∀ᵐ ω ∂environmentLaw dfix,
      retainedResponseQuadratic m U D ν P B (fun b => lineVar b.val ω) =
      let Y := transformedMinimizer (U.responseVariations ν) (U.responseBase ν P)
        (1+U.responseCoefficient ν (fun x k l => lineField dfix (streamLineCoeffs m x k l-
          omittedLineCoeffs (retainedLines U D) (streamLineCoeffs m x k l)) ω))
      ⟪Y,B Y⟫ := by
  filter_upwards [ae_retainedPlaquette_eq m U D] with ω hω
  simp only [retainedResponseQuadratic, U.responseCoefficientCLM_apply hU, hω]

/-- The rectangle moment estimate for arbitrary measurable observables of the
retained tuples. In particular it applies to the actual restricted quadratic
forms and to their finite direct sums and centered versions. -/
theorem lpNorm_rectangle_retained_average_even {U : Box 3}
    (P : Partition U) {R M L : ℕ} (hR : 0<R) (hL : 0<L)
    (hsize : ∀ k j,(P.cell k).size j=R)
    (hcorner : ∀ k j,(P.cell k).corner j=U.corner j+(R:ℤ)*(k j).val)
    (hM : ∀ j,(P.grid j).m≤M) {D : ℝ} (hD : 2*D/R+1<L)
    {Ξ : Type*} [MeasurableSpace Ξ] {ν : Measure Ξ} [IsProbabilityMeasure ν]
    (F : (k : P.Index) → ((finite_retainedLines (dfix:=dfix) (P.cell k) D).toFinset → ℝ) → ℝ)
    (hF : ∀ k, Measurable (F k)) (W : P.Index → Ξ → ℝ)
    (m : ℕ) (hm : 0<m) {B C : ℝ} (hB : 0≤B) (hC : 0≤C)
    (hP : 0<Fintype.card P.Index) :
    let X := fun k (ω : Environment dfix) => F k (fun b => lineVar b.val ω)
    (∀ k, ∫ ω, X k ω ∂environmentLaw dfix = 0) →
    (∀ k, MemLp (X k) (↑(2*m) : ℝ≥0∞) (environmentLaw dfix)) →
    (∀ k, MemLp (W k) (↑(2*m) : ℝ≥0∞) ν) →
    (∀ k, lpNorm (X k) (↑(2*m) : ℝ≥0∞) (environmentLaw dfix)≤B) →
    (∀ k, lpNorm (W k) (↑(2*m) : ℝ≥0∞) ν≤C) →
    lpNorm (fun z : Environment dfix×Ξ =>
        (Fintype.card P.Index : ℝ)⁻¹*∑ k, X k z.1*W k z.2)
      (↑(2*m) : ℝ≥0∞) ((environmentLaw dfix).prod ν) ≤
      (m:ℝ)*Real.sqrt ((3*M*L^2:ℝ)/(Fintype.card P.Index:ℝ))*(B*C) := by
  classical
  intro X h0 hLpX hLpW hBX hBW
  let color := fun k : P.Index => rectangleColor M L hL (fun j => (k j).val)
    (fun j => (k j).isLt.trans_le (hM j))
  have hInd (c : Fin (3*M)×Fin L×Fin L) :
      iIndepFun (fun k : {k // color k=c} => X k.val) (environmentLaw dfix) :=
    (iIndepFun_rectangleColor_retained (dfix:=dfix) P hR hL hsize hcorner hM hD c).comp
      (fun k => F k.val) (fun k => hF k.val)
  have hmeas (k : P.Index) : Measurable (X k) :=
    (hF k).comp (measurable_pi_lambda _ fun b => measurable_lineVar b.val)
  have h := lpNorm_colored_weighted_average_even color hInd hmeas h0 m hm hB hC
    hLpX hLpW hBX hBW hP
  rw [card_rectangle_colors] at h
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h

end OrientedLines
