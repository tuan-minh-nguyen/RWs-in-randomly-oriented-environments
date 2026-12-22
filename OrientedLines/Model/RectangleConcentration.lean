module

public import OrientedLines.Analysis.IndependentMoments
public import OrientedLines.Model.RectangleColors
public import OrientedLines.Model.DirectSumMoments
public import OrientedLines.Analysis.ConstantResponse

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

namespace OrientedLines
open MeasureTheory Finset
open scoped ENNReal RealInnerProductSpace
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Centering a random variable costs at most twice its probability norm. -/
theorem lpNorm_center_le_two {X : Ω → ℝ} {n : ℕ} (hn : 0<n)
    (hX : MemLp X (↑n : ℝ≥0∞) μ) :
    MemLp (fun ω => X ω-(∫ x,X x ∂μ)) (↑n : ℝ≥0∞) μ ∧
      lpNorm (fun ω => X ω-(∫ x,X x ∂μ)) (↑n : ℝ≥0∞) μ≤2*lpNorm X (↑n : ℝ≥0∞) μ := by
  have hbound : |∫ x,X x ∂μ|≤lpNorm X (↑n : ℝ≥0∞) μ := by
    calc
      _ ≤ ∫ x, ‖X x‖ ∂μ := by exact norm_integral_le_integral_norm X
      _ = lpNorm X (↑1 : ℝ≥0∞) μ := by simpa using (lpNorm_one_eq_integral_norm hX.1).symm
      _ ≤ _ := by simpa using lpNorm_nat_mono (k:=1) (p:=n) (by omega) hX
  refine ⟨hX.sub (memLp_const _),?_⟩
  have h := lpNorm_sub_le (g:=fun _ => ∫ x, X x ∂μ) hX (by exact_mod_cast (show 1≤n by omega))
  rw [lpNorm_const' (by exact_mod_cast hn.ne') (by simp), probReal_univ,
    Real.one_rpow, mul_one, Real.norm_eq_abs] at h
  exact h.trans (by linarith)

theorem abs_quadratic_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    (B : H →L[ℝ] H) (hB : ‖B‖≤1) (x y : H) :
    |⟪x,B x⟫-⟪y,B y⟫| ≤ ‖x-y‖*(‖x‖+‖y‖) := by
  rw [show ⟪x,B x⟫-⟪y,B y⟫ = ⟪x-y,B x⟫+⟪y,B (x-y)⟫ by
    simp [inner_sub_left, inner_sub_right, map_sub]]
  calc
    _ ≤ |⟪x-y,B x⟫|+|⟪y,B (x-y)⟫| := abs_add_le _ _
    _ ≤ ‖x-y‖*‖B x‖+‖y‖*‖B (x-y)‖ := add_le_add
      (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ ‖x-y‖*‖x‖+‖y‖*‖x-y‖ := by
      have h (z : H) : ‖B z‖≤‖z‖ := (B.le_opNorm z).trans (by nlinarith [norm_nonneg z])
      gcongr <;> apply h
    _ = _ := by ring

/-- The perturbation of a quadratic form is bounded in L^k by the two
L^(2k) cell response estimates. -/
theorem lpNorm_quadratic_sub_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X Y : Ω → H} (B : H →L[ℝ] H) (hB : ‖B‖≤1)
    {k : ℕ} (hk : 0<k) (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ)
    (hDiff : MemLp (fun ω => ‖X ω-Y ω‖) (↑(2*k) : ℝ≥0∞) μ)
    (hNX : MemLp (fun ω => ‖X ω‖) (↑(2*k) : ℝ≥0∞) μ)
    (hNY : MemLp (fun ω => ‖Y ω‖) (↑(2*k) : ℝ≥0∞) μ) :
    MemLp (fun ω => ⟪X ω,B (X ω)⟫-⟪Y ω,B (Y ω)⟫) (↑k : ℝ≥0∞) μ ∧
      lpNorm (fun ω => ⟪X ω,B (X ω)⟫-⟪Y ω,B (Y ω)⟫) (↑k : ℝ≥0∞) μ ≤
        lpNorm (fun ω => ‖X ω-Y ω‖) (↑(2*k) : ℝ≥0∞) μ *
        (lpNorm (fun ω => ‖X ω‖) (↑(2*k) : ℝ≥0∞) μ + lpNorm (fun ω => ‖Y ω‖) (↑(2*k) : ℝ≥0∞) μ) := by
  have hm : AEStronglyMeasurable (fun ω => ⟪X ω,B (X ω)⟫-⟪Y ω,B (Y ω)⟫) μ :=
    (hX.inner (B.continuous.comp_aestronglyMeasurable hX)).sub (hY.inner (B.continuous.comp_aestronglyMeasurable hY))
  have hS : MemLp (fun ω => ‖X ω‖+‖Y ω‖) (↑(2*k) : ℝ≥0∞) μ := hNX.add hNY
  have hp := lpNorm_product_le_of_double hk hDiff hS
  have hpoint (ω : Ω) : ‖⟪X ω,B (X ω)⟫-⟪Y ω,B (Y ω)⟫‖≤‖X ω-Y ω‖*(‖X ω‖+‖Y ω‖) := by
    rw [Real.norm_eq_abs]
    exact abs_quadratic_sub_le B hB _ _
  refine ⟨hp.1.mono' hm (Filter.Eventually.of_forall hpoint), (lpNorm_mono_real hp.1 hpoint).trans (hp.2.trans ?_)⟩
  exact mul_le_mul_of_nonneg_left (lpNorm_add_le (g:=fun ω=>‖Y ω‖) hNX (by exact_mod_cast (show 1≤2*k by omega))) lpNorm_nonneg


variable {J Ξ : Type*} [Fintype J] [MeasurableSpace Ξ] {ν : Measure Ξ}
  [IsProbabilityMeasure ν]

/-- The average of centered cell observables multiplied by independent weights. -/
noncomputable def centeredWeightedAverage (X : J → Ω → ℝ) (Y : J → Ξ → ℝ)
    (μ : Measure Ω) (z : Ω×Ξ) : ℝ :=
  (Fintype.card J : ℝ)⁻¹ * ∑ j, (X j z.1 - ∫ ω, X j ω ∂μ)*Y j z.2

/-- Restricting each observable changes the centered weighted average by at
most twice the uniform L^n error times the L^n weight bound. -/
theorem lpNorm_centeredWeightedAverage_sub_le {X X' : J → Ω → ℝ} {Y : J → Ξ → ℝ}
    {n : ℕ} (hn : 0<n) {δ C : ℝ} (hδ : 0≤δ) (hC : 0≤C)
    (hX : ∀ j, MemLp (X j) (↑n : ℝ≥0∞) μ)
    (hX' : ∀ j, MemLp (X' j) (↑n : ℝ≥0∞) μ)
    (hY : ∀ j, MemLp (Y j) (↑n : ℝ≥0∞) ν)
    (hD : ∀ j, lpNorm (fun ω=>X j ω-X' j ω) (↑n : ℝ≥0∞) μ≤δ)
    (hW : ∀ j, lpNorm (Y j) (↑n : ℝ≥0∞) ν≤C) :
    lpNorm (fun z => centeredWeightedAverage X Y μ z-centeredWeightedAverage X' Y μ z)
      (↑n : ℝ≥0∞) (μ.prod ν)≤2*δ*C := by
  classical
  let D := fun j ω => X j ω-X' j ω
  let E := fun j ω => D j ω-∫ x,D j x ∂μ
  have hE (j : J) := lpNorm_center_le_two hn ((hX j).sub (hX' j))
  have hme (j : J) : MemLp (E j) (↑n : ℝ≥0∞) μ := (hE j).1
  have hbe (j : J) : lpNorm (E j) (↑n : ℝ≥0∞) μ≤2*δ :=
    (hE j).2.trans (mul_le_mul_of_nonneg_left (hD j) (by positivity))
  let V := fun j (z : Ω×Ξ) => E j z.1*Y j z.2
  have hV (j : J) : MemLp (V j) (↑n : ℝ≥0∞) (μ.prod ν) :=
    (memLp_lpNorm_mul_prod hn (hme j) (hY j)).1
  have hBV (j : J) : lpNorm (V j) (↑n : ℝ≥0∞) (μ.prod ν)≤2*δ*C := by
    rw [show V j = fun z => E j z.1*Y j z.2 from rfl, (memLp_lpNorm_mul_prod hn (hme j) (hY j)).2]
    exact mul_le_mul (hbe j) (hW j) lpNorm_nonneg (by positivity)
  have he : (fun z => centeredWeightedAverage X Y μ z-centeredWeightedAverage X' Y μ z) =
      (Fintype.card J:ℝ)⁻¹ • (∑ j, V j) := by
    funext z
    simp only [centeredWeightedAverage, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
      ← mul_sub, ← Finset.sum_sub_distrib]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have hi := integral_sub ((hX j).integrable (by exact_mod_cast (show 1≤n by omega)))
      ((hX' j).integrable (by exact_mod_cast (show 1≤n by omega)))
    dsimp [V,E,D]
    rw [hi]
    ring
  rw [he, lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (Fintype.card J:ℝ)⁻¹ * ∑ j, lpNorm (V j) (↑n : ℝ≥0∞) (μ.prod ν) :=
      mul_le_mul_of_nonneg_left (lpNorm_sum_le (fun j _ => hV j)
        (by exact_mod_cast (show 1≤n by omega))) (by positivity)
    _ ≤ (Fintype.card J:ℝ)⁻¹ * ∑ _ : J, 2*δ*C :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => hBV j) (by positivity)
    _ ≤ _ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      by_cases h : (Fintype.card J : ℝ)=0
      · simp [h]
        positivity
      · rw [← mul_assoc, inv_mul_cancel₀ h, one_mul]


/-- Combining the retained independent-class bound with the restriction error
gives the first concentration estimate before the choice of the distance D. -/
theorem lpNorm_rectangle_average_le_of_restriction {dfix : ℕ} {U : Discrete.Box 3}
    (P : Discrete.Partition U) {R M L : ℕ} (hR : 0<R) (hL : 0<L)
    (hsize : ∀ k j,(P.cell k).size j=R)
    (hcorner : ∀ k j,(P.cell k).corner j=U.corner j+(R:ℤ)*(k j).val)
    (hM : ∀ j,(P.grid j).m≤M) {D : ℝ} (hD : 2*D/R+1<L)
    (F : (k : P.Index) → ((finite_retainedLines (dfix:=dfix) (P.cell k) D).toFinset → ℝ) → ℝ)
    (hF : ∀ k, Measurable (F k)) (W : P.Index → Ξ → ℝ)
    (X : P.Index → Environment dfix → ℝ)
    (m : ℕ) (hm : 0<m) {B C δ : ℝ} (hB : 0≤B) (hC : 0≤C) (hδ : 0≤δ)
    (hP : 0<Fintype.card P.Index) :
    let X' := fun k (ω : Environment dfix) => F k (fun b => lineVar b.val ω)
    (∀ k, MemLp (X k) (↑(2*m) : ℝ≥0∞) (environmentLaw dfix)) →
    (∀ k, MemLp (X' k) (↑(2*m) : ℝ≥0∞) (environmentLaw dfix)) →
    (∀ k, MemLp (W k) (↑(2*m) : ℝ≥0∞) ν) →
    (∀ k, lpNorm (X' k) (↑(2*m) : ℝ≥0∞) (environmentLaw dfix)≤B) →
    (∀ k, lpNorm (W k) (↑(2*m) : ℝ≥0∞) ν≤C) →
    (∀ k, lpNorm (fun ω=>X k ω-X' k ω) (↑(2*m) : ℝ≥0∞) (environmentLaw dfix)≤δ) →
    lpNorm (centeredWeightedAverage X W (environmentLaw dfix))
      (↑(2*m) : ℝ≥0∞) ((environmentLaw dfix).prod ν) ≤
      (m:ℝ)*Real.sqrt ((3*M*L^2:ℝ)/(Fintype.card P.Index:ℝ))*(2*B*C)+2*δ*C := by
  classical
  intro X' hX hX' hW hBX hWC hDiff
  let μ := environmentLaw dfix
  let F' := fun k a => F k a-∫ ω,X' k ω ∂μ
  let Z := fun k ω => X' k ω-∫ x,X' k x ∂μ
  have hn : 0<2*m := by omega
  have hF' (k : P.Index) : Measurable (F' k) := (hF k).sub measurable_const
  have h0 (k : P.Index) : ∫ ω, Z k ω ∂μ=0 := by
    dsimp [Z]
    rw [integral_sub ((hX' k).integrable (by exact_mod_cast (show 1≤2*m by omega))) (integrable_const _)]
    simp [μ]
  have hZ (k : P.Index) : MemLp (Z k) (↑(2*m) : ℝ≥0∞) μ := (lpNorm_center_le_two hn (hX' k)).1
  have hBZ (k : P.Index) : lpNorm (Z k) (↑(2*m) : ℝ≥0∞) μ≤2*B :=
    (lpNorm_center_le_two hn (hX' k)).2.trans (by gcongr; exact hBX k)
  have hcore := lpNorm_rectangle_retained_average_even P hR hL hsize hcorner hM hD F' hF'
    W m hm (by positivity : 0≤2*B) hC hP h0 hZ hW hBZ hWC
  have hcore' : lpNorm (centeredWeightedAverage X' W μ) (↑(2*m) : ℝ≥0∞) (μ.prod ν) ≤
      (m:ℝ)*Real.sqrt ((3*M*L^2:ℝ)/(Fintype.card P.Index:ℝ))*(2*B*C) := hcore
  have hmcore : MemLp (centeredWeightedAverage X' W μ) (↑(2*m) : ℝ≥0∞) (μ.prod ν) := by
    exact (memLp_finsetSum _ (fun j _ =>
      (memLp_lpNorm_mul_prod hn (hZ j) (hW j)).1)).const_mul _
  have herror := lpNorm_centeredWeightedAverage_sub_le hn hδ hC hX hX' hW hDiff hWC
  exact (lpNorm_le_lpNorm_add_lpNorm_sub' hmcore (by exact_mod_cast (show 1≤2*m by omega))).trans
    (add_le_add hcore' herror)

end OrientedLines

open MeasureTheory ProbabilityTheory Finset OrientedLines.Analysis
open scoped ENNReal RealInnerProductSpace
namespace OrientedLines
open Discrete

variable {dfix : ℕ} {T : ℝ} [Fact (0<T)] {J : Type*} [Fintype J]

/-- A quadratic form in a finite direct sum of restricted minimizing fields. -/
noncomputable def retainedDirectSumQuadratic (m : StreamMultipliers dfix T) (U : Box 3) (D ν : ℝ)
    (P : J → Datum 3) (B : ResponseDirectSum (fun _ : J => U.ResponseSpace) →L[ℝ]
        ResponseDirectSum (fun _ : J => U.ResponseSpace))
    (z : (finite_retainedLines (dfix:=dfix) U D).toFinset → ℝ) : ℝ :=
  let Y := WithLp.toLp 2 (fun j => transformedMinimizer (U.responseVariations ν) (U.responseBase ν (P j))
    (1+U.responseCoefficientCLM ν (U.plaquetteRestrict (retainedPlaquette m U D z))))
  ⟪Y,B Y⟫

theorem continuous_retainedDirectSumQuadratic (m : StreamMultipliers dfix T) (U : Box 3) (D ν : ℝ)
    (P : J → Datum 3) (B : ResponseDirectSum (fun _ : J => U.ResponseSpace) →L[ℝ]
        ResponseDirectSum (fun _ : J => U.ResponseSpace)) :
    Continuous (retainedDirectSumQuadratic m U D ν P B) := by
  let Y := fun z => WithLp.toLp 2 (fun j => transformedMinimizer (U.responseVariations ν) (U.responseBase ν (P j))
    (1+U.responseCoefficientCLM ν (U.plaquetteRestrict (retainedPlaquette m U D z))))
  have hY : Continuous Y := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
    (U.continuous_responseMinimizer ν (P j)).comp (continuous_retainedPlaquetteRestrict m U D))
  exact hY.inner (B.continuous.comp hY)

theorem ae_retainedDirectSumQuadratic_eq (m : StreamMultipliers dfix T) (U : Box 3)
    (hU : 0<U.volume) (D ν : ℝ) (P : J → Datum 3)
    (B : ResponseDirectSum (fun _ : J => U.ResponseSpace) →L[ℝ]
        ResponseDirectSum (fun _ : J => U.ResponseSpace)) :
    ∀ᵐ ω ∂environmentLaw dfix,
      retainedDirectSumQuadratic m U D ν P B (fun b => lineVar b.val ω) =
      let Y := WithLp.toLp 2 (fun j => transformedMinimizer (U.responseVariations ν) (U.responseBase ν (P j))
        (1+U.responseCoefficient ν (fun x k l => lineField dfix (streamLineCoeffs m x k l-
          omittedLineCoeffs (retainedLines U D) (streamLineCoeffs m x k l)) ω)))
      ⟪Y,B Y⟫ := by
  filter_upwards [ae_retainedPlaquette_eq m U D] with ω hω
  simp only [retainedDirectSumQuadratic, U.responseCoefficientCLM_apply hU, hω]

/-- Measurability of the direct sum of transformed cell responses. -/
theorem aestronglyMeasurable_responseDirectSum {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (U : Box 3) (hU : 0<U.volume) (ν : ℝ) (P : J → Datum 3)
    {κ : Ω → Site 3 → Fin 3 → Fin 3 → ℝ}
    (hκ : ∀ x i j, AEStronglyMeasurable (fun ω => κ ω x i j) μ) :
    AEStronglyMeasurable (fun ω => WithLp.toLp 2 (fun j =>
      transformedMinimizer (U.responseVariations ν) (U.responseBase ν (P j))
        (1+U.responseCoefficient ν (κ ω)))) μ := by
  have h := aemeasurable_pi_lambda _ (fun j => (U.aestronglyMeasurable_responseMinimizer hU ν (P j) hκ).aemeasurable)
  exact ((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable h).aestronglyMeasurable

end OrientedLines

namespace OrientedLines
open MeasureTheory
open scoped ENNReal RealInnerProductSpace

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem lpNorm_quadratic_le_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {X : Ω → H} (B : H →L[ℝ] H) (hB : ‖B‖≤1) {k : ℕ} (hk : 0<k)
    (hX : AEStronglyMeasurable X μ)
    (hNX : MemLp (fun ω => ‖X ω‖) (↑(2*k) : ℝ≥0∞) μ) :
    MemLp (fun ω => ⟪X ω,B (X ω)⟫) (↑k : ℝ≥0∞) μ ∧
      lpNorm (fun ω => ⟪X ω,B (X ω)⟫) (↑k : ℝ≥0∞) μ ≤
        (lpNorm (fun ω => ‖X ω‖) (↑(2*k) : ℝ≥0∞) μ)^2 := by
  have hm : AEStronglyMeasurable (fun ω => ⟪X ω,B (X ω)⟫) μ := hX.inner (B.continuous.comp_aestronglyMeasurable hX)
  have hsq := lpNorm_sq_eq_double hk hNX
  have hpoint ω : ‖⟪X ω,B (X ω)⟫‖≤‖X ω‖^2 := by
    rw [Real.norm_eq_abs,pow_two]
    refine (abs_real_inner_le_norm _ _).trans ?_
    apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
    exact (B.le_opNorm _).trans (by nlinarith [norm_nonneg (X ω)])
  exact ⟨hsq.1.mono' hm (Filter.Eventually.of_forall hpoint),
    (lpNorm_mono_real hsq.1 hpoint).trans_eq hsq.2⟩

end OrientedLines


namespace OrientedLines

/-- A polynomial bound can be made arbitrarily small by first choosing the
restriction distance and then taking a sufficient rectangle side length. -/
theorem rectangle_scale_choice (p N : ℕ) {s R ℓ β : ℝ}
    (hs : 2≤s) (hR : 0<R) (_hβ : 0≤β) (hβs : β≤2*Real.sqrt s)
    (hell : R*s^(2*(p+N+2)+p+N+3)≤ℓ) :
    let D := R*s^(2*(p+N+2))
    4*R≤D ∧ s^p*(Real.sqrt (R/D)+Real.sqrt β*D/ℓ)≤1/s^N := by
  dsimp only
  let b := p+N+2
  let D := R*s^(2*b)
  have hs0 : 0<s := by linarith
  have hs1 : 1≤s := by linarith
  have hD : 0<D := by dsimp [D]; positivity
  have hb : 2≤b := by dsimp [b]; omega
  have hD4 : 4*R≤D := by
    dsimp [D]
    have hpow : 2≤2*b := by omega
    calc
      _ ≤ R*s^2 := by nlinarith only [hR,hs,show (2:ℝ)^2≤s^2 from pow_le_pow_left₀ (by norm_num) hs 2]
      _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hs1 hpow) hR.le
  refine ⟨hD4,?_⟩
  change s^p*(Real.sqrt (R/D)+Real.sqrt β*D/ℓ)≤1/s^N
  have hroot : Real.sqrt (R/D)=1/s^b := by
    rw [show R/D=1/(s^b)^2 by dsimp [D]; rw [Nat.mul_comm 2 b,pow_mul]; field_simp]
    rw [Real.sqrt_div (by norm_num),Real.sqrt_one,Real.sqrt_sq (by positivity)]
  have hβroot : Real.sqrt β≤2*s := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    have hsqrt : Real.sqrt s≤s := (Real.sqrt_le_iff.mpr ⟨hs0.le,by nlinarith only [hs1]⟩)
    exact hβs.trans (by nlinarith only [hs,hsqrt])
  have hell' : R*s^(2*b+p+N+3)≤ℓ := hell
  have hell0 : 0<ℓ := (show 0<R*s^(2*b+p+N+3) by positivity).trans_le hell'
  have hrati : D/ℓ≤1/s^(p+N+3) := by
    apply (div_le_div_iff₀ hell0 (by positivity : 0<s^(p+N+3))).2
    dsimp [D]
    rw [show 2*b+p+N+3=2*b+(p+N+3) by omega,pow_add] at hell'
    simpa [mul_assoc] using hell'
  calc
    _ ≤ s^p*(1/s^b+(2*s)*(1/s^(p+N+3))) := by
      rw [hroot]
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply add_le_add (le_refl _)
      rw [mul_div_assoc]
      exact mul_le_mul hβroot hrati (by positivity) (by positivity)
    _ = 3/s^(N+2) := by
      dsimp [b]
      rw [show p+N+2=p+(N+2) by omega,show p+N+3=p+(N+2)+1 by omega,
        pow_add,pow_succ,pow_add]
      field_simp
      ring
    _ ≤ 1/s^N := by
      rw [pow_add]
      apply (div_le_div_iff₀ (by positivity) (by positivity)).2
      have hsq : (4:ℝ)≤s^2 := by nlinarith only [hs]
      nlinarith only [mul_le_mul_of_nonneg_left (show (3:ℝ)≤s^2 by linarith) (pow_nonneg hs0.le N)]

end OrientedLines

namespace OrientedLines
open MeasureTheory Finset OrientedLines.Analysis Discrete
open scoped ENNReal RealInnerProductSpace
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 2000000 in
theorem exists_cutoff_quadratic_moment_bounds (C₀ : ℝ) (hC₀ : 0<C₀) :
    ∃ C E : ℝ, 0<C ∧ 0<E ∧ ∀ {J : Type*} [Fintype J] {dfix : ℕ} (hd : dfix=2 ∨ dfix=3)
      (U : Box 3) (R : ℕ) (hR : 2≤R) (hsize : ∀ j,U.size j=R) (hn : U.plaquettes.Nonempty)
      (S ν D : ℝ) (hν : 1≤ν) (hS : ν≤S) (hD : 4*R≤D)
      (hRange : if dfix=2 then 1+Real.log (R:ℝ)≤C₀*Real.sqrt ν*S^(3/2:ℝ)
        else 1+Real.log (R:ℝ)≤C₀*S^2)
      (hr : 0<1/(R:ℝ)) (k : ℕ) (hk : 1≤k) (p q : J → Axis→ℝ)
      (hc : ∑ j, ((∑ i,p j i^2)+(∑ i,q j i^2))≤1)
      (B : ResponseDirectSum (fun _ : J => U.ResponseSpace) →L[ℝ]
        ResponseDirectSum (fun _ : J => U.ResponseSpace)) (hB : ‖B‖≤1),
      let a := fun j : Axis => if j.val<dfix then S else ν
      let K := fun i : OrientedAxis dfix => ballComplCutoff (T:=2*Real.pi)
        (σ:=fun j : {j : Axis // j≠i.1} => a j.val)
        (fun j => by change 0 < (if j.val.val<dfix then S else ν); split <;> linarith) hr
      let m : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
      let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m i j)))
      let P : J → Datum 3 := fun j => (fun i => p j i/Real.sqrt (a i),fun i => Real.sqrt (a i)*q j i)
      let Y := fun ω => WithLp.toLp 2 (fun j => transformedMinimizer (U.responseVariations ν) (U.responseBase ν (P j))
        (1+U.responseCoefficient ν (κ ω)))
      let X := fun ω => ⟪Y ω,B (Y ω)⟫
      let X' := fun ω => retainedDirectSumQuadratic m U D ν P B (fun b => lineVar b.val ω)
      MemLp X (↑k : ℝ≥0∞) (environmentLaw dfix) ∧
      MemLp X' (↑k : ℝ≥0∞) (environmentLaw dfix) ∧
      lpNorm X' (↑k : ℝ≥0∞) (environmentLaw dfix)≤C*S^2*(k:ℝ)^2 ∧
      lpNorm (fun ω => X ω-X' ω) (↑k : ℝ≥0∞) (environmentLaw dfix)≤
        E*S^8*(k:ℝ)^4*Real.sqrt ((R:ℝ)/D) := by
  classical
  obtain ⟨A,L,hA,hL,hbounds⟩ := exists_cutoff_directSum_moment_bounds C₀ hC₀
  refine ⟨L^2,2*A*L,by positivity,by positivity,?_⟩
  intro J inst dfix hd U R hR hsize hn S ν D hν hS hD hRange hr k hk p q hc B hB
  dsimp only
  let a := fun j : Axis => if j.val<dfix then S else ν
  let K := fun i : OrientedAxis dfix => ballComplCutoff (T:=2*Real.pi)
    (σ:=fun j : {j : Axis // j≠i.1} => a j.val)
    (fun j => by change 0 < (if j.val.val<dfix then S else ν); split <;> linarith) hr
  let m : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
  let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m i j)))
  let κ' := fun (ω : Environment dfix) x i j => lineField dfix
    (streamLineCoeffs m x i j-omittedLineCoeffs (retainedLines U D) (streamLineCoeffs m x i j)) ω
  let P : J → Datum 3 := fun j => (fun i => p j i/Real.sqrt (a i),fun i => Real.sqrt (a i)*q j i)
  let Y := fun ω => WithLp.toLp 2 (fun j => transformedMinimizer (U.responseVariations ν) (U.responseBase ν (P j))
        (1+U.responseCoefficient ν (κ ω)))
  let Y' := fun ω => WithLp.toLp 2 (fun j => transformedMinimizer (U.responseVariations ν) (U.responseBase ν (P j))
        (1+U.responseCoefficient ν (κ' ω)))
  let X := fun ω => ⟪Y ω,B (Y ω)⟫
  let X₀ := fun ω => ⟪Y' ω,B (Y' ω)⟫
  let X' := fun ω => retainedDirectSumQuadratic m U D ν P B (fun b => lineVar b.val ω)
  have hU : 0<U.volume := U.volume_pos_iff.mpr (fun j => by rw [hsize]; omega)
  have hκ x i j : AEStronglyMeasurable (fun ω => κ ω x i j) (environmentLaw dfix) :=
    (Lp.aestronglyMeasurable (lineField dfix (streamLineCoeffs m x i j))).congr (ae_lineField_streamLineCoeffs m x i j)
  have hκ' x i j : AEStronglyMeasurable (fun ω => κ' ω x i j) (environmentLaw dfix) :=
    Lp.aestronglyMeasurable (lineField dfix (streamLineCoeffs m x i j-omittedLineCoeffs (retainedLines U D) (streamLineCoeffs m x i j)))
  have hY : AEStronglyMeasurable Y (environmentLaw dfix) := aestronglyMeasurable_responseDirectSum U hU ν P hκ
  have hY' : AEStronglyMeasurable Y' (environmentLaw dfix) := aestronglyMeasurable_responseDirectSum U hU ν P hκ'
  have hh := hbounds hd U R hR hsize hn S ν D hν hS hD hRange hr k hk p q hc
  -- Normalize the local definitions before comparing the moment bounds.
  have hh' : MemLp (fun ω => ‖Y ω‖) (↑(2*k):ℝ≥0∞) (environmentLaw dfix) ∧
      MemLp (fun ω => ‖Y' ω‖) (↑(2*k):ℝ≥0∞) (environmentLaw dfix) ∧
      MemLp (fun ω => ‖Y' ω-Y ω‖) (↑(2*k):ℝ≥0∞) (environmentLaw dfix) ∧
      lpNorm (fun ω => ‖Y ω‖) (↑(2*k):ℝ≥0∞) (environmentLaw dfix)≤L*S*k ∧
      lpNorm (fun ω => ‖Y' ω‖) (↑(2*k):ℝ≥0∞) (environmentLaw dfix)≤L*S*k ∧
      lpNorm (fun ω => ‖Y' ω-Y ω‖) (↑(2*k):ℝ≥0∞) (environmentLaw dfix)≤A*S^7*(k:ℝ)^3*Real.sqrt ((R:ℝ)/D) := by
    simpa only [Y,Y',κ,κ',P,m,K,a] using hh
  clear hh
  obtain ⟨hNY,hNY',hNd,hb,hb',hdiff⟩ := hh' 
  have hS0 : 0<S := by linarith
  have hk0 : 0<k := hk
  have hm := lpNorm_quadratic_le_sq B hB hk0 hY hNY
  have hm' := lpNorm_quadratic_le_sq B hB hk0 hY' hNY'
  have hpert := lpNorm_quadratic_sub_le B hB hk0 hY' hY hNd hNY' hNY
  have hae : X' =ᵐ[environmentLaw dfix] X₀ := ae_retainedDirectSumQuadratic_eq m U hU D ν P B
  have hX' : MemLp X' (↑k : ℝ≥0∞) (environmentLaw dfix) := (memLp_congr_ae hae).2 hm'.1
  have hd' : (fun ω => X ω-X' ω) =ᵐ[environmentLaw dfix] (fun ω => -(X₀ ω-X ω)) := by
    filter_upwards [hae] with ω hω
    rw [hω]
    ring
  refine ⟨hm.1,hX',?_,?_⟩
  · calc
      _ = lpNorm X₀ (↑k : ℝ≥0∞) (environmentLaw dfix) := lpNorm_congr_ae_line hae hm'.1
      _ ≤ (L*S*k)^2 := hm'.2.trans (pow_le_pow_left₀ lpNorm_nonneg hb' 2)
      _ = _ := by ring
  · have he := lpNorm_congr_ae_line hd' hpert.1.neg
    rw [he]
    rw [lpNorm_fun_neg]
    calc
      _ ≤ lpNorm (fun ω => ‖Y' ω-Y ω‖) (↑(2*k) : ℝ≥0∞) (environmentLaw dfix) *
        (lpNorm (fun ω => ‖Y' ω‖) (↑(2*k) : ℝ≥0∞) (environmentLaw dfix)+
         lpNorm (fun ω => ‖Y ω‖) (↑(2*k) : ℝ≥0∞) (environmentLaw dfix)) := hpert.2
      _ ≤ (A*S^7*(k:ℝ)^3*Real.sqrt ((R:ℝ)/D))*(L*S*k+L*S*k) :=
        mul_le_mul hdiff (add_le_add hb' hb) (add_nonneg lpNorm_nonneg lpNorm_nonneg) (by positivity)
      _ = _ := by ring

end OrientedLines

namespace OrientedLines
open MeasureTheory Finset OrientedLines.Analysis Discrete
open scoped ENNReal RealInnerProductSpace
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 2000000 in
/-- The weighted centered average of the actual quadratic cell responses,
with the error expressed in the restriction distance and rectangle side. -/
theorem exists_cutoff_rectangle_concentration (C₀ : ℝ) (hC₀ : 0<C₀) :
    ∃ C E : ℝ, 0<C ∧ 0<E ∧ ∀ {Ξ : Type*} [MeasurableSpace Ξ] (ρ : Measure Ξ)
      [IsProbabilityMeasure ρ] {dfix : ℕ} (hd : dfix=2 ∨ dfix=3)
      {U : Box 3} (P : Partition U) (M N R : ℕ) (hR : 2≤R)
      (hsize : ∀ k j,(P.cell k).size j=R)
      (hcorner : ∀ k j,(P.cell k).corner j=U.corner j+(R:ℤ)*(k j).val)
      (h0 : (P.grid 0).m=M) (h1 : (P.grid 1).m=M) (h2 : (P.grid 2).m=N)
      (β : ℝ) (hβ : 1≤β) (hrel : (N:ℝ)*β=M)
      (S ν D : ℝ) (hν : 1≤ν) (hS : ν≤S) (hD : 4*R≤D)
      (hRange : if dfix=2 then 1+Real.log (R:ℝ)≤C₀*Real.sqrt ν*S^(3/2:ℝ)
        else 1+Real.log (R:ℝ)≤C₀*S^2)
      (hr : 0<1/(R:ℝ)) (m : ℕ) (hm : 0<m)
      {J : P.Index → Type*} [∀ k,Fintype (J k)]
      (p q : (k : P.Index) → J k → Axis→ℝ)
      (hc : ∀ k, ∑ j, ((∑ i,p k j i^2)+(∑ i,q k j i^2))≤1)
      (B : (k : P.Index) → ResponseDirectSum (fun _ : J k => (P.cell k).ResponseSpace) →L[ℝ]
        ResponseDirectSum (fun _ : J k => (P.cell k).ResponseSpace)) (hB : ∀ k, ‖B k‖≤1)
      (W : P.Index → Ξ → ℝ) (Cw : ℝ) (hCw : 0≤Cw)
      (hW : ∀ k, MemLp (W k) (↑(2*m) : ℝ≥0∞) ρ)
      (hWb : ∀ k, lpNorm (W k) (↑(2*m) : ℝ≥0∞) ρ≤Cw),
      let a := fun j : Axis => if j.val<dfix then S else ν
      let K := fun i : OrientedAxis dfix => ballComplCutoff (T:=2*Real.pi)
        (σ:=fun j : {j : Axis // j≠i.1} => a j.val)
        (fun j => by change 0 < (if j.val.val<dfix then S else ν); split <;> linarith) hr
      let K₀ : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
      let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (K₀ i j)))
      let data : (k : P.Index) → J k → Datum 3 := fun k j =>
        (fun i => p k j i/Real.sqrt (a i),fun i => Real.sqrt (a i)*q k j i)
      let Y := fun k ω => WithLp.toLp 2 (fun j => transformedMinimizer
        ((P.cell k).responseVariations ν) ((P.cell k).responseBase ν (data k j))
        (1+(P.cell k).responseCoefficient ν (κ ω)))
      let X := fun k ω => ⟪Y k ω,B k (Y k ω)⟫
      MemLp (centeredWeightedAverage X W (environmentLaw dfix)) (↑(2*m):ℝ≥0∞) ((environmentLaw dfix).prod ρ) ∧
      lpNorm (centeredWeightedAverage X W (environmentLaw dfix)) (↑(2*m) : ℝ≥0∞)
        ((environmentLaw dfix).prod ρ) ≤
        (C*S^2*(2*m:ℕ)^3*Real.sqrt β*D/((M:ℝ)*R)+
          E*S^8*(2*m:ℕ)^4*Real.sqrt ((R:ℝ)/D))*Cw := by
  classical
  obtain ⟨C,E,hC,hE,hbounds⟩ := exists_cutoff_quadratic_moment_bounds C₀ hC₀
  refine ⟨12*C,2*E,by positivity,by positivity,?_⟩
  intro Ξ instΞ ρ instρ dfix hd U P M N R hR hsize hcorner h0 h1 h2 β hβ hrel
    S ν D hν hS hD hRange hr m hm J instJ p q hc B hB W Cw hCw hW hWb
  dsimp only
  let a := fun j : Axis => if j.val<dfix then S else ν
  let K := fun i : OrientedAxis dfix => ballComplCutoff (T:=2*Real.pi)
    (σ:=fun j : {j : Axis // j≠i.1} => a j.val)
    (fun j => by change 0 < (if j.val.val<dfix then S else ν); split <;> linarith) hr
  let K₀ : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
  let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (K₀ i j)))
  let data : (k : P.Index) → J k → Datum 3 := fun k j =>
    (fun i => p k j i/Real.sqrt (a i),fun i => Real.sqrt (a i)*q k j i)
  let Y := fun k ω => WithLp.toLp 2 (fun j => transformedMinimizer
    ((P.cell k).responseVariations ν) ((P.cell k).responseBase ν (data k j))
    (1+(P.cell k).responseCoefficient ν (κ ω)))
  let X := fun k ω => ⟪Y k ω,B k (Y k ω)⟫
  let F := fun k => retainedDirectSumQuadratic K₀ (P.cell k) D ν (data k) (B k)
  let X' := fun k (ω : Environment dfix) => F k (fun b => lineVar b.val ω)
  have hS0 : 0<S := by linarith
  have hR0 : 0<R := by omega
  have hRr : 0<(R:ℝ) := by exact_mod_cast hR0
  have hD0 : 0<D := by linarith
  have hM0 : 0<M := by rw [← h0]; exact P.pos 0
  have hN0 : 0<N := by rw [← h2]; exact P.pos 2
  have hNr : 0<(N:ℝ) := by exact_mod_cast hN0
  have hNM : N≤M := by exact_mod_cast (show (N:ℝ)≤M by nlinarith only [hrel,hβ,hNr])
  have hM (j : Axis) : (P.grid j).m≤M := by fin_cases j <;> simp [h0,h1,h2,hNM]
  have hcard := card_rectangle_partition P M N h0 h1 h2
  have hP : 0<Fintype.card P.Index := by rw [hcard]; positivity
  obtain ⟨L,hL,hDL,hL',-⟩ := exists_rectangleColor_modulus hRr hD M
  have hquad (k : P.Index) : MemLp (X k) (↑(2*m) : ℝ≥0∞) (environmentLaw dfix) ∧
      MemLp (X' k) (↑(2*m) : ℝ≥0∞) (environmentLaw dfix) ∧
      lpNorm (X' k) (↑(2*m) : ℝ≥0∞) (environmentLaw dfix)≤C*S^2*((2*m:ℕ):ℝ)^2 ∧
      lpNorm (fun ω => X k ω-X' k ω) (↑(2*m) : ℝ≥0∞) (environmentLaw dfix)≤
        E*S^8*((2*m:ℕ):ℝ)^4*Real.sqrt ((R:ℝ)/D) :=
    hbounds hd (P.cell k) R hR (hsize k)
      ((P.cell k).plaquettes_nonempty_of_size_pos (fun j => by rw [hsize]; omega))
      S ν D hν hS hD hRange hr (2*m) (by omega) (p k) (q k) (hc k) (B k) (hB k)
  have hF (k : P.Index) : Measurable (F k) :=
    (continuous_retainedDirectSumQuadratic K₀ (P.cell k) D ν (data k) (B k)).measurable
  have hh := lpNorm_rectangle_average_le_of_restriction P hR0 hL hsize hcorner hM hDL F hF W X
    m hm (B:=C*S^2*((2*m:ℕ):ℝ)^2) (C:=Cw)
    (δ:=E*S^8*((2*m:ℕ):ℝ)^4*Real.sqrt ((R:ℝ)/D))
    (by positivity) hCw (by positivity) hP
    (fun k => (hquad k).1) (fun k => (hquad k).2.1) hW (fun k => (hquad k).2.2.1) hWb (fun k => (hquad k).2.2.2)
  have hratio := rectangleColor_ratio_le hRr hD hM0 hN0 (by linarith : 0<β) hrel hL'
  rw [card_rectangle_colors] at hratio
  have hroot : Real.sqrt ((3*M*L^2:ℝ)/(Fintype.card P.Index:ℝ))≤6*Real.sqrt β*D/((M:ℝ)*R) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [hcard]
    push_cast at *
    refine hratio.trans ?_
    have hM' : 0<(M:ℝ) := by exact_mod_cast hM0
    rw [div_pow,mul_pow,mul_pow]
    rw [show (6*Real.sqrt β)^2=36*β by rw [mul_pow,Real.sq_sqrt (by linarith : 0≤β)]; ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [mul_nonneg (show 0≤β by linarith) (sq_nonneg D)]
  have hmavg : MemLp (centeredWeightedAverage X W (environmentLaw dfix)) (↑(2*m):ℝ≥0∞) ((environmentLaw dfix).prod ρ) := by
    exact (memLp_finsetSum _ (fun j _ =>
      (memLp_lpNorm_mul_prod (show 0<2*m by omega) (lpNorm_center_le_two (show 0<2*m by omega) (hquad j).1).1 (hW j)).1)).const_mul _
  refine ⟨hmavg,?_⟩
  calc
    _ ≤ _ := hh
    _ ≤ (m:ℝ)*(6*Real.sqrt β*D/((M:ℝ)*R))*(2*(C*S^2*((2*m:ℕ):ℝ)^2)*Cw)+
        2*(E*S^8*((2*m:ℕ):ℝ)^4*Real.sqrt ((R:ℝ)/D))*Cw := by gcongr
    _ ≤ _ := by
      push_cast
      rw [show 12*C*S^2*(2*(m:ℝ))^3*Real.sqrt β*D/((M:ℝ)*R)=
        2*((m:ℝ)*(6*Real.sqrt β*D/((M:ℝ)*R))*(2*(C*S^2*(2*m:ℝ)^2))) by ring]
      have hpos : 0≤(m:ℝ)*(6*Real.sqrt β*D/((M:ℝ)*R))*(2*(C*S^2*(2*m:ℝ)^2)) := by positivity
      nlinarith only [mul_nonneg hpos hCw]
end OrientedLines

namespace OrientedLines
/-- Absorbing polynomial moment factors in the concentration estimate. -/
theorem rectangle_scale_polynomial (a b N : ℕ) {S R ℓ β C E Cw k : ℝ}
    (hS : 2≤S) (hR : 0<R) (hβ : 0≤β) (hβs : β≤2*Real.sqrt S)
    (_hC : 0≤C) (hCS : C≤S) (_hE : 0≤E) (hES : E≤S)
    (hCw : 0≤Cw) (hCwb : Cw≤S^a) (hk : 0≤k) (hkb : k≤S^b)
    (hℓ : R*S^(2*(a+9+4*b+N+2)+(a+9+4*b)+N+3)≤ℓ) :
    let p := a+9+4*b
    let D := R*S^(2*(p+N+2))
    4*R≤D ∧
    (C*S^2*k^3*Real.sqrt β*D/ℓ+E*S^8*k^4*Real.sqrt (R/D))*Cw≤1/S^N := by
  dsimp only
  let p := a+9+4*b
  let D := R*S^(2*(p+N+2))
  have hS0 : 0<S := by linarith
  have hS1 : 1≤S := by linarith
  have hD : 0<D := by dsimp [D]; positivity
  have hℓ0 : 0<ℓ := (show 0<R*S^(2*(a+9+4*b+N+2)+(a+9+4*b)+N+3) by positivity).trans_le hℓ
  have hsc := rectangle_scale_choice p N hS hR hβ hβs hℓ
  refine ⟨hsc.1,?_⟩
  have h1 : C*S^2*k^3*Cw≤S^p := by
    calc
      _ ≤ S*S^2*(S^b)^3*S^a := by gcongr
      _ = S^(a+3+3*b) := by
        rw [← pow_mul,show a+3+3*b=a+2+1+b*3 by omega,pow_add,pow_add,pow_add,pow_one]
        ring
      _ ≤ _ := pow_le_pow_right₀ hS1 (by dsimp [p]; omega)
  have h2 : E*S^8*k^4*Cw≤S^p := by
    calc
      _ ≤ S*S^8*(S^b)^4*S^a := by gcongr
      _ = _ := by
        dsimp [p]
        rw [← pow_mul,show a+9+4*b=a+8+1+b*4 by omega,pow_add,pow_add,pow_add,pow_one]
        ring
  calc
    _ = (C*S^2*k^3*Cw)*(Real.sqrt β*D/ℓ)+(E*S^8*k^4*Cw)*Real.sqrt (R/D) := by ring
    _ ≤ S^p*(Real.sqrt β*D/ℓ)+S^p*Real.sqrt (R/D) :=
      add_le_add (mul_le_mul_of_nonneg_right h1 (by positivity)) (mul_le_mul_of_nonneg_right h2 (by positivity))
    _ = S^p*(Real.sqrt (R/D)+Real.sqrt β*D/ℓ) := by ring
    _ ≤ _ := hsc.2
end OrientedLines
namespace OrientedLines
open MeasureTheory Finset OrientedLines.Analysis Discrete
open scoped ENNReal RealInnerProductSpace
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 2000000 in
theorem exists_cutoff_rectangle_inverse_power (C₀ : ℝ) (hC₀ : 0<C₀) (a₀ N₀ : ℕ) (K₁ : ℝ) (hK₁ : 0<K₁) :
    ∃ S₀ : ℝ, 2≤S₀ ∧ ∀ {Ξ : Type*} [MeasurableSpace Ξ] (ρ : Measure Ξ)
      [IsProbabilityMeasure ρ] {dfix : ℕ} (hd : dfix=2 ∨ dfix=3)
      {U : Box 3} (P : Partition U) (M N R : ℕ) (hR : 2≤R)
      (hsize : ∀ k j,(P.cell k).size j=R)
      (hcorner : ∀ k j,(P.cell k).corner j=U.corner j+(R:ℤ)*(k j).val)
      (h0 : (P.grid 0).m=M) (h1 : (P.grid 1).m=M) (h2 : (P.grid 2).m=N)
      (β : ℝ) (hβ : 1≤β) (hrel : (N:ℝ)*β=M)
      (S ν : ℝ) (hν : 1≤ν) (hS : ν≤S) (hlarge : S₀≤S) (hβs : β≤2*Real.sqrt S)
      (hℓ : (R:ℝ)*S^(2*(a₀+17+N₀+2)+(a₀+17)+N₀+3)≤(M:ℝ)*R)
      (hRange : if dfix=2 then 1+Real.log (R:ℝ)≤C₀*Real.sqrt ν*S^(3/2:ℝ)
        else 1+Real.log (R:ℝ)≤C₀*S^2)
      (hr : 0<1/(R:ℝ)) (k₀ : ℝ) (hk₀ : 2≤k₀) (hk₁ : k₀≤K₁*Real.log S)
      {J : P.Index → Type*} [∀ k,Fintype (J k)]
      (p q : (k : P.Index) → J k → Axis→ℝ)
      (hc : ∀ k, ∑ j, ((∑ i,p k j i^2)+(∑ i,q k j i^2))≤1)
      (B : (k : P.Index) → ResponseDirectSum (fun _ : J k => (P.cell k).ResponseSpace) →L[ℝ]
        ResponseDirectSum (fun _ : J k => (P.cell k).ResponseSpace)) (hB : ∀ k, ‖B k‖≤1)
      (W : P.Index → Ξ → ℝ)
      (_hW : ∀ k (m : ℕ), 2≤m → (m:ℝ)≤S^2 → MemLp (W k) (↑m : ℝ≥0∞) ρ ∧
        lpNorm (W k) (↑m : ℝ≥0∞) ρ≤S^a₀),
      let a := fun j : Axis => if j.val<dfix then S else ν
      let K := fun i : OrientedAxis dfix => ballComplCutoff (T:=2*Real.pi)
        (σ:=fun j : {j : Axis // j≠i.1} => a j.val)
        (fun j => by change 0 < (if j.val.val<dfix then S else ν); split <;> linarith) hr
      let K₀ : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
      let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (K₀ i j)))
      let data : (k : P.Index) → J k → Datum 3 := fun k j =>
        (fun i => p k j i/Real.sqrt (a i),fun i => Real.sqrt (a i)*q k j i)
      let Y := fun k ω => WithLp.toLp 2 (fun j => transformedMinimizer
        ((P.cell k).responseVariations ν) ((P.cell k).responseBase ν (data k j))
        (1+(P.cell k).responseCoefficient ν (κ ω)))
      let X := fun k ω => ⟪Y k ω,B k (Y k ω)⟫
      MemLp (centeredWeightedAverage X W (environmentLaw dfix)) (ENNReal.ofReal k₀) ((environmentLaw dfix).prod ρ) ∧
      lpNorm (centeredWeightedAverage X W (environmentLaw dfix)) (ENNReal.ofReal k₀)
        ((environmentLaw dfix).prod ρ) ≤ 1/S^N₀ := by
  classical
  obtain ⟨C,E,hC,hE,hconc⟩ := exists_cutoff_rectangle_concentration C₀ hC₀
  let S₀ := max 2 (max C (max E (2*K₁)))
  have hS₀ : 2≤S₀ := le_max_left _ _
  refine ⟨S₀,hS₀,?_⟩
  intro Ξ instΞ ρ instρ dfix hd U P M N R hR hsize hcorner h0 h1 h2 β hβ hrel
    S ν hν hS hlarge hβs hℓ hRange hr k₀ hk₀ hk₁ J instJ p q hc B hB W hW
  dsimp only
  have hS2 : 2≤S := hS₀.trans hlarge
  have hS0 : 0<S := by linarith
  have hCS : C≤S := (le_max_left C _).trans ((le_max_right 2 _).trans hlarge)
  have hES : E≤S := (le_max_left E _).trans ((le_max_right C _).trans ((le_max_right 2 _).trans hlarge))
  have hKS : 2*K₁≤S := (le_max_right E _).trans ((le_max_right C _).trans ((le_max_right 2 _).trans hlarge))
  let m := ⌈k₀/2⌉₊
  have hm : 0<m := by
    have h1 : (1:ℝ)≤m := (show (1:ℝ)≤k₀/2 by linarith).trans (Nat.le_ceil _)
    exact_mod_cast h1
  have hkm : k₀≤(2*m:ℕ) := by
    push_cast
    have hh : k₀/2≤(m:ℝ) := Nat.le_ceil _
    linarith
  have hm2 : ((2*m:ℕ):ℝ)≤S^2 := by
    have hh : (m:ℝ)<k₀/2+1 := Nat.ceil_lt_add_one (by linarith : 0≤k₀/2)
    have hk₂ : (2*m:ℕ)≤2*k₀ := by push_cast; linarith
    calc
      _ ≤ 2*k₀ := hk₂
      _ ≤ (2*K₁)*S := by
        have h := Real.log_le_sub_one_of_pos hS0
        nlinarith only [hk₁,mul_le_mul_of_nonneg_left (show Real.log S≤S by linarith) hK₁.le]
      _ ≤ S^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hKS hS0.le
  let D := (R:ℝ)*S^(2*(a₀+17+N₀+2))
  have hRr : 0<(R:ℝ) := by exact_mod_cast (show 0<R by omega)
  have hsc := rectangle_scale_polynomial a₀ 2 N₀ hS2 hRr (show 0≤β by linarith) hβs hC.le hCS hE.le hES
    (show 0≤S^a₀ by positivity) (le_refl (S^a₀)) (show 0≤((2*m:ℕ):ℝ) by positivity) hm2
    (by norm_num; exact hℓ)
  have hD : 4*R≤D := hsc.1
  have hw (k : P.Index) := hW k (2*m) (by omega) hm2
  have h := hconc ρ hd P M N R hR hsize hcorner h0 h1 h2 β hβ hrel S ν D hν hS hD
    hRange hr m hm p q hc B hB W (S^a₀) (by positivity) (fun k => (hw k).1) (fun k => (hw k).2)
  have hbound := h.2.trans hsc.2
  have hcast : ENNReal.ofReal k₀≤((2*m:ℕ):ℝ≥0∞) := ENNReal.ofReal_le_natCast.2 hkm
  refine ⟨h.1.mono_exponent hcast,?_⟩
  rw [← toReal_eLpNorm h.1.aestronglyMeasurable]
  exact (ENNReal.toReal_mono h.1.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le hcast h.1.aestronglyMeasurable)).trans_eq
      (toReal_eLpNorm h.1.aestronglyMeasurable) |>.trans hbound
end OrientedLines


namespace OrientedLines
open Analysis MeasureTheory
open scoped ENNReal
variable {H Ω : Type} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H] [CompleteSpace H]
  [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem lpNorm_constantResponseDatum_le {Y : Ω→H} {k : ℕ} (hk : 0<k)
    (hY : AEStronglyMeasurable Y μ) (hNY : MemLp (fun ω => ‖Y ω‖) (↑k:ℝ≥0∞) μ) :
    MemLp (fun ω => ‖constantResponseDatum (Y ω)‖) (↑k:ℝ≥0∞) μ ∧
      lpNorm (fun ω => ‖constantResponseDatum (Y ω)‖) (↑k:ℝ≥0∞) μ ≤ 1+lpNorm (fun ω => ‖Y ω‖) (↑k:ℝ≥0∞) μ := by
  have hm := (continuous_constantResponseDatum.comp_aestronglyMeasurable hY).norm
  have h1 : MemLp (fun ω : Ω => (1:ℝ)) (↑k:ℝ≥0∞) μ := memLp_const _
  have hsum := h1.add hNY
  have hpoint (ω : Ω) : ‖‖constantResponseDatum (Y ω)‖‖ ≤ 1+‖Y ω‖ := by
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    exact norm_constantResponseDatum_le _
  refine ⟨hsum.mono' hm (.of_forall hpoint),(lpNorm_mono_real hsum hpoint).trans ?_⟩
  have he := lpNorm_add_le (f:=fun _ : Ω => (1:ℝ)) (g:=fun ω => ‖Y ω‖) h1 (by exact_mod_cast (show 1≤k by omega))
  have hc : lpNorm (fun _ : Ω => (1:ℝ)) (↑k:ℝ≥0∞) μ = 1 := by
    rw [lpNorm_const (by exact_mod_cast hk.ne') (IsProbabilityMeasure.ne_zero μ)]
    simp
  rw [hc] at he
  exact he
end OrientedLines

namespace OrientedLines
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial Analysis Discrete
open scoped ENNReal NNReal Topology RealInnerProductSpace
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 3000000
variable {dfix : ℕ} {T : ℝ} [Fact (0<T)] {J : Type} [Fintype J]

/-- A quadratic form in a finite direct sum of restricted minimizing fields. -/
noncomputable def retainedAugmentedQuadratic (m : StreamMultipliers dfix T) (U : Box 3) (D ν : ℝ)
    (P : J → Datum 3) (B : ConstantResponseSpace (ResponseDirectSum (fun _ : J => U.ResponseSpace)) →L[ℝ]
        ConstantResponseSpace (ResponseDirectSum (fun _ : J => U.ResponseSpace)))
    (z : (finite_retainedLines (dfix:=dfix) U D).toFinset → ℝ) : ℝ :=
  let Y := WithLp.toLp 2 (fun j => transformedMinimizer (U.responseVariations ν) (U.responseBase ν (P j))
    (1+U.responseCoefficientCLM ν (U.plaquetteRestrict (retainedPlaquette m U D z))))
  ⟪constantResponseDatum Y,B (constantResponseDatum Y)⟫

theorem continuous_retainedAugmentedQuadratic (m : StreamMultipliers dfix T) (U : Box 3) (D ν : ℝ)
    (P : J → Datum 3) (B : ConstantResponseSpace (ResponseDirectSum (fun _ : J => U.ResponseSpace)) →L[ℝ]
        ConstantResponseSpace (ResponseDirectSum (fun _ : J => U.ResponseSpace))) :
    Continuous (retainedAugmentedQuadratic m U D ν P B) := by
  let Y := fun z => WithLp.toLp 2 (fun j => transformedMinimizer (U.responseVariations ν) (U.responseBase ν (P j))
    (1+U.responseCoefficientCLM ν (U.plaquetteRestrict (retainedPlaquette m U D z))))
  have hY : Continuous Y := (PiLp.continuous_toLp 2 _).comp (continuous_pi fun j =>
    (U.continuous_responseMinimizer ν (P j)).comp (continuous_retainedPlaquetteRestrict m U D))
  have hZ := continuous_constantResponseDatum.comp hY
  exact hZ.inner (B.continuous.comp hZ)

theorem ae_retainedAugmentedQuadratic_eq (m : StreamMultipliers dfix T) (U : Box 3)
    (hU : 0<U.volume) (D ν : ℝ) (P : J → Datum 3)
    (B : ConstantResponseSpace (ResponseDirectSum (fun _ : J => U.ResponseSpace)) →L[ℝ]
        ConstantResponseSpace (ResponseDirectSum (fun _ : J => U.ResponseSpace))) :
    ∀ᵐ ω ∂environmentLaw dfix,
      retainedAugmentedQuadratic m U D ν P B (fun b => lineVar b.val ω) =
      let Y := WithLp.toLp 2 (fun j => transformedMinimizer (U.responseVariations ν) (U.responseBase ν (P j))
        (1+U.responseCoefficient ν (fun x k l => lineField dfix (streamLineCoeffs m x k l-
          omittedLineCoeffs (retainedLines U D) (streamLineCoeffs m x k l)) ω)))
      ⟪constantResponseDatum Y,B (constantResponseDatum Y)⟫ := by
  filter_upwards [ae_retainedPlaquette_eq m U D] with ω hω
  simp only [retainedAugmentedQuadratic, U.responseCoefficientCLM_apply hU, hω]

end OrientedLines

namespace OrientedLines
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial Analysis Discrete
open scoped ENNReal NNReal Topology RealInnerProductSpace
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 3000000
theorem exists_cutoff_augmented_quadratic_moment_bounds (C₀ : ℝ) (hC₀ : 0<C₀) :
    ∃ C E : ℝ, 0<C ∧ 0<E ∧ ∀ {J : Type} [Fintype J] {dfix : ℕ} (hd : dfix=2 ∨ dfix=3)
      (U : Box 3) (R : ℕ) (hR : 2≤R) (hsize : ∀ j,U.size j=R) (hn : U.plaquettes.Nonempty)
      (S ν D : ℝ) (hν : 1≤ν) (hS : ν≤S) (hD : 4*R≤D)
      (hRange : if dfix=2 then 1+Real.log (R:ℝ)≤C₀*Real.sqrt ν*S^(3/2:ℝ)
        else 1+Real.log (R:ℝ)≤C₀*S^2)
      (hr : 0<1/(R:ℝ)) (k : ℕ) (hk : 1≤k) (p q : J → Axis→ℝ)
      (hc : ∑ j, ((∑ i,p j i^2)+(∑ i,q j i^2))≤1)
      (B : ConstantResponseSpace (ResponseDirectSum (fun _ : J => U.ResponseSpace)) →L[ℝ]
        ConstantResponseSpace (ResponseDirectSum (fun _ : J => U.ResponseSpace))) (hB : ‖B‖≤1),
      let a := fun j : Axis => if j.val<dfix then S else ν
      let K := fun i : OrientedAxis dfix => ballComplCutoff (T:=2*Real.pi)
        (σ:=fun j : {j : Axis // j≠i.1} => a j.val)
        (fun j => by change 0 < (if j.val.val<dfix then S else ν); split <;> linarith) hr
      let m : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
      let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m i j)))
      let P : J → Datum 3 := fun j => (fun i => p j i/Real.sqrt (a i),fun i => Real.sqrt (a i)*q j i)
      let Y := fun ω => WithLp.toLp 2 (fun j => transformedMinimizer (U.responseVariations ν) (U.responseBase ν (P j))
        (1+U.responseCoefficient ν (κ ω)))
      let X := fun ω => ⟪constantResponseDatum (Y ω),B (constantResponseDatum (Y ω))⟫
      let X' := fun ω => retainedAugmentedQuadratic m U D ν P B (fun b => lineVar b.val ω)
      MemLp X (↑k : ℝ≥0∞) (environmentLaw dfix) ∧
      MemLp X' (↑k : ℝ≥0∞) (environmentLaw dfix) ∧
      lpNorm X' (↑k : ℝ≥0∞) (environmentLaw dfix)≤C*S^2*(k:ℝ)^2 ∧
      lpNorm (fun ω => X ω-X' ω) (↑k : ℝ≥0∞) (environmentLaw dfix)≤
        E*S^8*(k:ℝ)^4*Real.sqrt ((R:ℝ)/D) := by
  classical
  obtain ⟨A,L,hA,hL,hbounds⟩ := exists_cutoff_directSum_moment_bounds C₀ hC₀
  refine ⟨(L+1)^2,2*A*(L+1),by positivity,by positivity,?_⟩
  intro J inst dfix hd U R hR hsize hn S ν D hν hS hD hRange hr k hk p q hc B hB
  dsimp only
  let a := fun j : Axis => if j.val<dfix then S else ν
  let K := fun i : OrientedAxis dfix => ballComplCutoff (T:=2*Real.pi)
    (σ:=fun j : {j : Axis // j≠i.1} => a j.val)
    (fun j => by change 0 < (if j.val.val<dfix then S else ν); split <;> linarith) hr
  let m : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
  let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m i j)))
  let κ' := fun (ω : Environment dfix) x i j => lineField dfix
    (streamLineCoeffs m x i j-omittedLineCoeffs (retainedLines U D) (streamLineCoeffs m x i j)) ω
  let P : J → Datum 3 := fun j => (fun i => p j i/Real.sqrt (a i),fun i => Real.sqrt (a i)*q j i)
  let Y := fun ω => WithLp.toLp 2 (fun j => transformedMinimizer (U.responseVariations ν) (U.responseBase ν (P j))
        (1+U.responseCoefficient ν (κ ω)))
  let Y' := fun ω => WithLp.toLp 2 (fun j => transformedMinimizer (U.responseVariations ν) (U.responseBase ν (P j))
        (1+U.responseCoefficient ν (κ' ω)))
  let X := fun ω => ⟪constantResponseDatum (Y ω),B (constantResponseDatum (Y ω))⟫
  let X₀ := fun ω => ⟪constantResponseDatum (Y' ω),B (constantResponseDatum (Y' ω))⟫
  let X' := fun ω => retainedAugmentedQuadratic m U D ν P B (fun b => lineVar b.val ω)
  have hU : 0<U.volume := U.volume_pos_iff.mpr (fun j => by rw [hsize]; omega)
  have hκ x i j : AEStronglyMeasurable (fun ω => κ ω x i j) (environmentLaw dfix) :=
    (Lp.aestronglyMeasurable (lineField dfix (streamLineCoeffs m x i j))).congr (ae_lineField_streamLineCoeffs m x i j)
  have hκ' x i j : AEStronglyMeasurable (fun ω => κ' ω x i j) (environmentLaw dfix) :=
    Lp.aestronglyMeasurable (lineField dfix (streamLineCoeffs m x i j-omittedLineCoeffs (retainedLines U D) (streamLineCoeffs m x i j)))
  have hY : AEStronglyMeasurable Y (environmentLaw dfix) := aestronglyMeasurable_responseDirectSum U hU ν P hκ
  have hY' : AEStronglyMeasurable Y' (environmentLaw dfix) := aestronglyMeasurable_responseDirectSum U hU ν P hκ'
  have hh := hbounds hd U R hR hsize hn S ν D hν hS hD hRange hr k hk p q hc
  -- Normalize the local definitions before comparing the moment bounds.
  have hh' : MemLp (fun ω => ‖Y ω‖) (↑(2*k):ℝ≥0∞) (environmentLaw dfix) ∧
      MemLp (fun ω => ‖Y' ω‖) (↑(2*k):ℝ≥0∞) (environmentLaw dfix) ∧
      MemLp (fun ω => ‖Y' ω-Y ω‖) (↑(2*k):ℝ≥0∞) (environmentLaw dfix) ∧
      lpNorm (fun ω => ‖Y ω‖) (↑(2*k):ℝ≥0∞) (environmentLaw dfix)≤L*S*k ∧
      lpNorm (fun ω => ‖Y' ω‖) (↑(2*k):ℝ≥0∞) (environmentLaw dfix)≤L*S*k ∧
      lpNorm (fun ω => ‖Y' ω-Y ω‖) (↑(2*k):ℝ≥0∞) (environmentLaw dfix)≤A*S^7*(k:ℝ)^3*Real.sqrt ((R:ℝ)/D) := by
    simpa only [Y,Y',κ,κ',P,m,K,a] using hh
  clear hh
  obtain ⟨hNY,hNY',hNd,hb,hb',hdiff⟩ := hh' 
  have hS0 : 0<S := by linarith
  have hk0 : 0<k := hk
  have hY₁ := continuous_constantResponseDatum.comp_aestronglyMeasurable hY
  have hY₁' := continuous_constantResponseDatum.comp_aestronglyMeasurable hY'
  have hN₁ := lpNorm_constantResponseDatum_le (show 0<2*k by omega) hY hNY
  have hN₁' := lpNorm_constantResponseDatum_le (show 0<2*k by omega) hY' hNY'
  have heq : (fun ω => ‖constantResponseDatum (Y' ω)-constantResponseDatum (Y ω)‖) =
        fun ω => ‖Y' ω-Y ω‖ := funext fun ω => norm_constantResponseDatum_sub _ _
  have hNd₁ : MemLp (fun ω => ‖constantResponseDatum (Y' ω)-constantResponseDatum (Y ω)‖) (↑(2*k):ℝ≥0∞) (environmentLaw dfix) := heq.symm ▸ hNd
  have hSk : 1≤S*(k:ℝ) := one_le_mul_of_one_le_of_one_le (by linarith) (by exact_mod_cast hk)
  have hbd₁ : lpNorm (fun ω => ‖constantResponseDatum (Y ω)‖) (↑(2*k):ℝ≥0∞) (environmentLaw dfix)≤(L+1)*S*k :=
    hN₁.2.trans (by nlinarith only [hb,hSk])
  have hbd₁' : lpNorm (fun ω => ‖constantResponseDatum (Y' ω)‖) (↑(2*k):ℝ≥0∞) (environmentLaw dfix)≤(L+1)*S*k :=
    hN₁'.2.trans (by nlinarith only [hb',hSk])
  have hm := lpNorm_quadratic_le_sq B hB hk0 hY₁ hN₁.1
  have hm' := lpNorm_quadratic_le_sq B hB hk0 hY₁' hN₁'.1
  have hpert := lpNorm_quadratic_sub_le B hB hk0 hY₁' hY₁ hNd₁ hN₁'.1 hN₁.1
  rw [heq] at hpert
  have hae : X' =ᵐ[environmentLaw dfix] X₀ := ae_retainedAugmentedQuadratic_eq m U hU D ν P B
  have hX' : MemLp X' (↑k : ℝ≥0∞) (environmentLaw dfix) := (memLp_congr_ae hae).2 hm'.1
  have hd' : (fun ω => X ω-X' ω) =ᵐ[environmentLaw dfix] (fun ω => -(X₀ ω-X ω)) := by
    filter_upwards [hae] with ω hω
    rw [hω]
    ring
  refine ⟨hm.1,hX',?_,?_⟩
  · calc
      _ = lpNorm X₀ (↑k : ℝ≥0∞) (environmentLaw dfix) := lpNorm_congr_ae_line hae hm'.1
      _ ≤ ((L+1)*S*k)^2 := hm'.2.trans (pow_le_pow_left₀ lpNorm_nonneg hbd₁' 2)
      _ = _ := by ring
  · have he := lpNorm_congr_ae_line hd' hpert.1.neg
    rw [he]
    rw [lpNorm_fun_neg]
    calc
      _ ≤ lpNorm (fun ω => ‖Y' ω-Y ω‖) (↑(2*k) : ℝ≥0∞) (environmentLaw dfix) *
        (lpNorm (fun ω => ‖constantResponseDatum (Y' ω)‖) (↑(2*k) : ℝ≥0∞) (environmentLaw dfix)+
         lpNorm (fun ω => ‖constantResponseDatum (Y ω)‖) (↑(2*k) : ℝ≥0∞) (environmentLaw dfix)) := hpert.2
      _ ≤ (A*S^7*(k:ℝ)^3*Real.sqrt ((R:ℝ)/D))*((L+1)*S*k+(L+1)*S*k) :=
        mul_le_mul hdiff (add_le_add hbd₁' hbd₁) (add_nonneg lpNorm_nonneg lpNorm_nonneg) (by positivity)
      _ = _ := by ring


theorem exists_cutoff_rectangle_augmented_concentration (C₀ : ℝ) (hC₀ : 0<C₀) :
    ∃ C E : ℝ, 0<C ∧ 0<E ∧ ∀ {Ξ : Type*} [MeasurableSpace Ξ] (ρ : Measure Ξ)
      [IsProbabilityMeasure ρ] {dfix : ℕ} (hd : dfix=2 ∨ dfix=3)
      {U : Box 3} (P : Partition U) (M N R : ℕ) (hR : 2≤R)
      (hsize : ∀ k j,(P.cell k).size j=R)
      (hcorner : ∀ k j,(P.cell k).corner j=U.corner j+(R:ℤ)*(k j).val)
      (h0 : (P.grid 0).m=M) (h1 : (P.grid 1).m=M) (h2 : (P.grid 2).m=N)
      (β : ℝ) (hβ : 1≤β) (hrel : (N:ℝ)*β=M)
      (S ν D : ℝ) (hν : 1≤ν) (hS : ν≤S) (hD : 4*R≤D)
      (hRange : if dfix=2 then 1+Real.log (R:ℝ)≤C₀*Real.sqrt ν*S^(3/2:ℝ)
        else 1+Real.log (R:ℝ)≤C₀*S^2)
      (hr : 0<1/(R:ℝ)) (m : ℕ) (hm : 0<m)
      {J : P.Index → Type} [∀ k,Fintype (J k)]
      (p q : (k : P.Index) → J k → Axis→ℝ)
      (hc : ∀ k, ∑ j, ((∑ i,p k j i^2)+(∑ i,q k j i^2))≤1)
      (B : (k : P.Index) → ConstantResponseSpace (ResponseDirectSum (fun _ : J k => (P.cell k).ResponseSpace)) →L[ℝ]
        ConstantResponseSpace (ResponseDirectSum (fun _ : J k => (P.cell k).ResponseSpace))) (hB : ∀ k, ‖B k‖≤1)
      (W : P.Index → Ξ → ℝ) (Cw : ℝ) (hCw : 0≤Cw)
      (hW : ∀ k, MemLp (W k) (↑(2*m) : ℝ≥0∞) ρ)
      (hWb : ∀ k, lpNorm (W k) (↑(2*m) : ℝ≥0∞) ρ≤Cw),
      let a := fun j : Axis => if j.val<dfix then S else ν
      let K := fun i : OrientedAxis dfix => ballComplCutoff (T:=2*Real.pi)
        (σ:=fun j : {j : Axis // j≠i.1} => a j.val)
        (fun j => by change 0 < (if j.val.val<dfix then S else ν); split <;> linarith) hr
      let K₀ : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
      let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (K₀ i j)))
      let data : (k : P.Index) → J k → Datum 3 := fun k j =>
        (fun i => p k j i/Real.sqrt (a i),fun i => Real.sqrt (a i)*q k j i)
      let Y := fun k ω => WithLp.toLp 2 (fun j => transformedMinimizer
        ((P.cell k).responseVariations ν) ((P.cell k).responseBase ν (data k j))
        (1+(P.cell k).responseCoefficient ν (κ ω)))
      let X := fun k ω => ⟪constantResponseDatum (Y k ω),B k (constantResponseDatum (Y k ω))⟫
      MemLp (centeredWeightedAverage X W (environmentLaw dfix)) (↑(2*m):ℝ≥0∞) ((environmentLaw dfix).prod ρ) ∧
      lpNorm (centeredWeightedAverage X W (environmentLaw dfix)) (↑(2*m) : ℝ≥0∞)
        ((environmentLaw dfix).prod ρ) ≤
        (C*S^2*(2*m:ℕ)^3*Real.sqrt β*D/((M:ℝ)*R)+
          E*S^8*(2*m:ℕ)^4*Real.sqrt ((R:ℝ)/D))*Cw := by
  classical
  obtain ⟨C,E,hC,hE,hbounds⟩ := exists_cutoff_augmented_quadratic_moment_bounds C₀ hC₀
  refine ⟨12*C,2*E,by positivity,by positivity,?_⟩
  intro Ξ instΞ ρ instρ dfix hd U P M N R hR hsize hcorner h0 h1 h2 β hβ hrel
    S ν D hν hS hD hRange hr m hm J instJ p q hc B hB W Cw hCw hW hWb
  dsimp only
  let a := fun j : Axis => if j.val<dfix then S else ν
  let K := fun i : OrientedAxis dfix => ballComplCutoff (T:=2*Real.pi)
    (σ:=fun j : {j : Axis // j≠i.1} => a j.val)
    (fun j => by change 0 < (if j.val.val<dfix then S else ν); split <;> linarith) hr
  let K₀ : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
  let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (K₀ i j)))
  let data : (k : P.Index) → J k → Datum 3 := fun k j =>
    (fun i => p k j i/Real.sqrt (a i),fun i => Real.sqrt (a i)*q k j i)
  let Y := fun k ω => WithLp.toLp 2 (fun j => transformedMinimizer
    ((P.cell k).responseVariations ν) ((P.cell k).responseBase ν (data k j))
    (1+(P.cell k).responseCoefficient ν (κ ω)))
  let X := fun k ω => ⟪constantResponseDatum (Y k ω),B k (constantResponseDatum (Y k ω))⟫
  let F := fun k => retainedAugmentedQuadratic K₀ (P.cell k) D ν (data k) (B k)
  let X' := fun k (ω : Environment dfix) => F k (fun b => lineVar b.val ω)
  have hS0 : 0<S := by linarith
  have hR0 : 0<R := by omega
  have hRr : 0<(R:ℝ) := by exact_mod_cast hR0
  have hD0 : 0<D := by linarith
  have hM0 : 0<M := by rw [← h0]; exact P.pos 0
  have hN0 : 0<N := by rw [← h2]; exact P.pos 2
  have hNr : 0<(N:ℝ) := by exact_mod_cast hN0
  have hNM : N≤M := by exact_mod_cast (show (N:ℝ)≤M by nlinarith only [hrel,hβ,hNr])
  have hM (j : Axis) : (P.grid j).m≤M := by fin_cases j <;> simp [h0,h1,h2,hNM]
  have hcard := card_rectangle_partition P M N h0 h1 h2
  have hP : 0<Fintype.card P.Index := by rw [hcard]; positivity
  obtain ⟨L,hL,hDL,hL',-⟩ := exists_rectangleColor_modulus hRr hD M
  have hquad (k : P.Index) : MemLp (X k) (↑(2*m) : ℝ≥0∞) (environmentLaw dfix) ∧
      MemLp (X' k) (↑(2*m) : ℝ≥0∞) (environmentLaw dfix) ∧
      lpNorm (X' k) (↑(2*m) : ℝ≥0∞) (environmentLaw dfix)≤C*S^2*((2*m:ℕ):ℝ)^2 ∧
      lpNorm (fun ω => X k ω-X' k ω) (↑(2*m) : ℝ≥0∞) (environmentLaw dfix)≤
        E*S^8*((2*m:ℕ):ℝ)^4*Real.sqrt ((R:ℝ)/D) :=
    hbounds hd (P.cell k) R hR (hsize k)
      ((P.cell k).plaquettes_nonempty_of_size_pos (fun j => by rw [hsize]; omega))
      S ν D hν hS hD hRange hr (2*m) (by omega) (p k) (q k) (hc k) (B k) (hB k)
  have hF (k : P.Index) : Measurable (F k) :=
    (continuous_retainedAugmentedQuadratic K₀ (P.cell k) D ν (data k) (B k)).measurable
  have hh := lpNorm_rectangle_average_le_of_restriction P hR0 hL hsize hcorner hM hDL F hF W X
    m hm (B:=C*S^2*((2*m:ℕ):ℝ)^2) (C:=Cw)
    (δ:=E*S^8*((2*m:ℕ):ℝ)^4*Real.sqrt ((R:ℝ)/D))
    (by positivity) hCw (by positivity) hP
    (fun k => (hquad k).1) (fun k => (hquad k).2.1) hW (fun k => (hquad k).2.2.1) hWb (fun k => (hquad k).2.2.2)
  have hratio := rectangleColor_ratio_le hRr hD hM0 hN0 (by linarith : 0<β) hrel hL'
  rw [card_rectangle_colors] at hratio
  have hroot : Real.sqrt ((3*M*L^2:ℝ)/(Fintype.card P.Index:ℝ))≤6*Real.sqrt β*D/((M:ℝ)*R) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    rw [hcard]
    push_cast at *
    refine hratio.trans ?_
    have hM' : 0<(M:ℝ) := by exact_mod_cast hM0
    rw [div_pow,mul_pow,mul_pow]
    rw [show (6*Real.sqrt β)^2=36*β by rw [mul_pow,Real.sq_sqrt (by linarith : 0≤β)]; ring]
    apply div_le_div_of_nonneg_right _ (by positivity)
    nlinarith only [mul_nonneg (show 0≤β by linarith) (sq_nonneg D)]
  have hmavg : MemLp (centeredWeightedAverage X W (environmentLaw dfix)) (↑(2*m):ℝ≥0∞) ((environmentLaw dfix).prod ρ) := by
    exact (memLp_finsetSum _ (fun j _ =>
      (memLp_lpNorm_mul_prod (show 0<2*m by omega) (lpNorm_center_le_two (show 0<2*m by omega) (hquad j).1).1 (hW j)).1)).const_mul _
  refine ⟨hmavg,?_⟩
  calc
    _ ≤ _ := hh
    _ ≤ (m:ℝ)*(6*Real.sqrt β*D/((M:ℝ)*R))*(2*(C*S^2*((2*m:ℕ):ℝ)^2)*Cw)+
        2*(E*S^8*((2*m:ℕ):ℝ)^4*Real.sqrt ((R:ℝ)/D))*Cw := by gcongr
    _ ≤ _ := by
      push_cast
      rw [show 12*C*S^2*(2*(m:ℝ))^3*Real.sqrt β*D/((M:ℝ)*R)=
        2*((m:ℝ)*(6*Real.sqrt β*D/((M:ℝ)*R))*(2*(C*S^2*(2*m:ℝ)^2))) by ring]
      have hpos : 0≤(m:ℝ)*(6*Real.sqrt β*D/((M:ℝ)*R))*(2*(C*S^2*(2*m:ℝ)^2)) := by positivity
      nlinarith only [mul_nonneg hpos hCw]

theorem exists_cutoff_rectangle_augmented_inverse_power (C₀ : ℝ) (hC₀ : 0<C₀) (a₀ N₀ : ℕ) (K₁ : ℝ) (hK₁ : 0<K₁) :
    ∃ S₀ : ℝ, 2≤S₀ ∧ ∀ {Ξ : Type*} [MeasurableSpace Ξ] (ρ : Measure Ξ)
      [IsProbabilityMeasure ρ] {dfix : ℕ} (hd : dfix=2 ∨ dfix=3)
      {U : Box 3} (P : Partition U) (M N R : ℕ) (hR : 2≤R)
      (hsize : ∀ k j,(P.cell k).size j=R)
      (hcorner : ∀ k j,(P.cell k).corner j=U.corner j+(R:ℤ)*(k j).val)
      (h0 : (P.grid 0).m=M) (h1 : (P.grid 1).m=M) (h2 : (P.grid 2).m=N)
      (β : ℝ) (hβ : 1≤β) (hrel : (N:ℝ)*β=M)
      (S ν : ℝ) (hν : 1≤ν) (hS : ν≤S) (hlarge : S₀≤S) (hβs : β≤2*Real.sqrt S)
      (hℓ : (R:ℝ)*S^(2*(a₀+17+N₀+2)+(a₀+17)+N₀+3)≤(M:ℝ)*R)
      (hRange : if dfix=2 then 1+Real.log (R:ℝ)≤C₀*Real.sqrt ν*S^(3/2:ℝ)
        else 1+Real.log (R:ℝ)≤C₀*S^2)
      (hr : 0<1/(R:ℝ)) (k₀ : ℝ) (hk₀ : 2≤k₀) (hk₁ : k₀≤K₁*Real.log S)
      {J : P.Index → Type} [∀ k,Fintype (J k)]
      (p q : (k : P.Index) → J k → Axis→ℝ)
      (hc : ∀ k, ∑ j, ((∑ i,p k j i^2)+(∑ i,q k j i^2))≤1)
      (B : (k : P.Index) → ConstantResponseSpace (ResponseDirectSum (fun _ : J k => (P.cell k).ResponseSpace)) →L[ℝ]
        ConstantResponseSpace (ResponseDirectSum (fun _ : J k => (P.cell k).ResponseSpace))) (hB : ∀ k, ‖B k‖≤1)
      (W : P.Index → Ξ → ℝ)
      (_hW : ∀ k (m : ℕ), 2≤m → (m:ℝ)≤S^2 → MemLp (W k) (↑m : ℝ≥0∞) ρ ∧
        lpNorm (W k) (↑m : ℝ≥0∞) ρ≤S^a₀),
      let a := fun j : Axis => if j.val<dfix then S else ν
      let K := fun i : OrientedAxis dfix => ballComplCutoff (T:=2*Real.pi)
        (σ:=fun j : {j : Axis // j≠i.1} => a j.val)
        (fun j => by change 0 < (if j.val.val<dfix then S else ν); split <;> linarith) hr
      let K₀ : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
      let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (K₀ i j)))
      let data : (k : P.Index) → J k → Datum 3 := fun k j =>
        (fun i => p k j i/Real.sqrt (a i),fun i => Real.sqrt (a i)*q k j i)
      let Y := fun k ω => WithLp.toLp 2 (fun j => transformedMinimizer
        ((P.cell k).responseVariations ν) ((P.cell k).responseBase ν (data k j))
        (1+(P.cell k).responseCoefficient ν (κ ω)))
      let X := fun k ω => ⟪constantResponseDatum (Y k ω),B k (constantResponseDatum (Y k ω))⟫
      MemLp (centeredWeightedAverage X W (environmentLaw dfix)) (ENNReal.ofReal k₀) ((environmentLaw dfix).prod ρ) ∧
      lpNorm (centeredWeightedAverage X W (environmentLaw dfix)) (ENNReal.ofReal k₀)
        ((environmentLaw dfix).prod ρ) ≤ 1/S^N₀ := by
  classical
  obtain ⟨C,E,hC,hE,hconc⟩ := exists_cutoff_rectangle_augmented_concentration C₀ hC₀
  let S₀ := max 2 (max C (max E (2*K₁)))
  have hS₀ : 2≤S₀ := le_max_left _ _
  refine ⟨S₀,hS₀,?_⟩
  intro Ξ instΞ ρ instρ dfix hd U P M N R hR hsize hcorner h0 h1 h2 β hβ hrel
    S ν hν hS hlarge hβs hℓ hRange hr k₀ hk₀ hk₁ J instJ p q hc B hB W hW
  dsimp only
  have hS2 : 2≤S := hS₀.trans hlarge
  have hS0 : 0<S := by linarith
  have hCS : C≤S := (le_max_left C _).trans ((le_max_right 2 _).trans hlarge)
  have hES : E≤S := (le_max_left E _).trans ((le_max_right C _).trans ((le_max_right 2 _).trans hlarge))
  have hKS : 2*K₁≤S := (le_max_right E _).trans ((le_max_right C _).trans ((le_max_right 2 _).trans hlarge))
  let m := ⌈k₀/2⌉₊
  have hm : 0<m := by
    have h1 : (1:ℝ)≤m := (show (1:ℝ)≤k₀/2 by linarith).trans (Nat.le_ceil _)
    exact_mod_cast h1
  have hkm : k₀≤(2*m:ℕ) := by
    push_cast
    have hh : k₀/2≤(m:ℝ) := Nat.le_ceil _
    linarith
  have hm2 : ((2*m:ℕ):ℝ)≤S^2 := by
    have hh : (m:ℝ)<k₀/2+1 := Nat.ceil_lt_add_one (by linarith : 0≤k₀/2)
    have hk₂ : (2*m:ℕ)≤2*k₀ := by push_cast; linarith
    calc
      _ ≤ 2*k₀ := hk₂
      _ ≤ (2*K₁)*S := by
        have h := Real.log_le_sub_one_of_pos hS0
        nlinarith only [hk₁,mul_le_mul_of_nonneg_left (show Real.log S≤S by linarith) hK₁.le]
      _ ≤ S^2 := by rw [pow_two]; exact mul_le_mul_of_nonneg_right hKS hS0.le
  let D := (R:ℝ)*S^(2*(a₀+17+N₀+2))
  have hRr : 0<(R:ℝ) := by exact_mod_cast (show 0<R by omega)
  have hsc := rectangle_scale_polynomial a₀ 2 N₀ hS2 hRr (show 0≤β by linarith) hβs hC.le hCS hE.le hES
    (show 0≤S^a₀ by positivity) (le_refl (S^a₀)) (show 0≤((2*m:ℕ):ℝ) by positivity) hm2
    (by norm_num; exact hℓ)
  have hD : 4*R≤D := hsc.1
  have hw (k : P.Index) := hW k (2*m) (by omega) hm2
  have h := hconc ρ hd P M N R hR hsize hcorner h0 h1 h2 β hβ hrel S ν D hν hS hD
    hRange hr m hm p q hc B hB W (S^a₀) (by positivity) (fun k => (hw k).1) (fun k => (hw k).2)
  have hbound := h.2.trans hsc.2
  have hcast : ENNReal.ofReal k₀≤((2*m:ℕ):ℝ≥0∞) := ENNReal.ofReal_le_natCast.2 hkm
  refine ⟨h.1.mono_exponent hcast,?_⟩
  rw [← toReal_eLpNorm h.1.aestronglyMeasurable]
  exact (ENNReal.toReal_mono h.1.eLpNorm_ne_top
    (eLpNorm_le_eLpNorm_of_exponent_le hcast h.1.aestronglyMeasurable)).trans_eq
      (toReal_eLpNorm h.1.aestronglyMeasurable) |>.trans hbound

end OrientedLines
