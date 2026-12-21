module

public import OrientedLines.Model.PotentialConcentration
public import OrientedLines.Model.ProjectionWeights

/-! # The weighted spatial averages in the projection estimate of Lemma 4.5 -/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter MvPolynomial
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The shift of the normalized flux datum from the added Fourier band. -/
noncomputable def Discrete.Box.bandShift (U : Box 3)
    (m : StreamMultipliers dfix (2*Real.pi)) (a p : Axis → ℝ)
    (ω : Environment dfix) (i : Axis) : ℝ :=
  (Real.sqrt (a i))⁻¹ * U.edgeMean (U.streamOp (multiplierPlaquette m ω)
    (constField (fun j => p j / Real.sqrt (a j)))) i

theorem isLineForm_bandShift (U : Box 3)
    (m : StreamMultipliers dfix (2*Real.pi)) (a p : Axis → ℝ) (i : Axis) :
    IsLineForm (fun ω => U.bandShift m a p ω i) :=
  (IsLineForm.edgeMean U _ (fun x j => IsLineForm.streamOp U m
    (constField (fun l => p l / Real.sqrt (a l))) x j) i).const_mul _

private noncomputable def projectionPolynomial {J : Type} [DecidableEq J]
    (S : ℝ) (j : J) : MvPolynomial (J × Option Axis) ℝ :=
  X (j,none)^2 * (1 + ∑ i : Axis, (C (144*S^4) * X (j,some i))^2)

private theorem projectionPolynomial_bounds {J : Type} [DecidableEq J]
    {S : ℝ} (hS : 100000000 ≤ S) (j : J) :
    (projectionPolynomial S j).totalDegree ≤ 4 ∧
    coeffAbsSum (projectionPolynomial S j) ≤ S^9 := by
  let W : Axis → MvPolynomial (J × Option Axis) ℝ := fun i => C (144*S^4) * X (j,some i)
  have hd (i : Axis) : (W i).totalDegree ≤ 1 := by
    unfold W
    exact (totalDegree_mul _ _).trans (by rw [totalDegree_C,totalDegree_X,zero_add])
  have hX (i : Option Axis) : coeffAbsSum (X (j,i) : MvPolynomial (J × Option Axis) ℝ) = 1 := by
    rw [X,coeffAbsSum_monomial,abs_one]
  unfold projectionPolynomial
  constructor
  · rw [show (4:ℕ) = 2 + 2 by rfl]
    refine (totalDegree_mul _ _).trans (Nat.add_le_add
      (show (X (j,none) ^ 2 : MvPolynomial (J × Option Axis) ℝ).totalDegree ≤ 2 from
        (totalDegree_pow _ _).trans (by simp)) ?_)
    refine (totalDegree_add _ _).trans (max_le (by simp) (totalDegree_finsetSum_le ?_))
    intro i _
    exact (totalDegree_pow _ _).trans (by linarith [hd i])
  · have hW (i : Axis) : coeffAbsSum (W i ^ 2) ≤ (144*S^4)^2 := by
      refine (coeffAbsSum_pow_le _ _).trans_eq ?_
      simp only [W,coeffAbsSum_C_mul,hX,abs_of_nonneg (by positivity : 0 ≤ 144*S^4),mul_one]
    have h₀ : coeffAbsSum (X (j,none)^2 : MvPolynomial (J × Option Axis) ℝ) ≤ 1 :=
      (coeffAbsSum_pow_le _ _).trans_eq (by rw [hX,one_pow])
    refine (coeffAbsSum_mul_le _ _).trans ((mul_le_of_le_one_left (coeffAbsSum_nonneg _) h₀).trans ?_)
    refine (coeffAbsSum_add_le _ _).trans ?_
    rw [coeffAbsSum_one]
    refine (add_le_add_right ((coeffAbsSum_sum_le _ _).trans (sum_le_sum fun i _ => hW i)) _).trans ?_
    rw [Finset.sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have h1 : 1 ≤ S^8 := one_le_pow₀ (by linarith)
    have h2 := mul_le_mul_of_nonneg_right hS (show 0 ≤ S^8 by positivity)
    norm_num
    linarith only [h1,h2]

/-- A single low-frequency linear form per cell. The concentration error is
uniform over these forms, so the estimate can be summed over the Fourier expansion. -/
theorem exists_cutoff_rectangle_weighted_potential
    (C₀ c₀ : ℝ) (hC₀ : 0<C₀) (hc₀ : 0<c₀)
    (N₀ : ℕ) (K₁ : ℝ) (hK₁ : 0<K₁) :
    ∃ S₀ : ℝ, 100000000≤S₀ ∧ ∀
      {dfix : ℕ} (hdim : dfix=2 ∨ dfix=3) (e : ℕ ≃ LineIndex dfix)
      {U : Box 3} (P : Partition U) (M N R : ℕ) (hR : 2≤R)
      (hsize : ∀ k j,(P.cell k).size j=R)
      (hcorner : ∀ k j,(P.cell k).corner j=U.corner j+(R:ℤ)*(k j).val)
      (h0 : (P.grid 0).m=M) (h1 : (P.grid 1).m=M) (h2 : (P.grid 2).m=N)
      (β : ℝ) (hβ : 1≤β) (hrel : (N:ℝ)*β=M)
      (S ν : ℝ) (hν : 3≤ν) (hS : ν≤S) (hlarge : S₀≤S) (hβs : β≤2*Real.sqrt S)
      (hℓ : (R:ℝ)*S^(2*(9+28+17+(N₀+1)+2)+(9+28+17)+(N₀+1)+3)≤(M:ℝ)*R)
      (hRange : if dfix=2 then 1+Real.log (R:ℝ)≤C₀*Real.sqrt ν*S^(3/2:ℝ)
        else 1+Real.log (R:ℝ)≤C₀*S^2)
      (hRangeLower : c₀*S^(3/2:ℝ)≤1+Real.log (R:ℝ))
      (k : ℕ) (hk : 2 ≤ k) (hk' : (k:ℝ) ≤ K₁*Real.log S)
      (L : ℝ) (hRL : (R:ℝ) ≤ L) (hlog : Real.log L ≤ C₀*S^2)
      (p : Axis → ℝ) (hp : ∑ i, (p i)^2 ≤ 1)
      (z : P.Index → lp (fun _ : LineIndex dfix => ℝ) 2)
      (hz : ∀ j, ‖z j‖^2 ≤ 1) (hz' : ∀ j b, |z j b| ≤ 1/(R:ℝ)),
      let μ := environmentLaw dfix
      let a := fun i : Axis => if i.val < dfix then S else ν
      let σ := lineStreamDiagonal dfix S ν
      let hσ := lineStreamDiagonal_pos (dfix:=dfix) (by linarith : 0 < S) (by linarith : 0 < ν)
      let m₀ := lineCutoffMultipliers σ hσ (inv_pos.mpr (by positivity : 0 < (R:ℝ)))
      let m₁ := lineCutoffMultipliers σ hσ (inv_pos.mpr (lt_of_lt_of_le (by positivity : 0 < (R:ℝ)) hRL))
      (∀ j x l r, ⟪z j,streamLineCoeffs m₀ x l r⟫ = 0) →
      let hU (j : P.Index) : 0 < (P.cell j).volume :=
        (P.cell j).volume_pos_iff.mpr fun i => by rw [hsize]; omega
      let H := fun j => (P.cell j).bandShift (m₁-m₀) a p
      let X := fun j ω => (P.cell j).potentialMass (hU j) (by linarith : 0 < ν)
        (multiplierPlaquette m₀ ω) a R
      let V := fun j => ∫ ω, ∑ i, (H j ω i)^2 ∂μ
      let D := 4*(Real.exp 2)^2*k
      let F := fun ω => (Fintype.card P.Index : ℝ)⁻¹ * ∑ j, (lineField dfix (z j) ω)^2 *
        (X j ω * (1 + ∑ i, (H j ω i)^2))
      MemLp F k μ ∧ lpNorm F k μ ≤ 4/S^N₀ +
        (Fintype.card P.Index : ℝ)⁻¹ * ∑ j, (∫ ω, X j ω ∂μ) * (D * (1+D*V j)) := by
  classical
  obtain ⟨S₁,hS₁,hconc⟩ := exists_cutoff_rectangle_potential_concentration C₀ c₀ hC₀ hc₀
    4 9 0 N₀ (by norm_num) K₁ hK₁
  let S₀ := max 100000000 (max S₁ (Real.pi*(C₀+Real.log 5)/8))
  refine ⟨S₀,le_max_left _ _,?_⟩
  intro dfix hdim e U P M N R hR hsize hcorner h0 h1 h2 β hβ hrel S ν hν hS hlarge hβs hℓ
    hRange hRangeLower k hk hk' L hRL hlog p hp z hz hz'
  dsimp only
  intro hcan
  have hlarge' : 100000000 ≤ S := (le_max_left _ _).trans hlarge
  have hS' : S₁ ≤ S := (le_max_left _ _).trans ((le_max_right _ _).trans hlarge)
  have hbig : Real.pi*(C₀+Real.log 5)/8 ≤ S :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hlarge)
  have hν₀ : 0 < ν := by linarith
  have hR₁ : 1 ≤ (R:ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
  have hR₀ : 0 < (R:ℝ) := zero_lt_one.trans_le hR₁
  have hL₀ := hR₀.trans_le hRL
  let μ := environmentLaw dfix
  let a := fun i : Axis => if i.val < dfix then S else ν
  let σ := lineStreamDiagonal dfix S ν
  have hσ := lineStreamDiagonal_pos (dfix:=dfix) (by linarith : 0 < S) hν₀
  let m₀ := lineCutoffMultipliers σ hσ (inv_pos.mpr hR₀)
  let m₁ := lineCutoffMultipliers σ hσ (inv_pos.mpr hL₀)
  let hU (j : P.Index) : 0 < (P.cell j).volume :=
    (P.cell j).volume_pos_iff.mpr fun i => by rw [hsize]; omega
  let H := fun j => (P.cell j).bandShift (m₁-m₀) a p
  let X₀ := fun j ω => (P.cell j).potentialMass (hU j) hν₀ (multiplierPlaquette m₀ ω) a R
  let W := fun j ω => (lineField dfix (z j) ω)^2 * (1 + ∑ i, (H j ω i)^2)
  have ha (i : Axis) : 1 ≤ a i := by unfold a; split <;> linarith
  have hσ₁ (i j) : 1 ≤ σ i j := ha _
  have hσs (i j) : σ i j ≤ S := by unfold σ lineStreamDiagonal; split <;> linarith
  have hs : 1 ≤ S := by linarith
  have hS4 : 100000000 ≤ S^4 := hlarge'.trans (by simpa using pow_le_pow_right₀ hs (show 1≤4 by omega))
  have hm {T : ℝ} (hT : 1 ≤ T) (ht : T ≤ L) (i j) :
      ‖lineCutoffMultipliers σ hσ (inv_pos.mpr (zero_lt_one.trans_le hT)) i j‖ ≤ S^4 := by
    have hb := cutoff_multipliers_sq_le_power σ hσ₁ hσs hs hT hC₀.le
      ((Real.log_le_log (zero_lt_one.trans_le hT) ht).trans hlog) hbig i j
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ S^4)).mp
      (hb.trans (le_self_pow₀ (one_le_pow₀ hs) (by norm_num)))
  have hforms (j : P.Index) := exists_band_mean_lineForms_global (P.cell j) (hU j)
    (fun i => by rw [hsize]; omega) σ hσ (R:ℝ) L (S^4) hR₁ hRL hS4 a ha p hp
    (hm hR₁ hRL) (hm (hR₁.trans hRL) le_rfl)
  choose ζ hζ₂ hζ hcancel hH using hforms
  let b : P.Index × Option Axis → lp (fun _ : LineIndex dfix => ℝ) 2 :=
    fun j => Option.elim j.2 (z j.1) (ζ j.1)
  have hb (j : P.Index × Option Axis) : ‖b j‖^2 ≤ 1 := by
    rcases j with ⟨j, _ | i⟩
    · exact hz j
    · exact hζ₂ j i
  have hb' (j : P.Index × Option Axis) (l) : |b j l| ≤ S^0/(R:ℝ) := by
    rw [pow_zero]
    rcases j with ⟨j, _ | i⟩
    · exact hz' j l
    · exact hζ j i l
  have hb₀ (j : P.Index × Option Axis) (x l r) : ⟪b j,streamLineCoeffs m₀ x l r⟫ = 0 := by
    rcases j with ⟨j, _ | i⟩
    · exact hcan j x l r
    · exact hcancel j i x l r
  have hc₀' := hconc hdim e P M N R hR hsize hcorner h0 h1 h2 β hβ hrel S ν (by linarith)
    hS hS' hβs hℓ hRange hRangeLower (one_div_pos.mpr hR₀) (k:ℝ) (by exact_mod_cast hk) hk'
    b hb hb' (projectionPolynomial S) (fun j => (projectionPolynomial_bounds hlarge' j).1)
    (fun j => (projectionPolynomial_bounds hlarge' j).2)
  simp only [one_div] at hc₀'
  have hc := hc₀' hb₀
  rw [ENNReal.ofReal_natCast] at hc
  let W' := fun j ω => eval (fun i => lineField dfix (b i) ω) (projectionPolynomial S j)
  have he : dependentCenteredAverage X₀ W' μ =ᵐ[μ] dependentCenteredAverage X₀ W μ := by
    filter_upwards [ae_all_iff.2 hH] with ω hω
    have hW (j : P.Index) : W' j ω = W j ω := by
      have heq (i : Axis) : H j ω i = (144*S^4) * lineField dfix (ζ j i) ω := hω j i
      simp [W', W, projectionPolynomial, b, heq, Option.elim]
    simp only [dependentCenteredAverage,hW]
  have hmem := MemLp.ae_eq he hc.1
  have hnorm := (lpNorm_congr_ae_line he.symm hc.1).le.trans hc.2
  have hw (j : P.Index) := lpNorm_projection_weight_le (z j) (hz j) (H j)
    (isLineForm_bandShift (P.cell j) (m₁-m₀) a p) (k:=k) (by omega)
  have h := lpNorm_average_mul_le (p:=(k:ℝ≥0∞)) (by exact_mod_cast (show 1 ≤ k by omega))
    X₀ W (fun j => (hw j).1) hmem
  have hEq : (fun ω => (Fintype.card P.Index : ℝ)⁻¹ * ∑ j, (lineField dfix (z j) ω)^2 *
        (X₀ j ω * (1 + ∑ i, (H j ω i)^2))) =
      fun ω => (Fintype.card P.Index : ℝ)⁻¹ * ∑ j, X₀ j ω * W j ω := by
    funext ω
    simp only [W, mul_left_comm (X₀ _ _) _ _]
  rw [hEq]
  refine ⟨h.1,h.2.trans (add_le_add hnorm (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by positivity)))⟩
  intro j _
  have hpos : 0 ≤ ∫ ω, X₀ j ω ∂μ :=
    integral_nonneg fun ω => (P.cell j).potentialMass_nonneg (hU j) hν₀ _ _ _
  rw [abs_of_nonneg hpos]
  exact mul_le_mul_of_nonneg_left (hw j).2 hpos

end OrientedLines
