module

public import OrientedLines.Model.WeightedPotential
public import OrientedLines.Model.ProfileSquare
public import OrientedLines.Model.BandProjection

/-! # The projection term for the shifted trials in Lemma 4.5 -/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private theorem shifted_coefficients_sq_le (p q H : Axis → ℝ)
    (hpq : ∑ i, (p i)^2 + ∑ i, (q i)^2 ≤ 1) :
    ∑ i, (3 * Sum.elim p (fun j => q j - H j) i)^2 ≤ 18 * (1 + ∑ i, (H i)^2) := by
  have h : ∑ i, (q i - H i)^2 ≤ ∑ i, 2 * ((q i)^2 + (H i)^2) :=
    sum_le_sum fun i _ => by nlinarith [sq_nonneg (q i + H i)]
  rw [← Finset.mul_sum,Finset.sum_add_distrib] at h
  simp only [Fintype.sum_sum_type,Sum.elim_inl,Sum.elim_inr,mul_pow,← Finset.mul_sum]
  linarith only [hpq,h,show 0 ≤ ∑ i, (p i)^2 from sum_nonneg fun _ _ => sq_nonneg _]

/-- We compare the squared potential for the shifted datum with the sum
for the six normalized basis data, before taking any expectation. -/
theorem Discrete.Box.shifted_potential_le (U : Box 3) (hU : 0 < U.volume)
    {ν : ℝ} (hν : 0 < ν) (κ : Site 3 → Axis → Axis → ℝ)
    (a p q H : Axis → ℝ) (R : ℝ) (hpq : ∑ i, (p i)^2 + ∑ i, (q i)^2 ≤ 1) :
    let c := Sum.elim p (fun i => q i - H i)
    let u := U.minimisingPotential hU (fun _ _ => hν) κ (datumEquiv 3 (Box.normalizationWeight a * c))
    ∑ x : ↥U.vertices, U.vertexWeight x.val / (U.volume:ℝ) * (((u : Site 3 → ℝ) x.val) / R)^2 ≤
      18 * (U.potentialMass hU hν κ a R * (1 + ∑ i, (H i)^2)) := by
  intro c u
  let v := fun i => (U.minimisingPotential hU (fun _ _ => hν) κ (normalizedBasisP a i) : Site 3 → ℝ)
  have he (x : Site 3) : (u : Site 3 → ℝ) x / R = ∑ i, (3 * c i) * (v i x / R) := by
    have h : (u : Site 3 → ℝ) x = ∑ i, (3 * c i) * v i x := by
      unfold u
      rw [← sum_normalizedBasisP a c,map_sum]
      simp [v]
    rw [h,Finset.sum_div]
    simp only [mul_div_assoc]
  unfold potentialMass
  rw [Finset.sum_mul,Finset.mul_sum]
  apply sum_le_sum
  intro x _
  rw [he]
  have h := (sum_mul_sq_le_sq_mul_sq univ (fun i => 3 * c i) (fun i => v i x.val / R)).trans
    (mul_le_mul_of_nonneg_right (shifted_coefficients_sq_le p q H hpq) (sum_nonneg fun _ _ => sq_nonneg _))
  exact (mul_le_mul_of_nonneg_left h (div_nonneg (U.vertexWeight_pos x.val).le
    (show (0:ℝ) ≤ U.volume by positivity))).trans_eq (by unfold v; ring)

private theorem lpNorm_of_average_majorants {Ω J I : Type*} [MeasurableSpace Ω]
    [Fintype J] [Fintype I] {μ : Measure Ω} {p : ℝ≥0∞} (hp : 1 ≤ p)
    {ν B : ℝ} (hν : 0 < ν) (D : J → Ω → ℝ) (hD : ∀ j ω, 0 ≤ D j ω)
    (hm : ∀ j, AEMeasurable (D j) μ) (F : I → J → Ω → ℝ)
    (hd : ∀ j, ∀ᵐ ω ∂μ, D j ω ≤ 4/ν * ∑ i, F i j ω)
    (hb : ∀ i, ∃ G : Ω → ℝ, MemLp G p μ ∧ lpNorm G p μ ≤ B ∧
      ∀ᵐ ω ∂μ, (Fintype.card J : ℝ)⁻¹ * (∑ j, F i j ω) ≤ G ω) :
    let Y := fun ω => (Fintype.card J : ℝ)⁻¹ * ∑ j, D j ω
    MemLp Y p μ ∧ lpNorm Y p μ ≤ 4/ν * (Fintype.card I : ℝ) * B := by
  intro Y
  choose G hG hG' hG'' using hb
  let Z := (4/ν) • ∑ i, G i
  have hZ : MemLp Z p μ := (memLp_finsetSum' univ fun i _ => hG i).const_smul _
  have hY : AEStronglyMeasurable Y μ := by
    apply AEMeasurable.aestronglyMeasurable
    apply aemeasurable_const.mul
    convert (Finset.aemeasurable_sum univ (fun i _ => hm i)) using 1
    funext ω
    rw [Finset.sum_apply]
  have hle : ∀ᵐ ω ∂μ, ‖Y ω‖ ≤ Z ω := by
    filter_upwards [ae_all_iff.2 hd,ae_all_iff.2 hG''] with ω hω hω'
    have hc : 0 ≤ (Fintype.card J : ℝ)⁻¹ := by positivity
    unfold Y Z
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hc (sum_nonneg fun j _ => hD j ω))]
    refine (mul_le_mul_of_nonneg_left (sum_le_sum (fun j _ => hω j)) hc).trans ?_
    rw [← Finset.mul_sum,Finset.sum_comm,mul_left_comm,Finset.mul_sum univ,Pi.smul_apply,
      smul_eq_mul,Finset.sum_apply]
    exact mul_le_mul_of_nonneg_left (sum_le_sum fun i _ => hω' i) (by positivity)
  refine ⟨hZ.mono' hY hle,le_trans (b:=lpNorm Z p μ) ?_ ?_⟩
  · rw [← toReal_eLpNorm hY,← toReal_eLpNorm hZ.aestronglyMeasurable]
    exact ENNReal.toReal_mono hZ.eLpNorm_ne_top (eLpNorm_mono_ae_real hle)
  · unfold Z
    rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg (by positivity : 0 ≤ 4/ν),mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    refine (lpNorm_sum_le (fun i _ => hG i) hp).trans ((sum_le_sum (fun i _ => hG' i)).trans_eq ?_)
    rw [Finset.sum_const,card_univ,nsmul_eq_mul]

/-- The squared norm of the projected correction for a single trial. -/
noncomputable def Discrete.Box.projectionEnergy (U : Box 3) (hU : 0 < U.volume)
    {ν : ℝ} (hν : 0 < ν) (m₀ m : StreamMultipliers dfix (2*Real.pi))
    (a p q : Axis → ℝ) (ω : Environment dfix) : ℝ :=
  let c := Sum.elim p (fun i => q i - U.bandShift m a p ω i)
  ‖U.projectedResponse hU hν (multiplierPlaquette m₀ ω) (multiplierPlaquette m ω)
    (datumEquiv 3 (Box.normalizationWeight a * c))‖^2

private theorem projectionEnergy_measurable (U : Box 3) (hU : 0 < U.volume)
    {ν : ℝ} (hν : 0 < ν) (m₀ m : StreamMultipliers dfix (2*Real.pi)) (a p q : Axis → ℝ) :
    AEMeasurable (U.projectionEnergy hU hν m₀ m a p q) (environmentLaw dfix) := by
  let c := fun ω => Sum.elim p (fun i => q i - U.bandShift m a p ω i)
  have hc (i : Axis ⊕ Axis) : AEMeasurable (fun ω => c ω i) (environmentLaw dfix) := by
    cases i with
    | inl i => exact aemeasurable_const
    | inr i =>
      exact aemeasurable_const.sub
        ((isLineForm_bandShift U m a p i).lpNorm_le_variance (k:=1) le_rfl).1.aemeasurable
  exact (aestronglyMeasurable_projectedResponse U hU hν m₀ m a c hc).norm.aemeasurable.pow_const 2

private theorem lpNorm_projectionEnergy_of_profiles {U : Box 3} (P : Partition U)
    {R L ν B : ℝ} (hR : 1 ≤ R) (hRL : R ≤ L) (hν : 0 < ν)
    (hU : ∀ j, 0 < (P.cell j).volume) (hsize : ∀ j i, ((P.cell j).size i:ℝ) ≤ R)
    (σ : ∀ i : OrientedAxis dfix, {j : Axis // j ≠ i.1} → ℝ)
    (hσ : ∀ i j, 0 < σ i j) (a p q : Axis → ℝ) (hpq : ∑ i, (p i)^2 + ∑ i, (q i)^2 ≤ 1)
    {k : ℝ≥0∞} (hk : 1 ≤ k) (hB : 0 ≤ B) :
    let μ := environmentLaw dfix
    let hR₀ := zero_lt_one.trans_le hR
    let hL₀ := hR₀.trans_le hRL
    let m₀ := lineCutoffMultipliers σ hσ (inv_pos.mpr hR₀)
    let m := lineCutoffMultipliers σ hσ (inv_pos.mpr hL₀) - m₀
    let A := fun j ω => (P.cell j).potentialMass (hU j) hν (multiplierPlaquette m₀ ω) a R *
      (1 + ∑ i, ((P.cell j).bandShift m a p ω i)^2)
    (∀ z : P.Index → lp (fun _ : LineIndex dfix => ℝ) 2,
      (∀ j, ‖z j‖^2 ≤ 1) → (∀ j b, |z j b| ≤ 1/R) →
      (∀ j x l r, ⟪z j,streamLineCoeffs m₀ x l r⟫ = 0) →
      let Z := fun ω => (Fintype.card P.Index : ℝ)⁻¹ * ∑ j, (lineField dfix (z j) ω)^2 * A j ω
      MemLp Z k μ ∧ lpNorm Z k μ ≤ B) →
    let Y := fun ω => (Fintype.card P.Index : ℝ)⁻¹ *
      ∑ j, (P.cell j).projectionEnergy (hU j) hν m₀ m a p q ω
    MemLp Y k μ ∧ lpNorm Y k μ ≤ 4/ν * (Fintype.card (OrientedAxis dfix) : ℝ) *
      (18 * (Real.exp 3)^2 * B) := by
  intro μ hR₀ hL₀ m₀ m A hbound Y
  let c := fun j ω => Sum.elim p (fun i => q i - (P.cell j).bandShift m a p ω i)
  let u := fun j ω => (P.cell j).minimisingPotential (hU j) (fun _ _ => hν) (multiplierPlaquette m₀ ω)
    (datumEquiv 3 (Box.normalizationWeight a * c j ω))
  let y := fun j (x : ↥(P.cell j).vertices) ω =>
    (P.cell j).vertexWeight x.val / ((P.cell j).volume:ℝ) * (((u j ω : Site 3 → ℝ) x.val) / R)^2
  let f := fun (i : OrientedAxis dfix) j (x : ↥(P.cell j).vertices) => realPartLp
    (translateLpC x.val (multiplierField i (scaledBandDriftMultiplier (σ i) (hσ i) hR₀ hL₀)))
  let F := fun i j ω => ∑ x, (f i j x ω)^2 * y j x ω
  refine lpNorm_of_average_majorants hk hν
    (fun j => (P.cell j).projectionEnergy (hU j) hν m₀ m a p q)
    (fun _ _ => sq_nonneg _) (fun j => projectionEnergy_measurable _ (hU j) hν m₀ m a p q) F ?_ ?_
  · intro j
    filter_upwards [ae_band_stream_projection_le (P.cell j) (hU j) σ hσ hR₀ hL₀] with ω hω
    unfold Box.projectionEnergy
    dsimp only
    rw [Box.norm_sq_projectedResponse]
    refine (mul_le_mul_of_nonneg_left (hω (u j ω)) (inv_nonneg.mpr hν.le)).trans_eq ?_
    unfold F
    rw [Finset.sum_comm,← mul_assoc,mul_comm ν⁻¹,← div_eq_mul_inv]
    congr 1
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _
  · intro i
    let e : ℕ ≃ ℕ × ℕ × ℕ := nonempty_equiv_of_countable.some
    choose z w hz hz' hc hw hf using fun j =>
      exists_ae_scaled_band_profiles e (P.cell j) hR hRL (hsize j) σ hσ i
    refine exists_profile_square_majorant (V:=fun j : P.Index => ↥(P.cell j).vertices) (μ:=μ) hk hB e (fun j x ω => f i j x ω) y A ?_ ?_
      (fun j n ω => lineField dfix (z j n) ω) w hw hf ?_
    · exact fun j x _ => mul_nonneg (div_nonneg ((P.cell j).vertexWeight_pos _).le
        (by positivity)) (sq_nonneg _)
    · exact fun j ω => (P.cell j).shifted_potential_le (hU j) hν (multiplierPlaquette m₀ ω)
        a p q ((P.cell j).bandShift m a p ω) R hpq
    · exact fun n => hbound (fun j => z j n) (fun j => hz j n) (fun j => hz' j n) (fun j => hc j n)

private theorem average_potential_le {J : Type} [Fintype J]
    (E V : J → ℝ) {E₀ V₀ D : ℝ} (hD : 0 ≤ D) (hE₀ : 0 ≤ E₀) (hV₀ : 0 ≤ V₀)
    (hE : ∀ j, 0 ≤ E j ∧ E j ≤ E₀) (hV : ∀ j, V j ≤ V₀) :
    (Fintype.card J:ℝ)⁻¹ * ∑ j, E j * (D * (1 + D * V j)) ≤ E₀ * (D * (1 + D * V₀)) := by
  have h (j : J) : E j * (D * (1 + D * V j)) ≤ E₀ * (D * (1 + D * V₀)) := by
    refine le_trans (b:=E j * (D * (1 + D * V₀))) ?_ (mul_le_mul_of_nonneg_right (hE j).2 (by positivity))
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left (hV j) hD)) hD) (hE j).1
  refine (mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => h j) (by positivity :
    0 ≤ (Fintype.card J:ℝ)⁻¹)).trans ?_
  rw [Finset.sum_const,card_univ,nsmul_eq_mul,← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) inv_mul_le_one

/-- Projection estimate on rectangles, with explicit dependence on the
mean squared potential and the variance of the normalized shift. -/
theorem exists_cutoff_rectangle_projection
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
      (p q : Axis → ℝ) (hpq : ∑ i, (p i)^2 + ∑ i, (q i)^2 ≤ 1)
      (E V : ℝ) (hE₀ : 0 ≤ E) (hV₀ : 0 ≤ V),
      let μ := environmentLaw dfix
      let a := fun i : Axis => if i.val < dfix then S else ν
      let σ := lineStreamDiagonal dfix S ν
      let hσ := lineStreamDiagonal_pos (dfix:=dfix) (by linarith : 0 < S) (by linarith : 0 < ν)
      let m₀ := lineCutoffMultipliers σ hσ (inv_pos.mpr (by positivity : 0 < (R:ℝ)))
      let m := lineCutoffMultipliers σ hσ (inv_pos.mpr (lt_of_lt_of_le (by positivity : 0 < (R:ℝ)) hRL)) - m₀
      let hν₀ := (by linarith : 0 < ν)
      (∀ j, (∫ ω, (P.cell j).potentialMass (P.cell_volume_pos j) hν₀ (multiplierPlaquette m₀ ω) a R ∂μ) ≤ E) →
      (∀ j, (∫ ω, ∑ i, ((P.cell j).bandShift m a p ω i)^2 ∂μ) ≤ V) →
      let D := 4*(Real.exp 2)^2*k
      let Y := fun ω => (Fintype.card P.Index : ℝ)⁻¹ *
        ∑ j, (P.cell j).projectionEnergy (P.cell_volume_pos j) hν₀ m₀ m a p q ω
      MemLp Y k μ ∧ lpNorm Y k μ ≤ 4/ν * (Fintype.card (OrientedAxis dfix) : ℝ) *
        (18 * (Real.exp 3)^2 * (4/S^N₀ + E * (D * (1 + D * V)))) := by
  obtain ⟨S₀,hS₀,hw⟩ := exists_cutoff_rectangle_weighted_potential C₀ c₀ hC₀ hc₀ N₀ K₁ hK₁
  refine ⟨S₀,hS₀,?_⟩
  intro dfix hdim e U P M N R hR hsize hcorner h0 h1 h2 β hβ hrel S ν hν hS hlarge hβs hℓ
    hRange hRangeLower k hk hk' L hRL hlog p q hpq E V hE₀ hV₀ μ a σ hσ m₀ m hν₀ hE hV D Y
  have hR₁ : 1 ≤ (R:ℝ) := by exact_mod_cast (show 1 ≤ R by omega)
  have hp : ∑ i, (p i)^2 ≤ 1 :=
    le_trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)) hpq
  have hD : 0 ≤ D := by unfold D; positivity
  have hS₁ : 0 < S := hν₀.trans_le hS
  refine lpNorm_projectionEnergy_of_profiles P hR₁ hRL hν₀ P.cell_volume_pos
    (fun j i => by rw [hsize]) σ hσ a p q hpq (k:=(k:ℝ≥0∞))
    (by exact_mod_cast (show 1 ≤ k by omega)) (B:=4/S^N₀ + E * (D * (1 + D * V))) (by positivity) ?_
  intro z hz hz' hcancel
  have h := hw hdim e P M N R hR hsize hcorner h0 h1 h2 β hβ hrel S ν hν hS hlarge hβs hℓ
    hRange hRangeLower k hk hk' L hRL hlog p hp z hz hz' hcancel
  refine ⟨h.1,h.2.trans (add_le_add le_rfl ?_)⟩
  exact average_potential_le _ _ hD hE₀ hV₀ (fun j => ⟨integral_nonneg fun ω =>
    (P.cell j).potentialMass_nonneg _ _ _ _ _,hE j⟩) hV

end OrientedLines
