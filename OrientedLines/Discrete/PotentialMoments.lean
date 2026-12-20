module
public import OrientedLines.Discrete.Measurability
public import OrientedLines.Discrete.Corrector
public import OrientedLines.Discrete.InteriorRelaxedMinimiser
public import OrientedLines.Analysis.IntegralCauchySchwarz
import OrientedLines.Analysis.TraceDefect
/-!
# Moments of the minimizing potentials

The energy-defect comparison in Lemma 4.3 is integrated over the event
where the relaxed potentials are bounded, with the complementary event
controlled by Cauchy–Schwarz and the direct energy bound.
-/

@[expose] public section

open MeasureTheory
namespace OrientedLines.Discrete.Box
variable {d : ℕ} (U : Box d)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

theorem measurable_minimisingPotential_apply (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκ : ∀ x i j, Measurable fun ω => κ ω x i j)
    (P : Datum d) (x : Site d) :
    Measurable fun ω => (U.minimisingPotential hU hσ (κ ω) P : Site d → ℝ) x := by
  let g : U.variations →ₗ[ℝ] ℝ := (LinearMap.proj x).comp
    (U.zeroBoundary.subtype.comp (U.zeroBoundaryPotential.comp
      ((LinearMap.fst ℝ _ _).comp U.varIncl)))
  exact U.measurable_varMin_eval hU hσ hκ P g

theorem measurable_minimisingPotential_inner (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκ : ∀ x i j, Measurable fun ω => κ ω x i j)
    (P : Datum d) :
    Measurable fun ω => U.inner (U.minimisingPotential hU hσ (κ ω) P)
      (U.minimisingPotential hU hσ (κ ω) P) := by
  unfold inner
  exact (Finset.measurable_sum _ fun x _ =>
    (measurable_const.mul (U.measurable_minimisingPotential_apply hU hσ hκ P x)).mul
      (U.measurable_minimisingPotential_apply hU hσ hκ P x)).div_const _

/-- Expected energy-defect comparison, with explicit complementary-event remainder. -/
theorem integral_pair_potential_le (i : Fin d) (hsize : ∀ j, 0 < U.size j)
    (hU : 0 < U.volume) {ν : ℝ} (hν : 0 < ν)
    {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκ : ∀ x i j, Measurable fun ω => κ ω x i j)
    (p q : Fin d → ℝ) (bad : Set Ω) (hb : MeasurableSet bad)
    (B : ℝ)
    (hE : MemLp (fun ω => U.coarseForm (fun _ _ => ν) (κ ω) p 0
      + U.coarseForm (fun _ _ => ν) (κ ω) 0 q) 2 μ)
    (hgood : ∀ᵐ ω ∂μ, ω ∉ bad →
      ∃ zbar, U.IsInteriorRelaxed p zbar ∧
        (∀ z', U.IsInteriorRelaxed p z' →
          U.energy (fun _ _ => ν) (κ ω) zbar ≤ U.energy (fun _ _ => ν) (κ ω) z') ∧
        ∃ u ∈ U.zeroBoundary, ∃ ψ ∈ U.zeroBoundary,
          zbar.1 = constField p + grad u ∧ grad ψ = ν⁻¹ • U.residualHom (κ ω) zbar ∧
          ∀ x ∈ U.vertices, |u x| ≤ 2*B ∧ |ψ x| ≤ B) :
    let hσ : ∀ (x : Site d) (i : Fin d), 0 < (fun _ _ => ν) x i := fun _ _ => hν
    let E := fun ω => U.coarseForm (fun _ _ => ν) (κ ω) p 0 +
      U.coarseForm (fun _ _ => ν) (κ ω) 0 q
    let X := fun ω => U.inner (U.minimisingPotential hU hσ (κ ω) (p,0))
        (U.minimisingPotential hU hσ (κ ω) (p,0)) +
      U.inner (U.minimisingPotential hU hσ (κ ω) (0,q))
        (U.minimisingPotential hU hσ (κ ω) (0,q))
    let L := (U.size i : ℝ) * (U.size i + 1)
    Integrable X μ ∧ ν * (∫ ω, X ω ∂μ) ≤
      10*L*((∫ ω, E ω ∂μ) - 2*∑ j, p j*q j) + 10*ν*B^2 +
      L * (Real.sqrt (μ.real bad) * Real.sqrt (∫ ω, (E ω)^2 ∂μ)) := by
  dsimp only
  let σ : Site d → Fin d → ℝ := fun _ _ => ν
  let hσ : ∀ x j, 0 < σ x j := fun _ _ => hν
  let Z := fun ω => U.minimiser hU hσ (κ ω) (p,0)
  let W := fun ω => U.minimiser hU hσ (κ ω) (0,q)
  let uZ := fun ω => U.minimisingPotential hU hσ (κ ω) (p,0)
  let uW := fun ω => U.minimisingPotential hU hσ (κ ω) (0,q)
  let X := fun ω => U.inner (uZ ω) (uZ ω) + U.inner (uW ω) (uW ω)
  let E := fun ω => U.coarseForm σ (κ ω) p 0 + U.coarseForm σ (κ ω) 0 q
  let L := (U.size i : ℝ) * (U.size i + 1)
  let D := fun ω => E ω - 2*∑ j, p j*q j
  change Integrable X μ ∧ ν * (∫ ω, X ω ∂μ) ≤
    10*L*((∫ ω, E ω ∂μ) - 2*∑ j, p j*q j) + 10*ν*B^2 +
    L*(Real.sqrt (μ.real bad)*Real.sqrt (∫ ω, (E ω)^2 ∂μ))
  have hL : 0 ≤ L := by dsimp [L]; positivity
  have hX : ∀ ω, 0 ≤ X ω := fun ω => add_nonneg (U.inner_self_nonneg _) (U.inner_self_nonneg _)
  have hEn (ω : Ω) : E ω = U.energy σ (κ ω) (Z ω) + U.energy σ (κ ω) (W ω) := by
    exact congrArg₂ (·+·)
      (U.coarseForm_eq_of_isMin (fun x j => (hσ x j).le)
        (U.isAdmissible_minimiser hU hσ (κ ω) (p,0))
        (fun z' hz' => U.energy_minimiser_le hU hσ (κ ω) (p,0) hz'))
      (U.coarseForm_eq_of_isMin (fun x j => (hσ x j).le)
        (U.isAdmissible_minimiser hU hσ (κ ω) (0,q))
        (fun z' hz' => U.energy_minimiser_le hU hσ (κ ω) (0,q) hz'))
  have hZ (ω : Ω) : (Z ω).1 = constField p + grad (uZ ω : Site d → ℝ) :=
    U.minimiser_fst_eq_potential i hU hσ (κ ω) (p,0)
  have hzero : constField (0 : Fin d → ℝ) = 0 := by
    funext x j; rfl
  have hW (ω : Ω) : (W ω).1 = grad (uW ω : Site d → ℝ) := by
    simpa only [Prod.fst, hzero, zero_add] using
      U.minimiser_fst_eq_potential i hU hσ (κ ω) (0,q)
  have hd (ω : Ω) : 0 ≤ D ω := sub_nonneg.mpr
    (U.two_dot_le_coarseForm_add hU hsize hσ (κ ω) p q)
  have hrough (ω : Ω) : ν * X ω ≤ L * E ω := by
    have h1 := U.potential_energy_bound i hν (κ ω) (uZ ω).property (hZ ω)
    have h2 := U.potential_energy_bound i hν (κ ω) (uW ω).property
      (by rw [hW ω, hzero, zero_add] : (W ω).1 = constField 0 + grad (uW ω : Site d → ℝ))
    change ν * (U.inner (uZ ω) (uZ ω) + U.inner (uW ω) (uW ω)) ≤ L * E ω
    rw [hEn, mul_add, mul_add]
    exact add_le_add h1 h2
  have hXm : Measurable X := (U.measurable_minimisingPotential_inner hU hσ hκ (p,0)).add
    (U.measurable_minimisingPotential_inner hU hσ hκ (0,q))
  have hEi : Integrable E μ := hE.integrable (by norm_num)
  have hXi : Integrable X μ := by
    refine Integrable.mono' (hEi.const_mul (L/ν)) hXm.aestronglyMeasurable ?_
    filter_upwards [] with ω
    rw [Real.norm_eq_abs,abs_of_nonneg (hX ω)]
    change X ω ≤ (L/ν) * E ω
    calc
      X ω ≤ (L * E ω) / ν := (le_div_iff₀ hν).2 (by rw [mul_comm]; exact hrough ω)
      _ = _ := by ring
  refine ⟨hXi,?_⟩
  have hgood' : ∀ᵐ ω ∂μ, ν * X ω ≤ 10*L*D ω + 10*ν*B^2 + L*bad.indicator E ω := by
    filter_upwards [hgood] with ω hω
    by_cases hm : ω ∈ bad
    · rw [Set.indicator_of_mem hm]
      have hh : 0 ≤ 10*L*D ω := mul_nonneg (mul_nonneg (by norm_num) hL) (hd ω)
      have hh' : 0 ≤ 10*ν*B^2 := by positivity
      exact (hrough ω).trans (le_add_of_nonneg_left (add_nonneg hh hh'))
    · obtain ⟨zbar,hbar,hmin,u,hu,ψ,hψ,hz,hgrad,hB⟩ := hω hm
      have h := U.pair_potential_bound_of_relaxed i hsize hν (κ ω)
        (U.isAdmissible_minimiser hU hσ (κ ω) (p,0)) hbar hmin
        (U.isAdmissible_minimiser hU hσ (κ ω) (0,q))
        (uZ ω).property hu (uW ω).property hψ (hZ ω) hz (hW ω) hgrad hB
      rw [Set.indicator_of_notMem hm,mul_zero,add_zero]
      change ν * X ω ≤ 10*L*(U.energy σ (κ ω) (Z ω) + U.energy σ (κ ω) (W ω) - 2*∑ j,p j*q j) + 10*ν*B^2 at h
      rw [← hEn] at h
      exact h
  have hDi : Integrable D μ := hEi.sub (integrable_const _)
  have hbi : Integrable (bad.indicator E) μ := hEi.indicator hb
  have hI := integral_mono_ae (hXi.const_mul ν)
    (((hDi.const_mul (10*L)).add (integrable_const (10*ν*B^2))).add (hbi.const_mul L)) hgood'
  change (∫ ω, ν * X ω ∂μ) ≤
    ∫ ω, (10*L*D ω + 10*ν*B^2) + L*bad.indicator E ω ∂μ at hI
  have hA : Integrable (fun ω => 10*L*D ω) μ := hDi.const_mul (10*L)
  have hC : Integrable (fun _ : Ω => 10*ν*B^2) μ := integrable_const _
  have hAC : Integrable (fun ω => 10*L*D ω + 10*ν*B^2) μ := hA.add hC
  have hB' : Integrable (fun ω => L*bad.indicator E ω) μ := hbi.const_mul L
  rw [integral_const_mul,integral_add hAC hB', integral_add hA hC,
    integral_const_mul,integral_const_mul,integral_const,probReal_univ,one_smul] at hI
  have heD : (∫ ω, D ω ∂μ) = (∫ ω, E ω ∂μ) - 2*∑ j,p j*q j := by
    dsimp [D]; rw [integral_sub hEi (integrable_const _),integral_const,probReal_univ,one_smul]
  rw [heD] at hI
  let I : Ω → ℝ := bad.indicator (fun _ => 1)
  have hI2 : (fun ω => I ω ^ 2) = I := by
    funext ω; by_cases hm : ω ∈ bad <;> simp [I,hm]
  have hIE : (fun ω => I ω * E ω) = bad.indicator E := by
    funext ω; by_cases hm : ω ∈ bad <;> simp [I,hm]
  have hCS := OrientedLines.abs_integral_mul_le
    (f := I) (g := E) (by rw [hI2]; exact (integrable_const _).indicator hb)
    hE.integrable_sq (by rw [hIE]; exact hbi)
  rw [hI2,hIE,show (∫ ω, I ω ∂μ) = μ.real bad from integral_indicator_one hb] at hCS
  have hbnd := (le_abs_self _).trans hCS
  rw [integral_const_mul] at hI
  exact hI.trans (add_le_add_right (mul_le_mul_of_nonneg_left hbnd hL) _)

/-- The residual of the constrained minimizer is the gradient of its
mean-zero second potential, on every edge of the cell. -/
theorem exists_minimiser_secondPotential (hsize : ∀ j, 0 < U.size j) (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    (κ : Site d → Fin d → Fin d → ℝ) (P : Datum d) :
    ∃ ψ : Site d → ℝ,
      (∀ e ∈ U.edges, grad ψ e.1 e.2 = U.residual σ κ (U.minimiser hU hσ κ P) e.1 e.2) ∧
      U.inner ψ (fun _ => 1) = 0 :=
  U.exists_grad_eq_residual_mean_zero hsize (U.energyBil_minimiser hU hσ κ P)

/-- The gradient of the second minimizing potential is measurable in the
environment, at every edge. -/
theorem measurable_minimiser_residual_apply (hU : 0 < U.volume) {ν : ℝ}
    (hν : 0 < ν) {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκ : ∀ x i j, Measurable fun ω => κ ω x i j) (P : Datum d)
    (x : Site d) (j : Fin d) :
    Measurable fun ω => U.residual (fun _ _ => ν) (κ ω)
      (U.minimiser hU (fun _ _ => hν) (κ ω) P) x j := by
  let σ : Site d → Fin d → ℝ := fun _ _ => ν
  let hσ : ∀ x j, 0 < σ x j := fun _ _ => hν
  let Z := fun ω => U.minimiser hU hσ (κ ω) P
  let F := fun ω => (Z ω).1
  let G := fun ω => (Z ω).2
  let R := fun ω => U.residual σ (κ ω) (Z ω)
  have hF (x : Site d) (j : Fin d) : Measurable fun ω => F ω x j := by
    let g : EdgePair d →ₗ[ℝ] ℝ :=
      { toFun := fun z => z.1 x j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact U.measurable_minimiser_eval hU hσ hκ P g
  have hG (x : Site d) (j : Fin d) : Measurable fun ω => G ω x j := by
    let g : EdgePair d →ₗ[ℝ] ℝ :=
      { toFun := fun z => z.2 x j
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    exact U.measurable_minimiser_eval hU hσ hκ P g
  have hS (x : Site d) (j : Fin d) : Measurable fun ω => U.streamOp (κ ω) (F ω) x j := by
    unfold streamOp streamNum
    refine (Finset.measurable_sum _ fun p _ => ?_).div_const _
    have ha : Measurable fun ω => faceA (F ω) p.1 p.2.1 p.2.2 := by
      unfold faceA
      exact ((hF _ _).add (hF _ _)).div_const _
    have hb : Measurable fun ω => faceB (F ω) p.1 p.2.1 p.2.2 := by
      unfold faceB
      exact ((hF _ _).add (hF _ _)).div_const _
    refine (measurable_const.mul (hκ p.1 p.2.1 p.2.2)).mul ?_
    have m (e : Site d × Fin d) (f : Ω → ℝ) (hf : Measurable f) :
        Measurable fun ω => if (x,j) = e then f ω / 2 else 0 := by
      by_cases h : (x,j) = e
      · simpa only [if_pos h] using hf.div_const 2
      · simp only [if_neg h]; exact measurable_const
    exact (((m _ _ hb).add (m _ _ hb)).sub (m _ _ ha)).sub (m _ _ ha)
  have hR (x : Site d) (j : Fin d) : Measurable fun ω => R ω x j := by
    change Measurable fun ω => ν⁻¹ * (G ω x j - U.streamOp (κ ω) (F ω) x j)
    exact measurable_const.mul ((hG x j).sub (hS x j))
  exact hR x j

omit [IsProbabilityMeasure μ] in
/-- The second minimizing-potential estimate before normalization: the
expected squared gradient of the second potential is bounded by the
expected energy divided by the ellipticity parameter. -/
theorem integral_minimiser_residual_le (hU : 0 < U.volume) {ν : ℝ}
    (hν : 0 < ν) {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκ : ∀ x i j, Measurable fun ω => κ ω x i j) (P : Datum d)
    (hE : Integrable (fun ω => U.coarseForm (fun _ _ => ν) (κ ω) P.1 P.2) μ) :
    let hσ : ∀ (x : Site d) (j : Fin d), 0 < (fun _ _ => ν) x j := fun _ _ => hν
    let R := fun ω => U.residual (fun _ _ => ν) (κ ω) (U.minimiser hU hσ (κ ω) P)
    Integrable (fun ω => U.edgeInner (R ω) (R ω)) μ ∧
      ν * (∫ ω, U.edgeInner (R ω) (R ω) ∂μ) ≤
        ∫ ω, U.coarseForm (fun _ _ => ν) (κ ω) P.1 P.2 ∂μ := by
  dsimp only
  let σ : Site d → Fin d → ℝ := fun _ _ => ν
  let hσ : ∀ x j, 0 < σ x j := fun _ _ => hν
  let Z := fun ω => U.minimiser hU hσ (κ ω) P
  let F := fun ω => (Z ω).1
  let G := fun ω => (Z ω).2
  let R := fun ω => U.residual σ (κ ω) (Z ω)
  let E := fun ω => U.coarseForm σ (κ ω) P.1 P.2
  change Integrable (fun ω => U.edgeInner (R ω) (R ω)) μ ∧
    ν * (∫ ω, U.edgeInner (R ω) (R ω) ∂μ) ≤ ∫ ω, E ω ∂μ
  have hR (x : Site d) (j : Fin d) : Measurable fun ω => R ω x j :=
    U.measurable_minimiser_residual_apply hU hν hκ P x j
  have hbound (ω : Ω) : ν * U.edgeInner (R ω) (R ω) ≤ E ω := by
    have h := U.coarseForm_eq_of_isMin (fun x j => (hσ x j).le)
      (U.isAdmissible_minimiser hU hσ (κ ω) P)
      (fun z' hz' => U.energy_minimiser_le hU hσ (κ ω) P hz')
    change E ω = U.energy σ (κ ω) (Z ω) at h
    rw [h, U.energy_eq]
    dsimp [R,residual,σ]
    rw [mulHom_const, U.edgeInner_smul_left, U.edgeInner_smul_right,
      U.edgeInner_mulHom_const]
    have he : ν * (ν⁻¹ * (ν⁻¹ * U.edgeInner ((Z ω).2 - U.streamOp (κ ω) (Z ω).1)
        ((Z ω).2 - U.streamOp (κ ω) (Z ω).1))) =
      ν⁻¹ * U.edgeInner ((Z ω).2 - U.streamOp (κ ω) (Z ω).1)
        ((Z ω).2 - U.streamOp (κ ω) (Z ω).1) := by
      field_simp
    rw [he]
    exact le_add_of_nonneg_left (mul_nonneg hν.le (U.edgeInner_self_nonneg _))
  have hInt : Integrable (fun ω => U.edgeInner (R ω) (R ω)) μ := by
    refine Integrable.mono' (hE.const_mul ν⁻¹)
      (U.measurable_edgeInner hR hR).aestronglyMeasurable ?_
    filter_upwards [] with ω
    rw [Real.norm_eq_abs,abs_of_nonneg (U.edgeInner_self_nonneg _)]
    change U.edgeInner (R ω) (R ω) ≤ ν⁻¹ * E ω
    rw [← div_eq_inv_mul]
    exact (le_div_iff₀ hν).mpr (by rw [mul_comm]; exact hbound ω)
  refine ⟨hInt,?_⟩
  have h := integral_mono_ae (hInt.const_mul ν) hE (Filter.Eventually.of_forall hbound)
  rw [integral_const_mul] at h
  exact h

end OrientedLines.Discrete.Box

open MeasureTheory OrientedLines.Discrete Matrix
namespace OrientedLines.Discrete.Box
variable {d : ℕ} (U : Box d) {Ω : Type*} [MeasurableSpace Ω]
variable {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The sum of the paired normalized energy defects is the trace defect of
the normalized expected gradient block when the expected normalized flux
diagonal is one. The condition is the diagonal identity in Proposition 2.2. -/
theorem sum_normalized_pair_defect_eq_trace (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκm : ∀ x i j, Measurable fun ω => κ ω x i j)
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) 2 μ)
    (a : Fin d → ℝ)
    (hflux : ∀ i, (∫ ω, U.coarseForm σ (κ ω) 0 (Pi.single i (Real.sqrt (a i))) ∂μ) = 1) :
    let B : Matrix (Fin d) (Fin d) ℝ := Matrix.of fun i j =>
      U.meanCoarseBil μ hU hσ κ (Pi.single i 1,0) (Pi.single j 1,0)
    let D := Matrix.diagonal fun i => (Real.sqrt (a i))⁻¹
    (∑ i, ((∫ ω, U.coarseForm σ (κ ω) (Pi.single i (Real.sqrt (a i))⁻¹) 0 +
      U.coarseForm σ (κ ω) 0 (Pi.single i (Real.sqrt (a i))) ∂μ)-2)) =
      (D*B*D-1).trace := by
  dsimp only
  unfold Matrix.trace
  refine Finset.sum_congr rfl fun i _ => ?_
  have hp : (Pi.single i (Real.sqrt (a i))⁻¹, (0 : Fin d → ℝ)) =
      (Real.sqrt (a i))⁻¹ • ((Pi.single i 1,0) : Datum d) := by
    ext j <;> by_cases hj : j = i <;> simp [hj]
  have hE (p q : Fin d → ℝ) :
      U.meanCoarseBil μ hU hσ κ (p,q) (p,q) =
        ∫ ω, U.coarseForm σ (κ ω) p q ∂μ := by
    unfold meanCoarseBil
    congr 1
    funext ω
    exact (U.coarseForm_eq_coarseBil hU hσ (κ ω) (p,q)).symm
  have h1 := U.integrable_coarseForm (fun x i => (hσ x i).le) hκm hκ
  have hG : Integrable (fun ω => U.coarseForm σ (κ ω) (Pi.single i (Real.sqrt (a i))⁻¹) 0) μ := h1 (Pi.single i (Real.sqrt (a i))⁻¹,0)
  have hF : Integrable (fun ω => U.coarseForm σ (κ ω) 0 (Pi.single i (Real.sqrt (a i)))) μ := h1 (0,Pi.single i (Real.sqrt (a i)))
  rw [integral_add hG hF, hflux i, ← hE, hp,
    U.meanCoarseBil_smul_left μ hU hσ κ,
    U.meanCoarseBil_smul_right μ hU hσ κ]
  simp only [Matrix.diag_apply,Matrix.sub_apply,Matrix.mul_diagonal,Matrix.diagonal_mul,Matrix.of_apply,Matrix.one_apply_eq]
  ring

end OrientedLines.Discrete.Box

namespace OrientedLines.Discrete.Box
variable {d : ℕ} (U : Box d)

/-- Cauchy–Schwarz for the volume-normalized weighted vertex inner product. -/
theorem abs_inner_le_sqrt (u v : Site d → ℝ) :
    |U.inner u v| ≤ Real.sqrt (U.inner u u)*Real.sqrt (U.inner v v) := by
  let w := fun x : Site d => Real.sqrt (U.vertexWeight x/U.volume)
  have hform (u v : Site d → ℝ) : U.inner u v = ∑ x ∈ U.vertices,(w x*u x)*(w x*v x) := by
    unfold inner
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => ?_
    have h := Real.sq_sqrt (div_nonneg (U.vertexWeight_pos x).le (by positivity : 0 ≤ (U.volume:ℝ)))
    change (U.vertexWeight x*u x*v x)/U.volume = _
    calc
      _ = (w x)^2*u x*v x := by dsimp [w]; rw [h]; ring
      _ = _ := by ring
  have hc := Finset.sum_mul_sq_le_sq_mul_sq U.vertices (fun x => w x*u x) (fun x => w x*v x)
  simp only [pow_two] at hc
  rw [← hform u v,← hform u u,← hform v v] at hc
  have hh := Real.sqrt_le_sqrt hc
  rw [← pow_two,Real.sqrt_sq_eq_abs,Real.sqrt_mul (U.inner_self_nonneg u)] at hh
  exact hh

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- The volume-normalized product bound for any measurable pair of fields
and a deterministic spatial contraction, even for different vertex and edge spaces. -/
theorem abs_integral_inner_contraction_le {u v : Ω → Site d → ℝ}
    {r : Ω → Site d → Fin d → ℝ}
    (hu : ∀ x, Measurable fun ω => u ω x) (hv : ∀ x, Measurable fun ω => v ω x)
    (hI : Integrable (fun ω=>U.inner (u ω) (u ω)) μ)
    (hJ : Integrable (fun ω=>U.edgeInner (r ω) (r ω)) μ)
    (hB : ∀ ω, U.inner (v ω) (v ω) ≤ U.edgeInner (r ω) (r ω)) :
    Integrable (fun ω => U.inner (u ω) (v ω)) μ ∧
    |∫ ω,U.inner (u ω) (v ω) ∂μ| ≤
      Real.sqrt (∫ ω,U.inner (u ω) (u ω) ∂μ)*Real.sqrt (∫ ω,U.edgeInner (r ω) (r ω) ∂μ) := by
  apply OrientedLines.abs_integral_le_sqrt_mul_of_abs_le hI hJ
  · unfold inner
    exact (Finset.measurable_sum _ fun x _ => (measurable_const.mul (hu x)).mul (hv x)).div_const _
  · exact fun ω => U.inner_self_nonneg _
  · exact fun ω => U.edgeInner_self_nonneg _
  · intro ω
    exact (U.abs_inner_le_sqrt (u ω) (v ω)).trans
      (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hB ω)) (Real.sqrt_nonneg _))

end OrientedLines.Discrete.Box
