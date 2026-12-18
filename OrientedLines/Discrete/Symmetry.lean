module

public import OrientedLines.Analysis.BlockSymmetry
public import OrientedLines.Discrete.Corrector
public import OrientedLines.Discrete.Measurability

/-!
# Symmetries of the variational problem

Proposition 2.2 of the manuscript computes the expected coarse-grained matrix of the line
environments by symmetry: a reflection in an axis, a permutation of two oriented directions
and a reversal of all line orientations each transform the cell, the coefficients and the
data in a way that preserves the energy and the admissible pairs. This module records the
mechanism those arguments share, once and for all: a linear bijection of edge pairs that
matches the admissible pairs of two problems and preserves their energies identifies their
coarse-grained forms.

## Main results

* `OrientedLines.Discrete.Box.energyValues_eq_of_equiv`: the two problems have the same
  energies.
* `OrientedLines.Discrete.Box.coarseForm_eq_of_equiv`: hence the same coarse-grained form.
* `OrientedLines.Discrete.Box.meanCoarseBil_mixed_eq_zero`: the expected mixed blocks of
  the manuscript vanish, for an environment whose law is preserved by a reversal of the
  stream.
* `OrientedLines.Discrete.Box.coarseForm_eq_of_euler`: a critical admissible pair is the
  minimiser, which is how the manuscript identifies the free directions.
* `OrientedLines.Discrete.Box.meanFluxForm_single_eq_zero` and
  `OrientedLines.Discrete.Box.meanFluxForm_single_eq`: the shape of the expected flux block
  under the reflection and permutation invariances of Proposition 2.2.
-/

@[expose] public section

namespace OrientedLines.Discrete

namespace Box

variable {d : ℕ} (U U' : Box d)

/-- **a symmetry of the variational problem identifies the attainable energies.** -/
theorem energyValues_eq_of_equiv {σ σ' : Site d → Fin d → ℝ}
    {κ κ' : Site d → Fin d → Fin d → ℝ} {P P' : Datum d} (e : EdgePair d ≃ₗ[ℝ] EdgePair d)
    (hadm : ∀ z : EdgePair d, U.IsAdmissible P.1 P.2 z ↔ U'.IsAdmissible P'.1 P'.2 (e z))
    (hen : ∀ z : EdgePair d, U.energy σ κ z = U'.energy σ' κ' (e z)) :
    U.energyValues σ κ P.1 P.2 = U'.energyValues σ' κ' P'.1 P'.2 := by
  ext r
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨e z, (hadm z).1 hz, (hen z).symm⟩
  · rintro ⟨w, hw, rfl⟩
    refine ⟨e.symm w, (hadm (e.symm w)).2 ?_, ?_⟩
    · rwa [e.apply_symm_apply]
    · rw [hen (e.symm w), e.apply_symm_apply]

/-- **a symmetry of the variational problem identifies the coarse-grained forms.** -/
theorem coarseForm_eq_of_equiv {σ σ' : Site d → Fin d → ℝ}
    {κ κ' : Site d → Fin d → Fin d → ℝ} {P P' : Datum d} (e : EdgePair d ≃ₗ[ℝ] EdgePair d)
    (hadm : ∀ z : EdgePair d, U.IsAdmissible P.1 P.2 z ↔ U'.IsAdmissible P'.1 P'.2 (e z))
    (hen : ∀ z : EdgePair d, U.energy σ κ z = U'.energy σ' κ' (e z)) :
    U.coarseForm σ κ P.1 P.2 = U'.coarseForm σ' κ' P'.1 P'.2 := by
  rw [coarseForm, coarseForm, minEnergy, minEnergy,
    U.energyValues_eq_of_equiv U' e hadm hen]

theorem streamOp_neg (κ : Site d → Fin d → Fin d → ℝ) (Q : Site d → Fin d → ℝ) :
    U.streamOp (fun x i j => -κ x i j) Q = -U.streamOp κ Q := by
  funext x i
  simp only [Pi.neg_apply, streamOp]
  rw [← neg_div]
  congr 1
  unfold streamNum
  have hneg : ∀ f : Site d × Fin d × Fin d → ℝ,
      ∑ p ∈ U.plaquettes, -f p = -∑ p ∈ U.plaquettes, f p := fun f => by simp
  rw [← hneg]
  exact Finset.sum_congr rfl fun p _ => by ring

theorem constField_neg (p : Fin d → ℝ) :
    constField (-p) = -constField (d := d) p := by
  funext x i
  simp [constField]

/-- **the symmetry of the problem under a sign change of the flux data**, when the stream is
reversed along with it: the manuscript's reversal of all line orientations. -/
theorem coarseForm_neg_snd_of_neg_stream {σ : Site d → Fin d → ℝ}
    {κ : Site d → Fin d → Fin d → ℝ} (P : Datum d) :
    U.coarseForm σ (fun x i j => -κ x i j) P.1 (-P.2)
      = U.coarseForm σ κ P.1 P.2 := by
  classical
  refine U.coarseForm_eq_of_equiv U (σ := σ) (σ' := σ)
    (κ := fun x i j => -κ x i j) (κ' := κ) (P := (P.1, -P.2)) (P' := P)
    (LinearEquiv.prodCongr (LinearEquiv.refl ℝ (Site d → Fin d → ℝ))
      (LinearEquiv.neg ℝ)) (fun z => ?_) (fun z => ?_)
  · have hsnd : -z.2 - constField P.2 = -(z.2 - constField (-P.2)) := by
      rw [constField_neg]
      funext x i
      simp
      ring
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [LinearEquiv.prodCongr_apply]
      simp only [LinearEquiv.neg_apply]
      rw [hsnd]
      exact U.solZero.neg_mem h2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [LinearEquiv.prodCongr_apply] at h2
      simp only [LinearEquiv.neg_apply] at h2
      rw [hsnd] at h2
      exact (Submodule.neg_mem_iff U.solZero).1 h2
  · rw [energy_eq, energy_eq, LinearEquiv.prodCongr_apply]
    simp only [LinearEquiv.refl_apply, LinearEquiv.neg_apply, U.streamOp_neg κ z.1]
    congr 1
    have hneg : z.2 - -U.streamOp κ z.1 = -(-z.2 - U.streamOp κ z.1) := by
      funext x i
      simp
      ring
    rw [hneg, map_neg]
    unfold edgeInner
    simp only [Pi.neg_apply]
    congr 1
    exact Finset.sum_congr rfl fun e _ => by ring

/-! ### Critical pairs -/

/-- **a critical admissible pair is the minimiser**: if an admissible pair is orthogonal to
every variation for the energy form, the coarse-grained form is its energy. This is how the
manuscript identifies the minimiser in a free direction. -/
theorem coarseForm_eq_of_euler {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) {κ : Site d → Fin d → Fin d → ℝ} {P : Datum d} {z : EdgePair d}
    (hadm : U.IsAdmissible P.1 P.2 z)
    (heuler : ∀ v : U.variations, U.energyBil σ κ z (U.varIncl v) = 0) :
    U.coarseForm σ κ P.1 P.2 = U.energy σ κ z := by
  refine U.coarseForm_eq_of_isMin (fun x i => (hσ x i).le) hadm fun z' hz' => ?_
  rw [U.energy_eq_add_of_euler hadm heuler hz']
  have hnn : 0 ≤ U.energyBil σ κ (z' - z) (z' - z) := by
    rw [← energy]
    exact U.energy_nonneg (fun x i => (hσ x i).le) κ _
  linarith

/-- **the minimiser in a free direction**: if the constant flux `q` is orthogonal to the
solenoidal fields and its stream has no potential component, the coarse-grained form at the
pure flux datum is `⟨q, σ⁻¹ q⟩_U`, the manuscript's `σ_*⁻¹(U) e_j = ν⁻¹ e_j`. -/
theorem coarseForm_pure_flux_eq {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    (κ : Site d → Fin d → Fin d → ℝ) (q : Fin d → ℝ)
    (hsol : ∀ G ∈ U.solZero,
      U.edgeInner (constField q) (mulHom (fun x i => (σ x i)⁻¹) G) = 0)
    (hpot : ∀ F ∈ U.potZero,
      U.edgeInner (constField q) (mulHom (fun x i => (σ x i)⁻¹) (U.streamOp κ F)) = 0) :
    U.coarseForm σ κ 0 q
      = U.edgeInner (constField q) (mulHom (fun x i => (σ x i)⁻¹) (constField q)) := by
  classical
  set z : EdgePair d := ((0 : Site d → Fin d → ℝ), constField q) with hz
  have hzero : U.streamOp κ (0 : Site d → Fin d → ℝ) = 0 := map_zero (U.streamHom κ)
  have hadm : U.IsAdmissible (0 : Fin d → ℝ) q z := by
    constructor
    · have : z.1 - constField (0 : Fin d → ℝ) = 0 := by
        funext x i
        simp [hz, constField]
      rw [this]
      exact U.potZero.zero_mem
    · have : z.2 - constField q = 0 := by
        funext x i
        simp [hz]
      rw [this]
      exact U.solZero.zero_mem
  have heuler : ∀ v : U.variations, U.energyBil σ κ z (U.varIncl v) = 0 := by
    intro v
    rw [energyBil_apply]
    have h1 : U.edgeInner z.1 (mulHom σ (U.varIncl v).1) = 0 := by
      have : z.1 = (0 : Site d → Fin d → ℝ) := rfl
      rw [this]
      unfold edgeInner
      simp
    have h2 : z.2 - U.streamOp κ z.1 = constField q := by
      have : z.1 = (0 : Site d → Fin d → ℝ) := rfl
      rw [this, hzero]
      funext x i
      simp [hz]
    rw [h1, h2, zero_add, map_sub, U.edgeInner_sub_right]
    simp only [varIncl_apply]
    rw [hsol _ v.2.2, hpot _ v.1.2, sub_zero]
  rw [U.coarseForm_eq_of_euler (P := ((0 : Fin d → ℝ), q)) hσ hadm heuler, energy_eq]
  have h1 : U.edgeInner z.1 (mulHom σ z.1) = 0 := by
    have : z.1 = (0 : Site d → Fin d → ℝ) := rfl
    rw [this]
    unfold edgeInner
    simp
  have h2 : z.2 - U.streamOp κ z.1 = constField q := by
    have : z.1 = (0 : Site d → Fin d → ℝ) := rfl
    rw [this, hzero]
    funext x i
    simp [hz]
  rw [h1, h2, zero_add]

/-! ### The expected mixed block -/

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]

/-- **the expected mixed blocks vanish**: if the law of the environment is preserved by a map
that reverses the stream, then the mixed block of the expected coarse-grained matrix is zero.
This is the last step of Proposition 2.2, where the map is the simultaneous reversal of all
line orientations. -/
theorem meanCoarseBil_mixed_eq_zero (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκm : ∀ x i j, Measurable fun ω => κ ω x i j)
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) 2 μ)
    {r : Ω ≃ᵐ Ω} (hr : MeasurePreserving r μ μ)
    (hκrev : ∀ ω, κ (r ω) = fun x i j => -κ ω x i j) (p q : Fin d → ℝ) :
    U.meanCoarseBil μ hU hσ κ (p, 0) (0, q) = 0 := by
  have hpol : ∀ ω, 4 * U.coarseBil hU hσ (κ ω) (p, 0) (0, q)
      = U.coarseForm σ (κ ω) p q - U.coarseForm σ (κ ω) p (-q) := by
    intro ω
    have e1 : ((p, q) : Datum d) = (p, 0) + (0, q) := by
      refine Prod.ext ?_ ?_ <;> simp
    have e2 : ((p, -q) : Datum d) = (p, 0) - (0, q) := by
      refine Prod.ext ?_ ?_ <;> simp
    rw [U.coarseForm_eq_coarseBil hU hσ (κ ω) (p, q),
      U.coarseForm_eq_coarseBil hU hσ (κ ω) (p, -q), e1, e2]
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
    rw [U.coarseBil_comm hU hσ (κ ω) (0, q) (p, 0)]
    ring
  have hsym : ∀ ω, U.coarseForm σ (κ ω) p (-q)
      = U.coarseForm σ (fun x i j => -κ ω x i j) p q := by
    intro ω
    have h := U.coarseForm_neg_snd_of_neg_stream
      (σ := σ) (κ := fun x i j => -κ ω x i j) (p, q)
    simpa using h
  have hinv : ∫ ω, U.coarseForm σ (fun x i j => -κ ω x i j) p q ∂μ
      = ∫ ω, U.coarseForm σ (κ ω) p q ∂μ := by
    have hstep : ∫ ω, U.coarseForm σ (fun x i j => -κ ω x i j) p q ∂μ
        = ∫ ω, U.coarseForm σ (κ (r ω)) p q ∂μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun ω => by
        show U.coarseForm σ (fun x i j => -κ ω x i j) p q
          = U.coarseForm σ (κ (r ω)) p q
        rw [hκrev ω])
    rw [hstep]
    exact hr.integral_comp' (fun ω => U.coarseForm σ (κ ω) p q)
  have hint1 := U.integrable_coarseForm (fun x i => (hσ x i).le) hκm hκ ((p, q) : Datum d)
  have hint2 := U.integrable_coarseForm (fun x i => (hσ x i).le) hκm hκ ((p, -q) : Datum d)
  have hmix : 4 * U.meanCoarseBil μ hU hσ κ (p, 0) (0, q)
      = ∫ ω, U.coarseForm σ (κ ω) p q ∂μ - ∫ ω, U.coarseForm σ (κ ω) p (-q) ∂μ := by
    unfold meanCoarseBil
    rw [← integral_const_mul, ← integral_sub hint1 hint2]
    exact integral_congr_ae (Filter.Eventually.of_forall hpol)
  have hsame : ∫ ω, U.coarseForm σ (κ ω) p (-q) ∂μ
      = ∫ ω, U.coarseForm σ (κ ω) p q ∂μ := by
    rw [integral_congr_ae (Filter.Eventually.of_forall hsym), hinv]
  rw [hsame] at hmix
  linarith [hmix]

/-! ### The shape of the expected flux block -/

/-- **the expected flux block has no entries off the diagonal** when it is invariant under
the reflection of one coordinate: the manuscript's argument with the reflection matrices
`O e_i = -e_i`, `O e_j = e_j`. -/
theorem meanFluxForm_single_eq_zero (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκm : ∀ x i j, Measurable fun ω => κ ω x i j)
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) 2 μ) {i j : Fin d}
    (hinv : ∀ q : Fin d → ℝ,
      U.meanFluxForm μ hU hσ hκm hκ (Analysis.signFlip i q) (Analysis.signFlip i q)
        = U.meanFluxForm μ hU hσ hκm hκ q q)
    (hij : j ≠ i) :
    U.meanFluxForm μ hU hσ hκm hκ (Pi.single i 1) (Pi.single j 1) = 0 :=
  Analysis.apply_single_eq_zero_of_signFlip (U.meanFluxForm_comm μ hU hσ hκm hκ) hinv hij

/-- **the diagonal entries of the expected flux block agree** when it is invariant under a
permutation exchanging the two coordinates. -/
theorem meanFluxForm_single_eq (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκm : ∀ x i j, Measurable fun ω => κ ω x i j)
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) 2 μ) {τ : Equiv.Perm (Fin d)} {i j : Fin d}
    (hinv : ∀ q : Fin d → ℝ,
      U.meanFluxForm μ hU hσ hκm hκ (Analysis.permAct τ q) (Analysis.permAct τ q)
        = U.meanFluxForm μ hU hσ hκm hκ q q)
    (hτ : τ j = i) :
    U.meanFluxForm μ hU hσ hκm hκ (Pi.single i 1) (Pi.single i 1)
      = U.meanFluxForm μ hU hσ hκm hκ (Pi.single j 1) (Pi.single j 1) :=
  Analysis.apply_single_eq_of_permAct hinv hτ

end Box

end OrientedLines.Discrete
