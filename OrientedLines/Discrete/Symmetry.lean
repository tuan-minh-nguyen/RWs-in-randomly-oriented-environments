module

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

end Box

end OrientedLines.Discrete
