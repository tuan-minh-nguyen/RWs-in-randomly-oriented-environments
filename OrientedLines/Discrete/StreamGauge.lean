module

public import OrientedLines.Discrete.Symmetry

/-!
# Changing the stream operator by a gauge

The final assertion of Proposition 2.1 is that the block `σ_*⁻¹(U)` of the coarse-grained
matrix does not see a change of the stream operator by an antisymmetric `ℓ_U` with
`∇^*ℓ_U∇f = 0` in the interior for every vertex function `f`.

The reason is a change of variable. For the datum `(0,q)` the first field of an admissible
pair is the gradient of a zero-boundary potential, so the hypothesis says exactly that
`ℓ_U` carries it into `L²_{sol,0}(U)`. Shearing the flux by `ℓ_U F` is therefore a linear
automorphism of the admissible pairs, and it leaves `γ - κ_U F` — hence the energy —
unchanged. The two sets of admissible energies coincide, and so do their infima.

Antisymmetry of `ℓ_U` plays no part in this argument and is not assumed.

## Main results

* `OrientedLines.Discrete.Box.shear`: the automorphism of edge pairs that shifts the flux.
* `OrientedLines.Discrete.Box.coarseForm_eq_of_stream_diff_mem_solZero`: the energies of a pure flux
  datum agree.
* `OrientedLines.Discrete.Box.sinvForm_eq_of_stream_diff_mem_solZero`: hence the blocks `σ_*⁻¹(U)`
  agree.
-/

@[expose] public section

namespace OrientedLines.Discrete

namespace Box

variable {d : ℕ} (U : Box d)

/-- the automorphism of edge pairs that adds `L F` to the flux of the pair `(F, γ)`. -/
noncomputable def shear (L : (Site d → Fin d → ℝ) →ₗ[ℝ] (Site d → Fin d → ℝ)) :
    EdgePair d ≃ₗ[ℝ] EdgePair d where
  toFun z := (z.1, z.2 + L z.1)
  map_add' z z' := by
    refine Prod.ext rfl ?_
    show z.2 + z'.2 + L (z.1 + z'.1) = z.2 + L z.1 + (z'.2 + L z'.1)
    rw [map_add]
    abel
  map_smul' c z := by
    refine Prod.ext rfl ?_
    show c • z.2 + L (c • z.1) = c • (z.2 + L z.1)
    rw [map_smul]
    module
  invFun w := (w.1, w.2 - L w.1)
  left_inv z := by
    refine Prod.ext rfl ?_
    show z.2 + L z.1 - L z.1 = z.2
    abel
  right_inv w := by
    refine Prod.ext rfl ?_
    show w.2 - L w.1 + L w.1 = w.2
    abel

@[simp] theorem shear_apply (L : (Site d → Fin d → ℝ) →ₗ[ℝ] (Site d → Fin d → ℝ))
    (z : EdgePair d) : shear L z = (z.1, z.2 + L z.1) := rfl

/-- the difference of two stream operators, as a linear map on edge fields. -/
noncomputable def streamDiff (κ κ' : Site d → Fin d → Fin d → ℝ) :
    (Site d → Fin d → ℝ) →ₗ[ℝ] (Site d → Fin d → ℝ) := U.streamHom κ' - U.streamHom κ

theorem streamDiff_apply (κ κ' : Site d → Fin d → Fin d → ℝ) (F : Site d → Fin d → ℝ) :
    U.streamDiff κ κ' F = U.streamOp κ' F - U.streamOp κ F := rfl

/-- **the final assertion of Proposition 2.1 for the energies**: if the difference of two
stream operators carries `L²_{pot,0}(U)` into `L²_{sol,0}(U)`, the two give the same
minimal energy at a pure flux datum. -/
theorem coarseForm_eq_of_stream_diff_mem_solZero {σ : Site d → Fin d → ℝ}
    {κ κ' : Site d → Fin d → Fin d → ℝ}
    (hdiff : ∀ F ∈ U.potZero, U.streamDiff κ κ' F ∈ U.solZero) (q : Fin d → ℝ) :
    U.coarseForm σ κ 0 q = U.coarseForm σ κ' 0 q := by
  refine U.coarseForm_eq_of_equiv U (P := (0, q)) (P' := (0, q))
    (shear (U.streamDiff κ κ')) ?_ ?_
  · intro z
    have hc : (constField (0 : Fin d → ℝ) : Site d → Fin d → ℝ) = 0 := by
      funext x i
      simp [constField]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have hz1 : z.1 ∈ U.potZero := by rwa [hc, sub_zero] at h1
      have : (shear (U.streamDiff κ κ') z).2 - constField q
          = (z.2 - constField q) + U.streamDiff κ κ' z.1 := by
        show z.2 + U.streamDiff κ κ' z.1 - constField q = _
        abel
      rw [this]
      exact U.solZero.add_mem h2 (hdiff _ hz1)
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      have hz1 : z.1 ∈ U.potZero := by rwa [hc, sub_zero] at h1
      have : z.2 - constField q
          = ((shear (U.streamDiff κ κ') z).2 - constField q) - U.streamDiff κ κ' z.1 := by
        show _ = z.2 + U.streamDiff κ κ' z.1 - constField q - _
        abel
      rw [this]
      exact U.solZero.sub_mem h2 (hdiff _ hz1)
  · intro z
    rw [U.energy_eq, U.energy_eq]
    have hfst : (shear (U.streamDiff κ κ') z).1 = z.1 := rfl
    have hsnd : (shear (U.streamDiff κ κ') z).2 - U.streamOp κ' z.1
        = z.2 - U.streamOp κ z.1 := by
      show z.2 + U.streamDiff κ κ' z.1 - U.streamOp κ' z.1 = _
      rw [U.streamDiff_apply]
      abel
    rw [hfst, hsnd]

/-- **the final assertion of Proposition 2.1**: two stream operators whose difference
carries `L²_{pot,0}(U)` into `L²_{sol,0}(U)` give the same block `σ_*⁻¹(U)`. -/
theorem sinvForm_eq_of_stream_diff_mem_solZero (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    {κ κ' : Site d → Fin d → Fin d → ℝ}
    (hdiff : ∀ F ∈ U.potZero, U.streamDiff κ κ' F ∈ U.solZero) (q q' : Fin d → ℝ) :
    U.sinvForm hU hσ κ q q' = U.sinvForm hU hσ κ' q q' := by
  unfold sinvForm
  rw [U.coarseBil_polarization hU hσ κ (0, q) (0, q'),
    U.coarseBil_polarization hU hσ κ' (0, q) (0, q')]
  have h1 : ((0 : Fin d → ℝ), q) + ((0 : Fin d → ℝ), q') = ((0 : Fin d → ℝ), q + q') := by
    refine Prod.ext ?_ rfl
    simp
  rw [h1]
  rw [U.coarseForm_eq_of_stream_diff_mem_solZero hdiff (q + q'),
    U.coarseForm_eq_of_stream_diff_mem_solZero hdiff q,
    U.coarseForm_eq_of_stream_diff_mem_solZero hdiff q']

end Box

end OrientedLines.Discrete
