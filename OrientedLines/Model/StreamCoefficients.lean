module

public import OrientedLines.Model.StationaryField

/-!
# The stream coefficients of §2.4

The display `(fourier)` builds the plaquette coefficients of a cell from the multiplier
fields of §2.4,

`κ_{R,kl} = 2 (U_{l,k} - U_{k,l})`,

where `U_{i,j}` is a field of the oriented axis `i` and the direction `j ≠ i`. A free axis
carries no lines, so it has no fields of its own: in a free column only the transposed entry
survives.

The fields are elements of `L²(ℙ)`, while a cell needs a plaquette field of real numbers at
each site, so the coefficients here are built from real pointwise representatives. The
multipliers themselves are left as data, subject only to the identity `∇_i^* U_{i,j} = 0`
that `fieldGradStar_self_multiplierField` proves for them; this keeps the construction free
of any particular choice of cutoff.

## Main results

* `OrientedLines.streamEntry'`: a real representative of `U_{a,b}`, and `0` when there is no
  such field.
* `OrientedLines.streamCoeff`: the coefficients `κ_{kl} = 2(U_{l,k} - U_{k,l})`.
* `OrientedLines.ae_coarseForm_pure_flux_eq_free`: **the free-direction identity of
  Proposition 2.2**, `σ_{R,*}^{-1}(U) e_j = ν^{-1} e_j`, for a pure flux datum supported in
  the free directions.
-/

@[expose] public section

namespace OrientedLines

open Discrete MeasureTheory

variable {dfix : ℕ}

/-- the adjoint derivative is linear in the function. -/
theorem adjGradient_const_mul (i : Axis) (c : ℝ) (f : Environment dfix → ℝ)
    (ω : Environment dfix) :
    adjGradient i (fun ω => c * f ω) ω = c * adjGradient i f ω := by
  show c * f (translate (-unitVec i) ω) - c * f ω
    = c * (f (translate (-unitVec i) ω) - f ω)
  ring

variable (U' : ∀ i : OrientedAxis dfix, {l : Axis // l ≠ i.1} → Lp ℂ 2 (environmentLaw dfix))

/-- **a real representative of the field `U_{a,b}`** of §2.4, and `0` when `a` is a free axis
or `b = a`, where there is no such field. -/
noncomputable def streamEntry' (a b : Axis) (ω : Environment dfix) : ℝ :=
  if h : (a : ℕ) < dfix then
    if hb : b ≠ a then ((U' ⟨a, h⟩ ⟨b, hb⟩ : Environment dfix → ℂ) ω).re else 0
  else 0

/-- **the stream coefficients** `κ_{kl} = 2(U_{l,k} - U_{k,l})` of `(fourier)`. -/
noncomputable def streamCoeff (k l : Axis) (ω : Environment dfix) : ℝ :=
  2 * (streamEntry' U' l k ω - streamEntry' U' k l ω)

/-- a free axis carries no lines, so it has no fields of its own. -/
theorem streamEntry'_of_free {a : Axis} (ha : ¬((a : ℕ) < dfix)) (b : Axis) :
    streamEntry' U' a b = fun _ => 0 := by
  funext ω
  rw [streamEntry', dif_neg ha]

/-- **an entry is killed by the adjoint derivative in its own axis**: the identity
`∇_i^* U_{i,j} = 0` of `(rep)`, transported to a pointwise representative. -/
theorem ae_adjGradient_streamEntry'
    (hU : ∀ (i : OrientedAxis dfix) (j : {l : Axis // l ≠ i.1}), fieldGradStar i.1 (U' i j) = 0)
    (a b : Axis) :
    ∀ᵐ ω ∂(environmentLaw dfix), adjGradient a (streamEntry' U' a b) ω = 0 := by
  by_cases h : (a : ℕ) < dfix
  · by_cases hb : b ≠ a
    · have hfun : streamEntry' U' a b
          = fun ω => ((U' ⟨a, h⟩ ⟨b, hb⟩ : Environment dfix → ℂ) ω).re := by
        funext ω
        rw [streamEntry', dif_pos h, dif_pos hb]
      rw [hfun]
      have := ae_adjGradient_re_eq_zero (i := a) (f := U' ⟨a, h⟩ ⟨b, hb⟩) (by
        have := hU ⟨a, h⟩ ⟨b, hb⟩
        simpa using this)
      exact this
    · have hfun : streamEntry' U' a b = fun _ => (0 : ℝ) := by
        funext ω
        rw [streamEntry', dif_pos h, dif_neg hb]
      rw [hfun]
      exact Filter.Eventually.of_forall fun ω => by simp [adjGradient]
  · rw [streamEntry'_of_free U' h b]
    exact Filter.Eventually.of_forall fun ω => by simp [adjGradient]

/-- **the free-direction identity of Proposition 2.2**: for a pure flux datum supported in
the free directions, the coarse-grained form of a cell whose plaquette field is built from the
stream coefficients of `(fourier)` is `⟨q, σ^{-1} q⟩_U`, for almost every environment. This is
`σ_{R,*}^{-1}(U) e_j = ν^{-1} e_j`. -/
theorem ae_coarseForm_pure_flux_eq_free (U : Box 3) {σ : Site 3 → Fin 3 → ℝ}
    (hσpos : ∀ x i, 0 < σ x i) {s : Fin 3 → ℝ} (hσ : ∀ x i, σ x i = s i)
    (hU : ∀ (i : OrientedAxis dfix) (j : {l : Axis // l ≠ i.1}), fieldGradStar i.1 (U' i j) = 0)
    {q : Fin 3 → ℝ} (hq : ∀ l : Axis, (l : ℕ) < dfix → q l = 0) :
    ∀ᵐ ω ∂(environmentLaw dfix),
      U.coarseForm σ (stationaryPlaquette (streamCoeff U') ω) 0 q
        = U.edgeInner (constField q) (Box.mulHom (fun x i => (σ x i)⁻¹) (constField q)) := by
  refine ae_coarseForm_pure_flux_eq_of_stationary U hσpos hσ q (fun i l => ?_) (fun i k => ?_)
  · by_cases hl : (l : ℕ) < dfix
    · exact Filter.Eventually.of_forall fun ω => by rw [hq l hl]; ring
    · filter_upwards [ae_adjGradient_streamEntry' U' hU i l] with ω hω
      have hfun : streamCoeff U' i l = fun ω => (-2) * streamEntry' U' i l ω := by
        funext ω
        rw [streamCoeff, streamEntry'_of_free U' hl i]
        ring
      rw [hfun, adjGradient_const_mul, hω]
      ring
  · by_cases hk : (k : ℕ) < dfix
    · exact Filter.Eventually.of_forall fun ω => by rw [hq k hk]; ring
    · filter_upwards [ae_adjGradient_streamEntry' U' hU i k] with ω hω
      have hfun : streamCoeff U' k i = fun ω => 2 * streamEntry' U' i k ω := by
        funext ω
        rw [streamCoeff, streamEntry'_of_free U' hk i]
        ring
      rw [hfun, adjGradient_const_mul, hω]
      ring

end OrientedLines
