module

public import OrientedLines.Discrete.FreeDirection
public import OrientedLines.Model.DiscreteGradient
public import OrientedLines.Model.MultiplierField

/-!
# Stationary fields

The manuscript moves freely between two pictures of the same object: a function `g` of the
environment, on which Section 2.2 acts by the difference operators `∇_i = τ_{e_i} - I` and
`∇_i^* = τ_{-e_i} - I`, and the field `x ↦ g(τ_x ω)` on the lattice, on which Section 2.2
acts by the discrete calculus of a cell. This module records the dictionary between them.

It is the elementary half of the identification of the finite-cell plaquette field `κ_R`
with the Fourier multipliers `U_{i,j}` of §2.4: the two sides are built separately, the
model on `L²(ℙ)` and the cell on `Site d`, and what carries a statement across is that
`grad` of a stationary field is the stationary field of `gradient`.

## Main results

* `OrientedLines.stationaryField`: the field `x ↦ g(τ_x ω)` of a function of the environment.
* `OrientedLines.grad_stationaryField`: `∇` of a stationary field is the stationary field of
  the environment gradient.
* `OrientedLines.stationaryField_adjGradient`: the adjoint derivative is the backward
  difference of the stationary field.
* `OrientedLines.stationaryField_add_unit_of_gradient_eq_zero`: a function killed by `∇_i`
  has a stationary field constant along `i`, in both directions.
* `OrientedLines.edgeInner_grad_stationaryField_eq_zero`: hence a stream column whose entries
  are stationary fields of functions killed by the gradient in their own direction satisfies
  the hypothesis of the free-direction computation, `∇^*κ_R e_j = 0` in the interior.
* `OrientedLines.ae_edgeInner_grad_stationaryField_eq_zero`: the same from hypotheses that
  hold only almost everywhere, which is how the identities of §2.4 come, being identities in
  `L²(ℙ)`. The lattice is countable and `ℙ` is translation invariant, so the exceptional sets
  of all the sites together are still null.
* `OrientedLines.ae_edgeInner_grad_re_eq_zero`: the same taking the `L²` classes themselves,
  through a real pointwise representative.
* `OrientedLines.ae_coarseForm_pure_flux_eq_of_stationary`: the free-direction computation of
  Proposition 2.2 for a plaquette field built from functions of the environment.
-/

@[expose] public section

namespace OrientedLines

open Discrete MeasureTheory

variable {dfix : ℕ}

/-- **the stationary field of a function of the environment**: `x ↦ g(τ_x ω)`. -/
noncomputable def stationaryField (g : Environment dfix → ℝ) (ω : Environment dfix) :
    Site 3 → ℝ := fun x => g (translate x ω)

@[simp] theorem stationaryField_apply (g : Environment dfix → ℝ) (ω : Environment dfix)
    (x : Site 3) : stationaryField g ω x = g (translate x ω) := rfl

/-- **the lattice gradient of a stationary field is the stationary field of the environment
gradient**: the dictionary between the difference operators of §2.2 on `L²(ℙ)` and the
discrete calculus on a cell. -/
theorem grad_stationaryField (i : Axis) (g : Environment dfix → ℝ) (ω : Environment dfix)
    (x : Site 3) :
    grad (stationaryField g ω) x i = stationaryField (gradient i g) ω x := by
  show g (translate (x + unit i) ω) - g (translate x ω)
      = g (translate (unitVec i) (translate x ω)) - g (translate x ω)
  rw [translate_translate, add_comm (unitVec i) x]
  rfl

/-- **the adjoint derivative is the backward difference** of the stationary field. -/
theorem stationaryField_adjGradient (i : Axis) (g : Environment dfix → ℝ)
    (ω : Environment dfix) (x : Site 3) :
    stationaryField (adjGradient i g) ω x
      = stationaryField g ω (x - unit i) - stationaryField g ω x := by
  show g (translate (-unitVec i) (translate x ω)) - g (translate x ω)
      = g (translate (x - unit i) ω) - g (translate x ω)
  rw [translate_translate]
  congr 3
  show -unitVec i + x = x - unit i
  funext j
  simp [unit, unitVec, sub_eq_neg_add]

/-- a function killed by `∇_i` has a stationary field unchanged by a step along `i`. -/
theorem stationaryField_add_unit_of_gradient_eq_zero {i : Axis} {g : Environment dfix → ℝ}
    (hg : gradient i g = 0) (ω : Environment dfix) (x : Site 3) :
    stationaryField g ω (x + unit i) = stationaryField g ω x := by
  have h := grad_stationaryField i g ω x
  rw [hg] at h
  simp only [stationaryField_apply, Pi.zero_apply] at h
  have : grad (stationaryField g ω) x i = 0 := h
  rw [grad] at this
  show stationaryField g ω (x + unit i) = stationaryField g ω x
  linarith [this]

/-- the same backwards: a function killed by `∇_i` is killed by `∇_i^*`. -/
theorem stationaryField_sub_unit_of_gradient_eq_zero {i : Axis} {g : Environment dfix → ℝ}
    (hg : gradient i g = 0) (ω : Environment dfix) (x : Site 3) :
    stationaryField g ω (x - unit i) = stationaryField g ω x := by
  have h := stationaryField_add_unit_of_gradient_eq_zero hg ω (x - unit i)
  rw [sub_add_cancel] at h
  exact h.symm

/-- **the free-direction hypothesis for a stationary column**: if each entry of an edge field
is the stationary field of a function of the environment killed by `∇_i` in its own direction
`i`, then the field is orthogonal to the gradients of the zero-boundary potentials of every
cell. This is the form in which the free-direction computation of Proposition 2.2 needs
`∇^*κ_R e_j = 0`, and `sum_fieldGradStar_self_multiplierField` is what supplies the
hypothesis for the free columns of `(rep)`. -/
theorem edgeInner_grad_stationaryField_eq_zero (U : Box 3) {c : Axis → Environment dfix → ℝ}
    (hc : ∀ i, gradient i (c i) = 0) (ω : Environment dfix) {u : Site 3 → ℝ}
    (hu : u ∈ U.zeroBoundary) :
    U.edgeInner (fun x i => stationaryField (c i) ω x) (grad u) = 0 :=
  U.edgeInner_grad_eq_zero_of_const_along
    (fun x _ j => stationaryField_sub_unit_of_gradient_eq_zero (hc j) ω x) hu

/-! ### Almost everywhere -/

/-- the identities of §2.4 hold in `L²(ℙ)`, so they come as almost everywhere statements.
Since the lattice is countable and `ℙ` is translation invariant, a function killed by `∇_i`
almost everywhere still has, for almost every environment, a stationary field constant along
`i` at every site at once. -/
theorem ae_forall_stationaryField_sub_unit_of_gradient {i : Axis} {g : Environment dfix → ℝ}
    (hg : ∀ᵐ ω ∂(environmentLaw dfix), gradient i g ω = 0) :
    ∀ᵐ ω ∂(environmentLaw dfix), ∀ x : Site 3,
      stationaryField g ω (x - unit i) = stationaryField g ω x := by
  have hx : ∀ x : Site 3, ∀ᵐ ω ∂(environmentLaw dfix), gradient i g (translate x ω) = 0 :=
    fun x => (measurePreserving_translate (dfix := dfix) x).quasiMeasurePreserving.ae hg
  have := MeasureTheory.ae_all_iff.2 (fun x : Site 3 => hx (x - unit i))
  filter_upwards [this] with ω hω x
  have h := hω x
  show g (translate (x - unit i) ω) = g (translate x ω)
  rw [gradient] at h
  rw [translate_translate] at h
  have hxx : unitVec i + (x - unit i) = x := by
    funext j
    show unitVec i j + (x j - unit i j) = x j
    simp [unit, unitVec]
  rw [hxx] at h
  linarith

/-- the adjoint form, which is how §2.4 states its identities. -/
theorem ae_forall_stationaryField_sub_unit_of_adjGradient {i : Axis}
    {g : Environment dfix → ℝ}
    (hg : ∀ᵐ ω ∂(environmentLaw dfix), adjGradient i g ω = 0) :
    ∀ᵐ ω ∂(environmentLaw dfix), ∀ x : Site 3,
      stationaryField g ω (x - unit i) = stationaryField g ω x := by
  have hx : ∀ x : Site 3, ∀ᵐ ω ∂(environmentLaw dfix), adjGradient i g (translate x ω) = 0 :=
    fun x => (measurePreserving_translate (dfix := dfix) x).quasiMeasurePreserving.ae hg
  filter_upwards [MeasureTheory.ae_all_iff.2 hx] with ω hω x
  have h := hω x
  show g (translate (x - unit i) ω) = g (translate x ω)
  rw [adjGradient, translate_translate] at h
  have hxx : -unitVec i + x = x - unit i := by
    funext j
    show -unitVec i j + x j = x j - unit i j
    simp [unit, unitVec]
    ring
  rw [hxx] at h
  linarith

/-- the almost everywhere form of `edgeInner_grad_stationaryField_eq_zero`. -/
theorem ae_edgeInner_grad_stationaryField_eq_zero (U : Box 3)
    {c : Axis → Environment dfix → ℝ}
    (hc : ∀ i, ∀ᵐ ω ∂(environmentLaw dfix), gradient i (c i) ω = 0) :
    ∀ᵐ ω ∂(environmentLaw dfix), ∀ u ∈ U.zeroBoundary,
      U.edgeInner (fun x i => stationaryField (c i) ω x) (grad u) = 0 := by
  have hall : ∀ᵐ ω ∂(environmentLaw dfix), ∀ i : Axis, ∀ x : Site 3,
      stationaryField (c i) ω (x - unit i) = stationaryField (c i) ω x :=
    MeasureTheory.ae_all_iff.2 fun i => ae_forall_stationaryField_sub_unit_of_gradient (hc i)
  filter_upwards [hall] with ω hω u hu
  exact U.edgeInner_grad_eq_zero_of_const_along (fun x _ j => hω j x) hu

/-- **a null set stays null along every translation**: the lattice is countable and `ℙ` is
translation invariant, so a function vanishing almost everywhere vanishes at every site of
almost every environment. -/
theorem ae_forall_translate {g : Environment dfix → ℝ}
    (hg : ∀ᵐ ω ∂(environmentLaw dfix), g ω = 0) :
    ∀ᵐ ω ∂(environmentLaw dfix), ∀ y : Site 3, g (translate y ω) = 0 :=
  MeasureTheory.ae_all_iff.2 fun y =>
    (measurePreserving_translate (dfix := dfix) y).quasiMeasurePreserving.ae hg

/-- the backward translation of a site, written with the lattice unit vector. -/
theorem translate_neg_unitVec (i : Axis) (y : Site 3) (ω : Environment dfix) :
    translate (-unitVec i) (translate y ω) = translate (y - unit i) ω := by
  rw [translate_translate]
  congr 1
  funext j
  show -unitVec i j + y j = y j - unit i j
  simp [unit, unitVec]
  ring

/-! ### Stationary plaquette fields -/

/-- the plaquette field of a cell built from functions of the environment: the entry
`κ_{kl}` at the site `x` is `c_{kl}(τ_x ω)`. -/
noncomputable def stationaryPlaquette (c : Axis → Axis → Environment dfix → ℝ)
    (ω : Environment dfix) : Site 3 → Fin 3 → Fin 3 → ℝ :=
  fun x k l => c k l (translate x ω)

/-- **the free-direction computation for a stationary plaquette field**: if every entry the
pure flux datum reaches is the stationary field of a function of the environment killed by
`∇^*` in the direction it is paired with — which is what the free columns of `(rep)` supply —
then for almost every environment the coarse-grained form at that datum is `⟨q, σ^{-1}q⟩_U`.
This is the manuscript's `σ_{R,*}^{-1}(U) e_j = ν^{-1} e_j`, modulo exhibiting `κ_R` itself in
this form. -/
theorem ae_coarseForm_pure_flux_eq_of_stationary (U : Box 3) {σ : Site 3 → Fin 3 → ℝ}
    (hσpos : ∀ x i, 0 < σ x i) {s : Fin 3 → ℝ} (hσ : ∀ x i, σ x i = s i)
    {c : Axis → Axis → Environment dfix → ℝ} (q : Fin 3 → ℝ)
    (h1 : ∀ i l : Axis, ∀ᵐ ω ∂(environmentLaw dfix),
      q l * (s l)⁻¹ * adjGradient i (c i l) ω = 0)
    (h2 : ∀ i k : Axis, ∀ᵐ ω ∂(environmentLaw dfix),
      q k * (s k)⁻¹ * adjGradient i (c k i) ω = 0) :
    ∀ᵐ ω ∂(environmentLaw dfix),
      U.coarseForm σ (stationaryPlaquette c ω) 0 q
        = U.edgeInner (constField q) (Box.mulHom (fun x i => (σ x i)⁻¹) (constField q)) := by
  have g1 : ∀ᵐ ω ∂(environmentLaw dfix), ∀ i l : Axis, ∀ y : Site 3,
      q l * (s l)⁻¹ * adjGradient i (c i l) (translate y ω) = 0 :=
    MeasureTheory.ae_all_iff.2 fun i => MeasureTheory.ae_all_iff.2 fun l =>
      ae_forall_translate (h1 i l)
  have g2 : ∀ᵐ ω ∂(environmentLaw dfix), ∀ i k : Axis, ∀ y : Site 3,
      q k * (s k)⁻¹ * adjGradient i (c k i) (translate y ω) = 0 :=
    MeasureTheory.ae_all_iff.2 fun i => MeasureTheory.ae_all_iff.2 fun k =>
      ae_forall_translate (h2 i k)
  filter_upwards [g1, g2] with ω hω1 hω2
  refine U.coarseForm_pure_flux_eq_of_stream hσpos hσ _ q (fun y i l => ?_) (fun y i k => ?_)
  · have h := hω1 i l y
    rw [adjGradient, translate_neg_unitVec] at h
    show q l * (s l)⁻¹ * c i l (translate (y - unit i) ω)
      = q l * (s l)⁻¹ * c i l (translate y ω)
    linarith [h]
  · have h := hω2 i k y
    rw [adjGradient, translate_neg_unitVec] at h
    show q k * (s k)⁻¹ * c k i (translate (y - unit i) ω)
      = q k * (s k)⁻¹ * c k i (translate y ω)
    linarith [h]

/-! ### From the `L²` classes -/

/-- translating an `L²` class is composing a representative with the translation. -/
theorem coeFn_translateLpC (x : Lattice) (f : Lp ℂ 2 (environmentLaw dfix)) :
    ⇑(translateLpC x f) =ᵐ[environmentLaw dfix] (⇑f) ∘ (translate x) :=
  Lp.coeFn_compMeasurePreserving f (measurePreserving_translate x)

/-- **a real representative of a class killed by `∇_i^*`** is killed by it pointwise almost
everywhere. -/
theorem ae_adjGradient_re_eq_zero {i : Axis} {f : Lp ℂ 2 (environmentLaw dfix)}
    (hf : fieldGradStar i f = 0) :
    ∀ᵐ ω ∂(environmentLaw dfix), adjGradient i (fun ω => (f ω).re) ω = 0 := by
  have hfix : translateLpC (-unitVec i) f = f := by
    rwa [fieldGradStar, sub_eq_zero] at hf
  have h1 : ⇑(translateLpC (-unitVec i) f) =ᵐ[environmentLaw dfix] ⇑f := by rw [hfix]
  filter_upwards [h1, coeFn_translateLpC (-unitVec i) f] with ω hω hω'
  show (f (translate (-unitVec i) ω)).re - (f ω).re = 0
  rw [← Function.comp_apply (f := ⇑f) (g := translate (-unitVec i)), ← hω', hω]
  ring

/-- **the free-direction hypothesis from the `L²` identities**: if every entry of a column is
an `L²` class killed by `∇_i^*` in its own direction — which is what the free columns of
`(rep)` supply — then its real representative gives, for almost every environment, an edge
field orthogonal to the gradients of the zero-boundary potentials of a cell. -/
theorem ae_edgeInner_grad_re_eq_zero (U : Box 3)
    {f : Axis → Lp ℂ 2 (environmentLaw dfix)} (hf : ∀ i, fieldGradStar i (f i) = 0) :
    ∀ᵐ ω ∂(environmentLaw dfix), ∀ u ∈ U.zeroBoundary,
      U.edgeInner (fun x i => ((f i) (translate x ω)).re) (grad u) = 0 := by
  have hall : ∀ᵐ ω ∂(environmentLaw dfix), ∀ i : Axis, ∀ x : Site 3,
      stationaryField (fun ω => ((f i) ω).re) ω (x - unit i)
        = stationaryField (fun ω => ((f i) ω).re) ω x :=
    MeasureTheory.ae_all_iff.2 fun i =>
      ae_forall_stationaryField_sub_unit_of_adjGradient (ae_adjGradient_re_eq_zero (hf i))
  filter_upwards [hall] with ω hω u hu
  exact U.edgeInner_grad_eq_zero_of_const_along (fun x _ j => hω j x) hu

end OrientedLines
