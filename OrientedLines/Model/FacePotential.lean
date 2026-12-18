module

public import OrientedLines.Model.DiscreteGradient

/-!
# The antisymmetric face potential

Section 4.1 begins with a divergence-free stationary edge field `V_ρ` and builds from it the
antisymmetric face potential

`B_{ij} = ∇_i (∇^*∇)^{-1} (V_ρ)_j - ∇_j (∇^*∇)^{-1} (V_ρ)_i`,

whose divergence recovers the field: `∑_j ∇_j^* B_{ji} = (V_ρ)_i`. The manuscript's proof is
`∇^* V_ρ = 0` together with the commutation of the difference operators, and that is what is
proved here.

The inverse Laplacian is not formed. What the construction uses of it is exactly two
identities — that `W_i := (∇^*∇)^{-1}(V_ρ)_i` solves the Poisson equation, and that
`∑_j ∇_j^* W_j` vanishes, which is where `∇^* V_ρ = 0` enters — so `W` is taken as data
subject to those.

## Main results

* `OrientedLines.gradient_adjGradient_comm`: the difference operators commute.
* `OrientedLines.facePotential`: the potential `B_{ij}`.
* `OrientedLines.sum_adjGradient_facePotential`: its divergence is the field.
-/

@[expose] public section

open Finset

namespace OrientedLines

variable {dfix : ℕ}

/-- **the difference operators commute**, both being translations of the environment. -/
theorem gradient_adjGradient_comm (i j : Axis) (f : Environment dfix → ℝ)
    (ω : Environment dfix) :
    gradient i (adjGradient j f) ω = adjGradient j (gradient i f) ω := by
  show f (translate (-unitVec j) (translate (unitVec i) ω)) - f (translate (unitVec i) ω)
      - (f (translate (-unitVec j) ω) - f ω)
    = f (translate (unitVec i) (translate (-unitVec j) ω)) - f (translate (-unitVec j) ω)
      - (f (translate (unitVec i) ω) - f ω)
  rw [translate_translate, translate_translate, add_comm (-unitVec j) (unitVec i)]
  ring

theorem gradient_sum {κ : Type*} (s : Finset κ) (i : Axis)
    (g : κ → Environment dfix → ℝ) (ω : Environment dfix) :
    gradient i (fun ω => ∑ k ∈ s, g k ω) ω = ∑ k ∈ s, gradient i (g k) ω := by
  show (∑ k ∈ s, g k (translate (unitVec i) ω)) - ∑ k ∈ s, g k ω
    = ∑ k ∈ s, (g k (translate (unitVec i) ω) - g k ω)
  rw [Finset.sum_sub_distrib]

theorem adjGradient_sub (j : Axis) (f g : Environment dfix → ℝ) (ω : Environment dfix) :
    adjGradient j (fun ω => f ω - g ω) ω = adjGradient j f ω - adjGradient j g ω := by
  show f (translate (-unitVec j) ω) - g (translate (-unitVec j) ω) - (f ω - g ω)
    = f (translate (-unitVec j) ω) - f ω - (g (translate (-unitVec j) ω) - g ω)
  ring

/-- **the antisymmetric face potential** `B_{ij} = ∇_i W_j - ∇_j W_i`. -/
def facePotential (W : Axis → Environment dfix → ℝ) (i j : Axis) :
    Environment dfix → ℝ := fun ω => gradient i (W j) ω - gradient j (W i) ω

theorem facePotential_antisymm (W : Axis → Environment dfix → ℝ) (i j : Axis)
    (ω : Environment dfix) : facePotential W j i ω = -facePotential W i j ω := by
  show gradient j (W i) ω - gradient i (W j) ω = -(gradient i (W j) ω - gradient j (W i) ω)
  ring

/-- **the divergence of the face potential is the field**: the identity
`∑_j ∇_j^* B_{ji} = (V_ρ)_i` of §4.1. The first hypothesis is that `W` solves the Poisson
equation, the second is `∇^* V_ρ = 0` carried through the inverse Laplacian. -/
theorem sum_adjGradient_facePotential (W V : Axis → Environment dfix → ℝ)
    (hW : ∀ i : Axis, ∀ ω, ∑ j : Axis, adjGradient j (gradient j (W i)) ω = V i ω)
    (hdiv : (fun ω => ∑ j : Axis, adjGradient j (W j) ω) = fun _ => 0)
    (i : Axis) (ω : Environment dfix) :
    ∑ j : Axis, adjGradient j (facePotential W j i) ω = V i ω := by
  have hterm : ∀ j : Axis, adjGradient j (facePotential W j i) ω
      = adjGradient j (gradient j (W i)) ω - gradient i (adjGradient j (W j)) ω := by
    intro j
    rw [show facePotential W j i = fun ω => gradient j (W i) ω - gradient i (W j) ω from rfl,
      adjGradient_sub, gradient_adjGradient_comm]
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_sub_distrib, hW i ω,
    ← gradient_sum Finset.univ i (fun j => adjGradient j (W j)) ω, hdiv]
  show V i ω - ((0 : ℝ) - 0) = V i ω
  ring

end OrientedLines
