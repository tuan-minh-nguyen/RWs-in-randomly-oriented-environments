module

public import OrientedLines.Model.AdjointGenerator

/-!
# The symmetric part of the generator, the display `(envgen)`

Section 2.4 records the generator of the environment process for the line environments and its
symmetric part,

`G_ν = -νH + ½∑_i φ_i(τ_{e_i} - τ_{-e_i})`,  `G_ν + G_ν* = -2νH`,

the second identity saying that the antisymmetric part cancels against its adjoint and leaves
twice the Laplacian. The first identity is `OrientedLines.envGenerator_eq`, at `ν = 1`; this
file proves the second, also at `ν = 1`.

The cancellation is pointwise and needs nothing about the law: a move and its reverse carry
rates `(1 ± φ_i)/2`, which sum to one, so the symmetrised generator weights every neighbour
equally and is exactly `-2H`.

## Main results

* `OrientedLines.jumpRate_add_flipChoice`: a move and its reverse have rates summing to one.
* `OrientedLines.jumpRate_eq_symm_add_antisymm`: the split `(linesv)` of the rates.
* `OrientedLines.envGenerator_add_adjEnvGenerator`: the identity `G + G* = -2H`.
-/

@[expose] public section

namespace OrientedLines

open Finset

variable {dfix : ℕ}

/-- **a move and its reverse have rates summing to one**: the drift enters with opposite
signs. -/
theorem jumpRate_add_flipChoice (ω : Environment dfix) (x : Lattice) (c : Choice) :
    jumpRate ω x c + jumpRate ω x (flipChoice c) = 1 := by
  unfold jumpRate flipChoice sgn
  cases c.2 <;> simp <;> ring

/-- the symmetric part of the rates of `(linesv)`: at `ν = 1` it is `1/2` on every move. -/
theorem jumpRate_symm_part (ω : Environment dfix) (x : Lattice) (c : Choice) :
    (jumpRate ω x c + jumpRate ω x (flipChoice c)) / 2 = 1 / 2 := by
  rw [jumpRate_add_flipChoice]

/-- the antisymmetric part of the rates of `(linesv)`: it changes sign with the move, which is
the manuscript's `v_{±e_i} = ±φ_i/2`. -/
theorem jumpRate_antisymm_part (ω : Environment dfix) (x : Lattice) (c : Choice) :
    (jumpRate ω x c - jumpRate ω x (flipChoice c)) / 2
      = -((jumpRate ω x (flipChoice c) - jumpRate ω x c) / 2) := by
  ring

/-- the rates split into those two parts, which is `(linesv)` at `ν = 1`. -/
theorem jumpRate_eq_symm_add_antisymm (ω : Environment dfix) (x : Lattice) (c : Choice) :
    jumpRate ω x c
      = (jumpRate ω x c + jumpRate ω x (flipChoice c)) / 2
        + (jumpRate ω x c - jumpRate ω x (flipChoice c)) / 2 := by
  ring

/-- **the symmetric part of the generator**, the second identity of `(envgen)` at `ν = 1`: the
antisymmetric part cancels against its adjoint, leaving twice the Laplacian. -/
theorem envGenerator_add_adjEnvGenerator (f : Environment dfix → ℝ) (ω : Environment dfix) :
    envGenerator f ω + adjEnvGenerator f ω = -2 * laplacian f ω := by
  rw [adjEnvGenerator_eq, envGenerator, ← Finset.sum_add_distrib]
  have hterm : ∀ c : Choice,
      jumpRate ω 0 c * (f (translate (spatialJump c) ω) - f ω)
        + jumpRate ω 0 (flipChoice c) * (f (translate (spatialJump c) ω) - f ω)
      = f (translate (spatialJump c) ω) - f ω := by
    intro c
    rw [← add_mul, jumpRate_add_flipChoice, one_mul]
  rw [Finset.sum_congr rfl fun c _ => hterm c]
  unfold laplacian
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, spatialJump, sgn]
  rw [Finset.sum_div, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  norm_num [one_zsmul]
  ring

end OrientedLines
