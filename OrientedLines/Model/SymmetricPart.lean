module

public import OrientedLines.Model.AdjointGenerator

/-!
# The symmetric part of the generator, the display `(envgen)`

Section 2.4 records the generator of the environment process for the line environments and its
symmetric part,

`G_ν = -νH + ½∑_i φ_i(τ_{e_i} - τ_{-e_i})`,  `G_ν + G_ν* = -2νH`,

the second identity saying that the antisymmetric part cancels against its adjoint and leaves
twice the Laplacian. The first identity at `ν = 1` is `OrientedLines.envGenerator_eq`; both
identities at arbitrary `ν` are proved for the auxiliary rates.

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

namespace OrientedLines
open Finset
variable {dfix : ℕ}

/-- Auxiliary rates in (auxrates), obtained by changing the symmetric rate. -/
noncomputable def auxJumpRate (ν : ℝ) (ω : Environment dfix) (x : Lattice) (c : Choice) : ℝ :=
  jumpRate ω x c + (ν-1)/2

theorem auxJumpRate_add_flipChoice (ν : ℝ) (ω : Environment dfix) (x : Lattice) (c : Choice) :
    auxJumpRate ν ω x c + auxJumpRate ν ω x (flipChoice c) = ν := by
  unfold auxJumpRate
  linarith [jumpRate_add_flipChoice ω x c]

theorem auxJumpRate_nonneg {ν : ℝ} (hν : 1 ≤ ν) (ω : Environment dfix)
    (x : Lattice) (c : Choice) : 0 ≤ auxJumpRate ν ω x c := by
  unfold auxJumpRate
  linarith [jumpRate_nonneg ω x c]

/-- The spatial generator of the auxiliary walk. -/
noncomputable def auxLatticeGenerator (ν : ℝ) (ω : Environment dfix)
    (f : Lattice → ℝ) (x : Lattice) : ℝ :=
  ∑ c : Choice, auxJumpRate ν ω x c * (f (x + spatialJump c) - f x)

theorem auxLatticeGenerator_eq (ν : ℝ) (ω : Environment dfix) (f : Lattice → ℝ) (x : Lattice) :
    auxLatticeGenerator ν ω f x =
      ν/2*(∑ i : Axis, (f (x + unitVec i)+f (x-unitVec i)-2*f x)) +
        ∑ i : Axis, (drift ω x i : ℝ)/2*(f (x+unitVec i)-f (x-unitVec i)) := by
  unfold auxLatticeGenerator auxJumpRate
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,jumpRate,spatialJump,sgn,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  norm_num [one_zsmul,sub_eq_add_neg]
  ring

noncomputable def auxEnvGenerator (ν : ℝ) (f : Environment dfix → ℝ) (ω : Environment dfix) : ℝ :=
  ∑ c : Choice, auxJumpRate ν ω 0 c * (f (translate (spatialJump c) ω) - f ω)

noncomputable def adjAuxEnvGenerator (ν : ℝ) (f : Environment dfix → ℝ) (ω : Environment dfix) : ℝ :=
  ∑ c : Choice, auxJumpRate ν (translate (spatialJump c) ω) 0 (flipChoice c) *
    (f (translate (spatialJump c) ω) - f ω)

theorem adjAuxEnvGenerator_eq (ν : ℝ) (f : Environment dfix → ℝ) (ω : Environment dfix) :
    adjAuxEnvGenerator ν f ω =
      ∑ c : Choice, auxJumpRate ν ω 0 (flipChoice c) * (f (translate (spatialJump c) ω) - f ω) := by
  unfold adjAuxEnvGenerator auxJumpRate
  exact Finset.sum_congr rfl fun c _ => by rw [jumpRate_flip_translate_eq]

/-- The first generator identity in (envgen), for the auxiliary rates. -/
theorem auxEnvGenerator_eq (ν : ℝ) (f : Environment dfix → ℝ) (ω : Environment dfix) :
    auxEnvGenerator ν f ω =
      -ν*laplacian f ω +
        (∑ i : Axis, ((drift ω 0 i : ℝ) * f (translate (unitVec i) ω)
          - (drift ω 0 i : ℝ) * f (translate (-unitVec i) ω))) / 2 := by
  unfold auxEnvGenerator auxJumpRate laplacian
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool, jumpRate, spatialJump, sgn, Finset.sum_div,
    ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  norm_num [one_zsmul]
  ring

/-- The second generator identity in (envgen) at arbitrary ν. -/
theorem auxEnvGenerator_add_adjAuxEnvGenerator (ν : ℝ) (f : Environment dfix → ℝ) (ω : Environment dfix) :
    auxEnvGenerator ν f ω + adjAuxEnvGenerator ν f ω = -2*ν*laplacian f ω := by
  rw [adjAuxEnvGenerator_eq,auxEnvGenerator,← Finset.sum_add_distrib]
  have hh (c : Choice) :
      auxJumpRate ν ω 0 c * (f (translate (spatialJump c) ω) - f ω) +
      auxJumpRate ν ω 0 (flipChoice c) * (f (translate (spatialJump c) ω) - f ω) =
      ν*(f (translate (spatialJump c) ω) - f ω) := by
    rw [← add_mul,auxJumpRate_add_flipChoice]
  rw [Finset.sum_congr rfl fun c _ => hh c]
  unfold laplacian
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,spatialJump,sgn,Finset.sum_div,Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  norm_num [one_zsmul]
  ring

end OrientedLines
