module

public import OrientedLines.Model.WalkMean

/-!
# The standing hypotheses of Section 2.1 for the line environments

Section 2.1 of the manuscript works with a doubly stochastic random environment: measurable
jump rates `p_k` on `(Ω, ℙ)` with an ergodic `ℤ^d`-action of measure-preserving translations,
satisfying the doubly stochastic condition `(ds)`, and whose symmetric and antisymmetric parts

`s_k = ½(p_k + p_{-k} ∘ τ_k)`,  `v_k = ½(p_k − p_{-k} ∘ τ_k)`  `(sv)`

satisfy the uniform ellipticity and centring `(ell)` and the flow relations `(flow)`.

This file verifies all of them for the line environments of Theorem 1.1, where
`p_{(i,±)} = (1 ± φ_i)/2`:

* `(ds)`: `OrientedLines.sum_jumpRate_flip_translate` (both sides are three,
  `OrientedLines.jumpRate_sum`);
* `(sv)`: `OrientedLines.symRate`, `OrientedLines.antiRate`, with
  `OrientedLines.jumpRate_eq_symRate_add_antiRate`, and the evaluations
  `s_k = 1/2` (`OrientedLines.symRate_eq`) and `v_{(i,±)} = ±φ_i/2`
  (`OrientedLines.antiRate_eq`);
* `(ell)`: `OrientedLines.symRate_pos` with `s_* = 1/2`, and
  `OrientedLines.integral_antiRate`;
* `(flow)`: `OrientedLines.symRate_flip_translate`,
  `OrientedLines.antiRate_flip_translate`, `OrientedLines.sum_antiRate`.

The two remaining standing hypotheses are proved elsewhere: the translations preserve `ℙ`
(`OrientedLines.measurePreserving_translate`) and act ergodically
(`OrientedLines.measure_eq_zero_or_one_of_translationInvariant`); the local drift is centred
(`OrientedLines.integral_drift`).

Everything here rests on one computation: translating along an oriented axis does not change
the orientation of the line it moves along, so `p_{-k} ∘ τ_k = (1 − φ_i)/2` when
`k = (i, +)` (`OrientedLines.jumpRate_flip_translate`).
-/

@[expose] public section

open Finset MeasureTheory
open scoped ENNReal NNReal

namespace OrientedLines

noncomputable section

variable {dfix : ℕ}

/-- the opposite move -/
def flipChoice (c : Choice) : Choice := (c.1, !c.2)

@[simp] theorem flipChoice_fst (c : Choice) : (flipChoice c).1 = c.1 := rfl

@[simp] theorem flipChoice_flipChoice (c : Choice) : flipChoice (flipChoice c) = c := by
  rcases c with ⟨i, b⟩; cases b <;> rfl

/-- the opposite move, as an involution of the moves -/
def flipEquiv : Choice ≃ Choice where
  toFun := flipChoice
  invFun := flipChoice
  left_inv := flipChoice_flipChoice
  right_inv := flipChoice_flipChoice

@[simp] theorem spatialJump_flipChoice (c : Choice) :
    spatialJump (flipChoice c) = -spatialJump c := by
  rcases c with ⟨i, b⟩
  cases b <;> simp [flipChoice, spatialJump, sgn]

/-- `p_{-k} ∘ τ_k` of the manuscript -/
theorem jumpRate_flip_translate (ω : Environment dfix) (c : Choice) :
    jumpRate (translate (spatialJump c) ω) 0 (flipChoice c)
      = (1 - (sgn c.2 : ℝ) * (drift ω 0 c.1 : ℝ)) / 2 := by
  rw [jumpRate_translate, add_zero]
  rcases c with ⟨i, b⟩
  have hd : drift ω (spatialJump (i, b)) i = drift ω 0 i := by
    simpa [spatialJump] using drift_add_zsmul_unitVec ω 0 i (sgn b)
  cases b <;> simp [jumpRate, flipChoice, sgn, hd]
  ring

/-- for the line environments the rate `p_{-k} ∘ τ_k` is the rate of the opposite move -/
theorem jumpRate_flip_translate_eq (ω : Environment dfix) (c : Choice) :
    jumpRate (translate (spatialJump c) ω) 0 (flipChoice c) = jumpRate ω 0 (flipChoice c) := by
  rw [jumpRate_flip_translate]
  rcases c with ⟨i, b⟩
  cases b <;> simp [jumpRate, flipChoice, sgn]
  ring

/-- the symmetric part `s_k` of the jump rates -/
noncomputable def symRate (ω : Environment dfix) (c : Choice) : ℝ :=
  (jumpRate ω 0 c + jumpRate (translate (spatialJump c) ω) 0 (flipChoice c)) / 2

/-- the antisymmetric part `v_k` of the jump rates -/
noncomputable def antiRate (ω : Environment dfix) (c : Choice) : ℝ :=
  (jumpRate ω 0 c - jumpRate (translate (spatialJump c) ω) 0 (flipChoice c)) / 2

theorem symRate_eq (ω : Environment dfix) (c : Choice) : symRate ω c = 1 / 2 := by
  unfold symRate
  rw [jumpRate_flip_translate]
  unfold jumpRate
  ring

theorem antiRate_eq (ω : Environment dfix) (c : Choice) :
    antiRate ω c = (sgn c.2 : ℝ) * (drift ω 0 c.1 : ℝ) / 2 := by
  unfold antiRate
  rw [jumpRate_flip_translate]
  unfold jumpRate
  ring

/-- the decomposition `p_k = s_k + v_k` -/
theorem jumpRate_eq_symRate_add_antiRate (ω : Environment dfix) (c : Choice) :
    jumpRate ω 0 c = symRate ω c + antiRate ω c := by
  unfold symRate antiRate
  ring

/-- **uniform ellipticity of the symmetric part** -/
theorem symRate_pos (ω : Environment dfix) (c : Choice) : (0 : ℝ) < symRate ω c := by
  rw [symRate_eq]; norm_num

/-- **the antisymmetric part is centred** -/
theorem integral_antiRate (c : Choice) :
    ∫ ω, antiRate ω c ∂(environmentLaw dfix) = 0 := by
  have h : ∀ ω : Environment dfix, antiRate ω c
      = (sgn c.2 : ℝ) / 2 * (drift ω 0 c.1 : ℝ) := by
    intro ω; rw [antiRate_eq]; ring
  rw [integral_congr_ae (Filter.Eventually.of_forall h), integral_const_mul, integral_drift]
  ring

/-- `s_{-k} ∘ τ_k = s_k` -/
theorem symRate_flip_translate (ω : Environment dfix) (c : Choice) :
    symRate (translate (spatialJump c) ω) (flipChoice c) = symRate ω c := by
  rw [symRate_eq, symRate_eq]

/-- `v_{-k} ∘ τ_k = -v_k` -/
theorem antiRate_flip_translate (ω : Environment dfix) (c : Choice) :
    antiRate (translate (spatialJump c) ω) (flipChoice c) = -antiRate ω c := by
  rw [antiRate_eq, antiRate_eq]
  rcases c with ⟨i, b⟩
  have hd : drift (translate (spatialJump (i, b)) ω) 0 i = drift ω 0 i :=
    drift_translate_spatialJump ω i b
  cases b <;> simp [flipChoice, sgn, hd] <;> ring

/-- `∑_k v_k = 0` -/
theorem sum_antiRate (ω : Environment dfix) : ∑ c : Choice, antiRate ω c = 0 := by
  rw [Fintype.sum_prod_type]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [Fintype.sum_bool, antiRate_eq, antiRate_eq]
  simp [sgn]
  ring

/-- **the doubly stochastic condition** `∑_k p_k = ∑_k p_{-k} ∘ τ_k` -/
theorem sum_jumpRate_flip_translate (ω : Environment dfix) :
    ∑ c : Choice, jumpRate (translate (spatialJump c) ω) 0 (flipChoice c)
      = ∑ c : Choice, jumpRate ω 0 c := by
  have h : ∀ c : Choice, jumpRate (translate (spatialJump c) ω) 0 (flipChoice c)
      = jumpRate ω 0 c - 2 * antiRate ω c := by
    intro c
    rw [antiRate_eq, jumpRate_flip_translate]
    unfold jumpRate
    ring
  rw [Finset.sum_congr rfl (fun c _ => h c), Finset.sum_sub_distrib, ← Finset.mul_sum,
    sum_antiRate]
  ring

end

end OrientedLines
