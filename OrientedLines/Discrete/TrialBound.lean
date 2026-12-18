module

public import OrientedLines.Discrete.Coarse
public import OrientedLines.Discrete.Corrector

/-!
# The constant trial bound for the coarse-grained form

Proposition `line` begins by verifying that the expectations are finite:

> Taking `F = p` and `γ = q` in `(energy)`, we obtain
> `P · A_R(U) P ≤ ν|p|² + 2ν^{-1}|q|² + 2ν^{-1}‖κ_R p‖_U²`.

The constant pair is admissible for its own datum, so the minimum is at most its energy, and
that energy splits into the two terms of `(energy)`: the first is `ν|p|²` because the mean of a
constant field is the constant, and the second is `ν^{-1}` times the squared norm of
`q - κ_R p`, which the parallelogram bound replaces by twice each of its parts. Only this
inequality is needed; nothing here is random.

Specialised to `q = 0` it also gives the bound `q · σ^{-1}(U) q ≤ ν^{-1}|q|²` that the same
proof records for the pure-flux block, since the datum `(0, q)` has `κ_R·0 = 0`.

## Main results

* `OrientedLines.Discrete.Box.coarseForm_const_le`: the bound itself.
* `OrientedLines.Discrete.Box.coarseForm_zero_fst_le`: its specialisation to `p = 0`.
-/

@[expose] public section

namespace OrientedLines.Discrete

namespace Box

variable {d : ℕ} (U : Box d)

/-- the constant pair of a datum is admissible for it. -/
theorem isAdmissible_constField (p q : Fin d → ℝ) :
    U.IsAdmissible p q (constField p, constField q) := by
  refine ⟨?_, ?_⟩
  · rw [show (constField p, constField q).1 - constField p = 0 from sub_self _]
    exact Submodule.zero_mem _
  · rw [show (constField p, constField q).2 - constField q = 0 from sub_self _]
    exact Submodule.zero_mem _

theorem edgeInner_self_nonneg (F : Site d → Fin d → ℝ) : 0 ≤ U.edgeInner F F := by
  rw [edgeInner]
  refine div_nonneg (Finset.sum_nonneg fun e _ => ?_) (Nat.cast_nonneg _)
  rw [show U.edgeWeight e.1 e.2 * F e.1 e.2 * F e.1 e.2
      = U.edgeWeight e.1 e.2 * F e.1 e.2 ^ 2 from by ring]
  exact mul_nonneg (U.edgeWeight_pos e.1 e.2).le (sq_nonneg _)

/-- **the parallelogram bound**: the squared norm of a difference is at most twice the sum of
the squared norms. -/
theorem edgeInner_sub_self_le (F G : Site d → Fin d → ℝ) :
    U.edgeInner (F - G) (F - G) ≤ 2 * U.edgeInner F F + 2 * U.edgeInner G G := by
  have hadd : U.edgeInner (F + G) (F + G)
      = U.edgeInner F F + U.edgeInner F G + (U.edgeInner G F + U.edgeInner G G) := by
    rw [U.edgeInner_add_left, U.edgeInner_add_right, U.edgeInner_add_right]
  have hsub : U.edgeInner (F - G) (F - G)
      = U.edgeInner F F - U.edgeInner F G - (U.edgeInner G F - U.edgeInner G G) := by
    rw [U.edgeInner_sub_left, U.edgeInner_sub_right, U.edgeInner_sub_right]
  have hnn := U.edgeInner_self_nonneg (F + G)
  rw [hadd] at hnn
  rw [hsub]
  linarith

theorem mulHom_const (c : ℝ) (F : Site d → Fin d → ℝ) :
    mulHom (fun _ _ => c) F = c • F := by
  funext x i
  rw [mulHom_apply]
  rfl

theorem edgeInner_mulHom_const (c : ℝ) (F G : Site d → Fin d → ℝ) :
    U.edgeInner F (mulHom (fun _ _ => c) G) = c * U.edgeInner F G := by
  rw [mulHom_const, U.edgeInner_smul_right]

theorem edgeInner_constField_self (hsize : ∀ j, 0 < U.size j) (p : Fin d → ℝ) :
    U.edgeInner (constField p) (constField p) = ∑ i, p i ^ 2 := by
  rw [U.edgeInner_constField]
  exact Finset.sum_congr rfl fun i _ => by
    rw [U.edgeMean_of_const (F := constField p) (c := p i) hsize i fun _ => rfl]; ring

/-- **the constant trial bound of Proposition 2.2**. -/
theorem coarseForm_const_le (hsize : ∀ j, 0 < U.size j) {ν : ℝ} (hν : 0 < ν)
    (κ : Site d → Fin d → Fin d → ℝ) (p q : Fin d → ℝ) :
    U.coarseForm (fun _ _ => ν) κ p q
      ≤ ν * (∑ i, p i ^ 2) + 2 * ν⁻¹ * (∑ i, q i ^ 2)
        + 2 * ν⁻¹ * U.edgeInner (U.streamOp κ (constField p)) (U.streamOp κ (constField p)) := by
  have hle : U.coarseForm (fun _ _ => ν) κ p q
      ≤ U.energy (fun _ _ => ν) κ (constField p, constField q) :=
    U.minEnergy_le (fun _ _ => hν.le) κ (U.isAdmissible_constField p q)
  refine hle.trans ?_
  rw [U.energy_eq]
  have hfst : U.edgeInner (constField p) (mulHom (fun _ _ => ν) (constField p))
      = ν * ∑ i, p i ^ 2 := by
    rw [U.edgeInner_mulHom_const, U.edgeInner_constField_self hsize]
  have hinv : (fun (x : Site d) (i : Fin d) => ((fun (_ : Site d) (_ : Fin d) => ν) x i)⁻¹)
      = fun (_ : Site d) (_ : Fin d) => ν⁻¹ := rfl
  have hsnd : U.edgeInner (constField q - U.streamOp κ (constField p))
        (mulHom (fun x i => ((fun (_ : Site d) (_ : Fin d) => ν) x i)⁻¹)
          (constField q - U.streamOp κ (constField p)))
      = ν⁻¹ * U.edgeInner (constField q - U.streamOp κ (constField p))
          (constField q - U.streamOp κ (constField p)) := by
    rw [hinv, U.edgeInner_mulHom_const]
  rw [hfst, hsnd]
  have hbound := U.edgeInner_sub_self_le (constField q) (U.streamOp κ (constField p))
  rw [U.edgeInner_constField_self hsize] at hbound
  have hmul := mul_le_mul_of_nonneg_left hbound (le_of_lt (inv_pos.2 hν))
  linarith

/-- the same bound for the datum `(0, q)`, where the stream contributes nothing: this is the
bound `q · σ^{-1}(U) q ≤ ν^{-1}|q|²` of Proposition 2.2. -/
theorem coarseForm_zero_fst_le (hsize : ∀ j, 0 < U.size j) {ν : ℝ} (hν : 0 < ν)
    (κ : Site d → Fin d → Fin d → ℝ) (q : Fin d → ℝ) :
    U.coarseForm (fun _ _ => ν) κ 0 q ≤ 2 * ν⁻¹ * ∑ i, q i ^ 2 := by
  have h := U.coarseForm_const_le hsize hν κ 0 q
  refine h.trans (le_of_eq ?_)
  have hcf : constField (0 : Fin d → ℝ) = (0 : Site d → Fin d → ℝ) := by funext x i; rfl
  have hs0 : U.streamOp κ (constField (0 : Fin d → ℝ)) = 0 := by
    rw [hcf, ← U.streamHom_apply κ 0, map_zero]
  have hz : (∑ i, (0 : Fin d → ℝ) i ^ 2) = 0 :=
    Finset.sum_eq_zero fun i _ => by norm_num
  rw [hs0, U.edgeInner_zero_left, hz]
  ring

end Box

end OrientedLines.Discrete
