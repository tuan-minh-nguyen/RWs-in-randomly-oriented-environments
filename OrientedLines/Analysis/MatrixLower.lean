module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import OrientedLines.Analysis.QuadraticMin

/-!
# The matrix comparison `(matlower)`

Section 2.3 records a comparison used throughout Sections 4 and 5: for symmetric positive
definite `M` and `B` with `M ≥ S M⁻¹ S` and `S B⁻¹ S = B`, a bound `M ≤ B + εI` forces

`B - ε‖B⁻¹‖² I ≤ S (B + εI)⁻¹ S ≤ M ≤ B + εI`.

The manuscript writes the error with the operator norm of `B⁻¹`. Since `‖B⁻¹‖` is the
reciprocal of the smallest eigenvalue of `B`, the hypothesis is recorded here as a lower
bound `B ≥ lam · I` with `lam > 0`, and the error reads `ε / lam²`; this is the same
statement and needs no operator norm.

Everything is phrased through values of quadratic forms. The inverse form is
`invQuad A v = v · A⁻¹ v`, the value at `v` of the form inverse to `A`, built from the Euler
representative of `QuadraticMin`; conjugation by `S` never has to be formed, since the value
of `S A S` at `v` is the value of `A` at `S v`. Three elementary facts do the work: the
Legendre lower bound `2⟪v,w⟫ - A w w ≤ invQuad A v`, the antitonicity of inversion already
proved by the Legendre transform, and the perturbation bound
`invQuad (A + εI) v ≥ invQuad A v - (ε/lam²)‖v‖²`, which comes from the Legendre lower bound
at the representative of `v` for `A`.

## Main results

* `OrientedLines.Analysis.invQuad`: the value `v · A⁻¹ v`.
* `OrientedLines.Analysis.le_invQuad`: the Legendre lower bound.
* `OrientedLines.Analysis.invQuad_antitone`: inversion reverses the order.
* `OrientedLines.Analysis.invQuad_add_smul_inner_ge`: the perturbation bound.
* `OrientedLines.Analysis.matlower`: the comparison `(matlower)`.
* `OrientedLines.Analysis.invQuad_innerL`: the inner-product form is its own inverse.
* `OrientedLines.Analysis.matlower_id`: hence the case `B = I`, which is how Lemma 4.5 turns
  a one-sided trial bound into `‖M - I‖ ≤ ε`.
-/

@[expose] public section

namespace OrientedLines.Analysis

open RealInnerProductSpace

variable {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]

/-- the functional `w ↦ ⟪v, w⟫` -/
noncomputable def dualOf (v : W) : Module.Dual ℝ W := innerₗ W v

omit [FiniteDimensional ℝ W] in
@[simp] theorem dualOf_apply (v w : W) : dualOf v w = ⟪v, w⟫ := rfl

/-- **the value `v · A⁻¹ v` of the inverse form** -/
noncomputable def invQuad {A : W →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hpos : ∀ w : W, w ≠ 0 → 0 < A w w)
    (v : W) : ℝ :=
  dualOf v (euler hpos (-(dualOf v)))

variable {A : W →ₗ[ℝ] W →ₗ[ℝ] ℝ}

/-- the Euler representative of `v` solves `A w₀ u = ⟪v, u⟫`. -/
theorem apply_euler_dualOf (hpos : ∀ w : W, w ≠ 0 → 0 < A w w) (v u : W) :
    A (euler hpos (-(dualOf v))) u = ⟪v, u⟫ := by
  have h := euler_spec hpos (-(dualOf v)) u
  simp only [LinearMap.neg_apply, dualOf_apply] at h
  linarith

/-- the inverse form is the value of `A` at the representative. -/
theorem invQuad_eq_apply (hpos : ∀ w : W, w ≠ 0 → 0 < A w w) (v : W) :
    invQuad hpos v = A (euler hpos (-(dualOf v))) (euler hpos (-(dualOf v))) := by
  rw [invQuad, dualOf_apply, ← apply_euler_dualOf hpos v (euler hpos (-(dualOf v)))]

/-- **the Legendre lower bound**: `2⟪v,w⟫ - A w w ≤ v · A⁻¹ v` for every `w`. -/
theorem le_invQuad (hsymm : ∀ x y : W, A x y = A y x) (hpos : ∀ w : W, w ≠ 0 → 0 < A w w)
    (v w : W) : 2 * ⟪v, w⟫ - A w w ≤ invQuad hpos v := by
  set w₀ := euler hpos (-(dualOf v)) with hw₀
  have hnn : 0 ≤ A (w - w₀) (w - w₀) := by
    rcases eq_or_ne (w - w₀) 0 with h | h
    · rw [h]; simp
    · exact (hpos _ h).le
  have hexp : A (w - w₀) (w - w₀) = A w w - 2 * A w₀ w + A w₀ w₀ := by
    simp only [map_sub, LinearMap.sub_apply]
    rw [hsymm w w₀]
    ring
  have hrep : A w₀ w = ⟪v, w⟫ := apply_euler_dualOf hpos v w
  have hval : A w₀ w₀ = invQuad hpos v := (invQuad_eq_apply hpos v).symm
  rw [hexp, hrep, hval] at hnn
  linarith

/-- **inversion reverses the order**: if `A ≤ C` then `v · C⁻¹ v ≤ v · A⁻¹ v`. -/
theorem invQuad_antitone {C : W →ₗ[ℝ] W →ₗ[ℝ] ℝ} (hsymm : ∀ x y : W, A x y = A y x)
    (hApos : ∀ w : W, w ≠ 0 → 0 < A w w) (hCpos : ∀ w : W, w ≠ 0 → 0 < C w w)
    (hle : ∀ w : W, A w w ≤ C w w) (v : W) : invQuad hCpos v ≤ invQuad hApos v :=
  apply_euler_antitone hsymm hApos hCpos hle (dualOf v)

/-- **the perturbation bound**: adding `ε` times the inner product to a form bounded below
by `lam` times it lowers the inverse form by at most `(ε/lam²)‖v‖²`. -/
theorem invQuad_add_smul_inner_ge {C : W →ₗ[ℝ] W →ₗ[ℝ] ℝ} {lam ε : ℝ}
    (hApos : ∀ w : W, w ≠ 0 → 0 < A w w)
    (hCpos : ∀ w : W, w ≠ 0 → 0 < C w w) (hCsymm : ∀ x y : W, C x y = C y x)
    (hC : ∀ w : W, C w w = A w w + ε * ‖w‖ ^ 2) (hlam : 0 < lam)
    (hlower : ∀ w : W, lam * ‖w‖ ^ 2 ≤ A w w) (hε : 0 ≤ ε) (v : W) :
    invQuad hApos v - ε / lam ^ 2 * ‖v‖ ^ 2 ≤ invQuad hCpos v := by
  set w₀ := euler hApos (-(dualOf v)) with hw₀
  have hrep : A w₀ w₀ = ⟪v, w₀⟫ := apply_euler_dualOf hApos v w₀
  have hval : A w₀ w₀ = invQuad hApos v := (invQuad_eq_apply hApos v).symm
  -- the Legendre lower bound for `C` at the representative for `A`
  have hleg : 2 * ⟪v, w₀⟫ - C w₀ w₀ ≤ invQuad hCpos v := le_invQuad hCsymm hCpos v w₀
  rw [hC w₀] at hleg
  -- the representative is no longer than `‖v‖ / lam`
  have hnorm : lam * ‖w₀‖ ^ 2 ≤ ‖v‖ * ‖w₀‖ := by
    calc lam * ‖w₀‖ ^ 2 ≤ A w₀ w₀ := hlower w₀
      _ = ⟪v, w₀⟫ := hrep
      _ ≤ ‖v‖ * ‖w₀‖ := real_inner_le_norm v w₀
  have hsq : ‖w₀‖ ^ 2 ≤ ‖v‖ ^ 2 / lam ^ 2 := by
    rcases eq_or_lt_of_le (norm_nonneg w₀) with h | h
    · rw [← h, show (0:ℝ) ^ 2 = 0 from by norm_num]
      positivity
    · have hle : lam * ‖w₀‖ ≤ ‖v‖ := by
        have := hnorm
        nlinarith
      have hnn : 0 ≤ ‖v‖ := norm_nonneg v
      rw [le_div_iff₀ (by positivity)]
      nlinarith
  have hpert : ε * ‖w₀‖ ^ 2 ≤ ε / lam ^ 2 * ‖v‖ ^ 2 := by
    have : ε * ‖w₀‖ ^ 2 ≤ ε * (‖v‖ ^ 2 / lam ^ 2) := by gcongr
    calc ε * ‖w₀‖ ^ 2 ≤ ε * (‖v‖ ^ 2 / lam ^ 2) := this
      _ = ε / lam ^ 2 * ‖v‖ ^ 2 := by ring
  rw [← hval, hrep]
  linarith

/-- **the matrix comparison `(matlower)`**: with `S` norm preserving, `M ≥ S M⁻¹ S`,
`S B⁻¹ S = B` and `B ≥ lam · I`, a bound `M ≤ B + ε I` gives
`B - (ε/lam²) I ≤ S (B + εI)⁻¹ S ≤ M ≤ B + ε I`.
The three parts are stated as values of quadratic forms, the value of `S X S` at `v` being
that of `X` at `S v`. Symmetry of `B` is not needed: what the argument uses of `B` is the
hypothesis `S B⁻¹ S = B` and the lower bound, so it is not assumed. -/
theorem matlower {M B C : W →ₗ[ℝ] W →ₗ[ℝ] ℝ} {S : W → W} {lam ε : ℝ}
    (hMsymm : ∀ x y : W, M x y = M y x) (hCsymm : ∀ x y : W, C x y = C y x)
    (hMpos : ∀ w : W, w ≠ 0 → 0 < M w w) (hBpos : ∀ w : W, w ≠ 0 → 0 < B w w)
    (hCpos : ∀ w : W, w ≠ 0 → 0 < C w w)
    (hC : ∀ w : W, C w w = B w w + ε * ‖w‖ ^ 2)
    (hS : ∀ w : W, ‖S w‖ = ‖w‖)
    (hMinv : ∀ v : W, invQuad hMpos (S v) ≤ M v v)
    (hBinv : ∀ v : W, invQuad hBpos (S v) = B v v)
    (hlam : 0 < lam) (hlower : ∀ w : W, lam * ‖w‖ ^ 2 ≤ B w w) (hε : 0 ≤ ε)
    (hMB : ∀ w : W, M w w ≤ C w w) (v : W) :
    B v v - ε / lam ^ 2 * ‖v‖ ^ 2 ≤ invQuad hCpos (S v)
      ∧ invQuad hCpos (S v) ≤ M v v ∧ M v v ≤ B v v + ε * ‖v‖ ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · have h := invQuad_add_smul_inner_ge (A := B) (C := C) hBpos hCpos hCsymm hC
      hlam hlower hε (S v)
    rw [hBinv v, hS v] at h
    exact h
  · calc invQuad hCpos (S v) ≤ invQuad hMpos (S v) :=
          invQuad_antitone (A := M) (C := C) hMsymm hMpos hCpos hMB (S v)
      _ ≤ M v v := hMinv v
  · rw [← hC v]
    exact hMB v

/-- **the inner-product form is its own inverse**: its Euler representative of `v` is `v`. -/
theorem invQuad_innerL (hpos : ∀ w : W, w ≠ 0 → 0 < (innerₗ W) w w) (v : W) :
    invQuad hpos v = ‖v‖ ^ 2 := by
  set w₀ := euler hpos (-(dualOf v)) with hw₀
  have hrep : ∀ u : W, ⟪w₀, u⟫ = ⟪v, u⟫ := fun u => apply_euler_dualOf hpos v u
  have hdiff : ⟪w₀ - v, w₀ - v⟫ = 0 := by
    rw [inner_sub_left, hrep (w₀ - v)]
    ring
  have hzero : w₀ = v := sub_eq_zero.1 (inner_self_eq_zero.1 hdiff)
  rw [invQuad_eq_apply hpos v, ← hw₀, hzero]
  exact real_inner_self_eq_norm_sq v

/-- **the case `B = I` of `(matlower)`**: a symmetric positive definite `M` whose inverse form
is dominated through `S`, and which is at most `(1+ε)I`, differs from `I` by at most `ε`. This
is how Lemma 4.5 turns a one-sided trial bound into a two-sided matrix estimate. -/
theorem matlower_id {M : W →ₗ[ℝ] W →ₗ[ℝ] ℝ} {S : W → W} {ε : ℝ}
    (hMsymm : ∀ x y : W, M x y = M y x) (hMpos : ∀ w : W, w ≠ 0 → 0 < M w w)
    (hS : ∀ w : W, ‖S w‖ = ‖w‖) (hMinv : ∀ v : W, invQuad hMpos (S v) ≤ M v v)
    (hε : 0 ≤ ε) (hMB : ∀ w : W, M w w ≤ (1 + ε) * ‖w‖ ^ 2) (v : W) :
    |M v v - ‖v‖ ^ 2| ≤ ε * ‖v‖ ^ 2 := by
  have hinner : ∀ w : W, (innerₗ W) w w = ‖w‖ ^ 2 := fun w => real_inner_self_eq_norm_sq w
  have hBpos : ∀ w : W, w ≠ 0 → 0 < (innerₗ W) w w := fun w hw => by
    rw [hinner w]
    exact pow_pos (norm_pos_iff.2 hw) 2
  have hCpos : ∀ w : W, w ≠ 0 → 0 < ((1 + ε) • (innerₗ W)) w w := fun w hw => by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, hinner w]
    exact mul_pos (by linarith) (pow_pos (norm_pos_iff.2 hw) 2)
  have hCsymm : ∀ x y : W, ((1 + ε) • (innerₗ W)) x y = ((1 + ε) • (innerₗ W)) y x := by
    intro x y
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [show (innerₗ W) x y = ⟪x, y⟫ from rfl, show (innerₗ W) y x = ⟪y, x⟫ from rfl,
      real_inner_comm]
  have hC : ∀ w : W, ((1 + ε) • (innerₗ W)) w w = (innerₗ W) w w + ε * ‖w‖ ^ 2 := by
    intro w
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, hinner w]
    ring
  have hBinv : ∀ u : W, invQuad hBpos (S u) = (innerₗ W) u u := by
    intro u
    rw [invQuad_innerL hBpos (S u), hS u, hinner u]
  have hlower : ∀ w : W, (1:ℝ) * ‖w‖ ^ 2 ≤ (innerₗ W) w w := fun w => by
    rw [hinner w, one_mul]
  have hMC : ∀ w : W, M w w ≤ ((1 + ε) • (innerₗ W)) w w := fun w => by
    rw [LinearMap.smul_apply, LinearMap.smul_apply, smul_eq_mul, hinner w]
    exact hMB w
  obtain ⟨h1, h2, h3⟩ := matlower (M := M) (B := innerₗ W) (C := (1 + ε) • (innerₗ W))
    (S := S) (lam := 1) (ε := ε) hMsymm hCsymm hMpos hBpos hCpos hC hS hMinv hBinv
    one_pos hlower hε hMC v
  rw [hinner v] at h1 h3
  rw [abs_le]
  constructor
  · have := h1.trans h2
    simp only [one_pow, div_one] at this
    linarith
  · linarith

end OrientedLines.Analysis
