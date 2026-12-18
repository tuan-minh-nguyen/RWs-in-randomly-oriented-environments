module

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.LinearAlgebra.Dual.Lemmas
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Tactic.Linarith

/-!
# Minimising a positive definite quadratic function

On a finite-dimensional real vector space, a symmetric bilinear form `B` that is positive
definite and a linear functional `L` give the quadratic function `w ↦ B w w + 2 L w`. It has
exactly one minimiser, the solution of the Euler equation `B w₀ v + L v = 0`, and the
function exceeds its minimum by exactly `B (w - w₀) (w - w₀)`.

This is the elementary fact behind the variational problem `(energy)` of the manuscript: the
energy of a cell is such a function on the finite-dimensional space of its potential and
solenoidal fields, and the identity `quadratic_eq_add` is what turns the Euler equation into
the gluing identity `(strict)`.
-/

@[expose] public section

namespace OrientedLines.Analysis

variable {W : Type*} [AddCommGroup W] [Module ℝ W]

/-- the quadratic function `w ↦ B w w + 2 L w` -/
def quadratic (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (L : W →ₗ[ℝ] ℝ) (w : W) : ℝ := B w w + 2 * L w

variable {B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ} {L : W →ₗ[ℝ] ℝ}

/-- a positive definite form is injective as a map to the dual space -/
theorem injective_of_posDef (hpos : ∀ w : W, w ≠ 0 → 0 < B w w) : Function.Injective B := by
  intro w₁ w₂ h
  by_contra hne
  have hB : B (w₁ - w₂) = 0 := by rw [map_sub, h, sub_self]
  have hzero : B (w₁ - w₂) (w₁ - w₂) = 0 := by rw [hB]; simp
  exact absurd hzero (ne_of_gt (hpos _ (sub_ne_zero.2 hne)))

/-- **the Euler equation is solvable**: on a finite-dimensional space a positive definite
form represents every linear functional. -/
theorem exists_forall_apply_eq [FiniteDimensional ℝ W] (hpos : ∀ w : W, w ≠ 0 → 0 < B w w)
    (L : W →ₗ[ℝ] ℝ) : ∃ w₀ : W, ∀ v : W, B w₀ v + L v = 0 := by
  have hrank : Module.finrank ℝ W = Module.finrank ℝ (Module.Dual ℝ W) :=
    Subspace.dual_finrank_eq.symm
  obtain ⟨w, hw⟩ :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hrank).1
      (injective_of_posDef hpos) (-L)
  refine ⟨w, fun v => ?_⟩
  have := congrFun (congrArg (fun f : W →ₗ[ℝ] ℝ => (f : W → ℝ)) hw) v
  simp only [LinearMap.neg_apply] at this
  rw [this]
  ring

/-- a positive definite form identifies a finite-dimensional space with its dual -/
noncomputable def toDualEquiv [FiniteDimensional ℝ W] (hpos : ∀ w : W, w ≠ 0 → 0 < B w w) :
    W ≃ₗ[ℝ] Module.Dual ℝ W :=
  LinearEquiv.ofBijective B
    ⟨injective_of_posDef hpos,
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        Subspace.dual_finrank_eq.symm).1 (injective_of_posDef hpos)⟩

@[simp] theorem toDualEquiv_apply [FiniteDimensional ℝ W] (hpos : ∀ w : W, w ≠ 0 → 0 < B w w)
    (w : W) : toDualEquiv hpos w = B w := rfl

/-- **the solution of the Euler equation, as a linear function of the linear part.** -/
noncomputable def euler [FiniteDimensional ℝ W] (hpos : ∀ w : W, w ≠ 0 → 0 < B w w) :
    Module.Dual ℝ W →ₗ[ℝ] W :=
  -(toDualEquiv hpos).symm.toLinearMap

theorem euler_spec [FiniteDimensional ℝ W] (hpos : ∀ w : W, w ≠ 0 → 0 < B w w)
    (L : Module.Dual ℝ W) (v : W) : B (euler hpos L) v + L v = 0 := by
  have hsymm : (toDualEquiv hpos) ((toDualEquiv hpos).symm L) = L :=
    (toDualEquiv hpos).apply_symm_apply L
  have hB : B ((toDualEquiv hpos).symm L) = L := hsymm
  have : B (euler hpos L) = -L := by
    rw [euler]
    simp only [LinearMap.neg_apply, map_neg, LinearEquiv.coe_coe, hB]
  rw [this]
  simp

/-- **the excess over the minimum is the energy of the difference.** -/
theorem quadratic_eq_add (hsymm : ∀ v w : W, B v w = B w v) {w₀ : W}
    (h : ∀ v : W, B w₀ v + L v = 0) (w : W) :
    quadratic B L w = quadratic B L w₀ + B (w - w₀) (w - w₀) := by
  have hw : w = w₀ + (w - w₀) := by abel
  have hB : B w w = B w₀ w₀ + 2 * B w₀ (w - w₀) + B (w - w₀) (w - w₀) := by
    conv_lhs => rw [hw]
    simp only [map_add, LinearMap.add_apply]
    rw [hsymm (w - w₀) w₀]
    ring
  have hL : L w = L w₀ + L (w - w₀) := by
    conv_lhs => rw [hw]
    rw [map_add]
  have heuler := h (w - w₀)
  unfold quadratic
  rw [hB, hL]
  linarith

/-- the solution of the Euler equation minimises the quadratic function -/
theorem quadratic_le (hsymm : ∀ v w : W, B v w = B w v) (hpos : ∀ w : W, w ≠ 0 → 0 < B w w)
    {w₀ : W} (h : ∀ v : W, B w₀ v + L v = 0) (w : W) :
    quadratic B L w₀ ≤ quadratic B L w := by
  rw [quadratic_eq_add hsymm h w]
  rcases eq_or_ne w w₀ with rfl | hne
  · simp
  · exact le_add_of_nonneg_right (le_of_lt (hpos _ (sub_ne_zero.2 hne)))

/-- it is the only minimiser -/
theorem eq_of_quadratic_le (hsymm : ∀ v w : W, B v w = B w v)
    (hpos : ∀ w : W, w ≠ 0 → 0 < B w w) {w₀ w : W} (h : ∀ v : W, B w₀ v + L v = 0)
    (hle : quadratic B L w ≤ quadratic B L w₀) : w = w₀ := by
  by_contra hne
  have hlt : quadratic B L w₀ < quadratic B L w := by
    rw [quadratic_eq_add hsymm h w]
    exact lt_add_of_pos_right _ (hpos _ (sub_ne_zero.2 hne))
  exact absurd hle (not_le.2 hlt)

/-- the solution of the Euler equation is unique -/
theorem eq_of_forall_apply_eq (hpos : ∀ w : W, w ≠ 0 → 0 < B w w) {w₀ w₁ : W}
    (h₀ : ∀ v : W, B w₀ v + L v = 0) (h₁ : ∀ v : W, B w₁ v + L v = 0) : w₀ = w₁ := by
  refine injective_of_posDef hpos (LinearMap.ext fun v => ?_)
  have := h₀ v
  have := h₁ v
  linarith

/-- **the variational problem has exactly one solution**, which is the solution of the Euler
equation. -/
theorem existsUnique_quadratic_min [FiniteDimensional ℝ W] (hsymm : ∀ v w : W, B v w = B w v)
    (hpos : ∀ w : W, w ≠ 0 → 0 < B w w) (L : W →ₗ[ℝ] ℝ) :
    ∃! w₀ : W, ∀ w : W, quadratic B L w₀ ≤ quadratic B L w := by
  obtain ⟨w₀, hw₀⟩ := exists_forall_apply_eq hpos L
  refine ⟨w₀, fun w => quadratic_le hsymm hpos hw₀ w, fun w hw => ?_⟩
  exact eq_of_quadratic_le hsymm hpos hw₀ (hw w₀)

/-! ### Inversion reverses the order -/

/-- the value of a positive definite form at its Riesz representative is the negative of the
minimum of the associated quadratic function -/
theorem apply_euler_eq [FiniteDimensional ℝ W] {B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    (hpos : ∀ w : W, w ≠ 0 → 0 < B w w) (ℓ : Module.Dual ℝ W) :
    quadratic B (-ℓ) (euler hpos (-ℓ)) = -ℓ (euler hpos (-ℓ)) := by
  have h := euler_spec hpos (-ℓ) (euler hpos (-ℓ))
  simp only [LinearMap.neg_apply] at h
  unfold quadratic
  simp only [LinearMap.neg_apply]
  linarith

/-- **inversion reverses the order of positive definite forms**: if `A ≤ B` then the value
of `B` at the representative of `ℓ` is at most that of `A`. The proof is the Legendre
transform: the value is the negative of a minimum, and the larger form has the larger
quadratic function. -/
theorem apply_euler_antitone [FiniteDimensional ℝ W] {A B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    (hAsymm : ∀ v w : W, A v w = A w v) (hApos : ∀ w : W, w ≠ 0 → 0 < A w w)
    (hBpos : ∀ w : W, w ≠ 0 → 0 < B w w)
    (hle : ∀ w : W, A w w ≤ B w w) (ℓ : Module.Dual ℝ W) :
    ℓ (euler hBpos (-ℓ)) ≤ ℓ (euler hApos (-ℓ)) := by
  have hA := apply_euler_eq hApos ℓ
  have hB := apply_euler_eq hBpos ℓ
  have hmin : quadratic A (-ℓ) (euler hApos (-ℓ)) ≤ quadratic A (-ℓ) (euler hBpos (-ℓ)) :=
    quadratic_le hAsymm hApos (euler_spec hApos (-ℓ)) _
  have hcmp : quadratic A (-ℓ) (euler hBpos (-ℓ)) ≤ quadratic B (-ℓ) (euler hBpos (-ℓ)) := by
    unfold quadratic
    have := hle (euler hBpos (-ℓ))
    linarith
  rw [hA] at hmin
  rw [hB] at hcmp
  linarith

/-- **the Legendre transform**: the value of a positive definite form at the representative of
`ℓ` is the supremum of `2 ℓ w - B w w`. The supremum is attained at the representative, so it
is a maximum, and it exhibits the value as a supremum of affine-quadratic functions, which is
what makes it measurable in a parameter the form depends on. -/
theorem le_apply_euler [FiniteDimensional ℝ W] {B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    (hsymm : ∀ v w : W, B v w = B w v) (hpos : ∀ w : W, w ≠ 0 → 0 < B w w)
    (ℓ : Module.Dual ℝ W) (w : W) :
    2 * ℓ w - B w w ≤ ℓ (euler hpos (-ℓ)) := by
  have hval : B (euler hpos (-ℓ)) (euler hpos (-ℓ)) = ℓ (euler hpos (-ℓ)) := by
    have h := apply_euler_eq hpos ℓ
    unfold quadratic at h
    simp only [LinearMap.neg_apply] at h
    linarith
  have hmin := quadratic_le hsymm hpos (euler_spec hpos (-ℓ)) w
  unfold quadratic at hmin
  simp only [LinearMap.neg_apply] at hmin
  linarith

theorem apply_euler_eq_iSup [FiniteDimensional ℝ W] {B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ}
    (hsymm : ∀ v w : W, B v w = B w v) (hpos : ∀ w : W, w ≠ 0 → 0 < B w w)
    (ℓ : Module.Dual ℝ W) :
    ℓ (euler hpos (-ℓ)) = ⨆ w : W, (2 * ℓ w - B w w) := by
  set w₀ := euler hpos (-ℓ) with hw₀
  have hval : B w₀ w₀ = ℓ w₀ := by
    have h := apply_euler_eq hpos ℓ
    unfold quadratic at h
    simp only [LinearMap.neg_apply, ← hw₀] at h
    linarith
  have hub : ∀ w : W, 2 * ℓ w - B w w ≤ ℓ w₀ := fun w => le_apply_euler hsymm hpos ℓ w
  have hbdd : BddAbove (Set.range fun w : W => 2 * ℓ w - B w w) := ⟨ℓ w₀, by
    rintro _ ⟨w, rfl⟩
    exact hub w⟩
  refine le_antisymm ?_ (ciSup_le hub)
  have hat : 2 * ℓ w₀ - B w₀ w₀ = ℓ w₀ := by rw [hval]; ring
  exact hat ▸ le_ciSup hbdd w₀

/-! ### The polynomial expansion in a finite-dimensional parameter -/

section Poly

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **a quadratic form in a finite-dimensional parameter is a polynomial** in its
coordinates. -/
theorem bilin_comp_eq_poly (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (L : (ι → ℝ) →ₗ[ℝ] W) (c : ι → ℝ) :
    B (L c) (L c)
      = ∑ i, ∑ j, c i * c j * B (L (Pi.single i 1)) (L (Pi.single j 1)) := by
  have hcsum : c = ∑ i, c i • (Pi.single i 1 : ι → ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  have hc : L c = ∑ i, c i • L (Pi.single i 1) := by
    conv_lhs => rw [hcsum]
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have hlin : ∀ w : W, B w (L c) = ∑ j, c j * B w (L (Pi.single j 1)) := by
    intro w
    conv_lhs => rw [hc]
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul]
  have hlinL : ∀ w : W, B (L c) w = ∑ i, c i * B (L (Pi.single i 1)) w := by
    intro w
    conv_lhs => rw [hc]
    rw [map_sum]
    simp only [LinearMap.sum_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
  rw [hlinL (L c)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hlin (L (Pi.single i 1)), Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

/-- a linear form in a finite-dimensional parameter is a polynomial in its coordinates -/
theorem lin_comp_eq_poly (ℓ : W →ₗ[ℝ] ℝ) (L : (ι → ℝ) →ₗ[ℝ] W) (c : ι → ℝ) :
    ℓ (L c) = ∑ i, c i * ℓ (L (Pi.single i 1)) := by
  have hcsum : c = ∑ i, c i • (Pi.single i 1 : ι → ℝ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hcsum]
  rw [map_sum, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, map_smul, smul_eq_mul]

end Poly

/-! ### Orthogonal complements -/

/-- the orthogonal complement of a subspace for a bilinear form -/
def orthog (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (S : Submodule ℝ W) : Submodule ℝ W where
  carrier := {v | ∀ w ∈ S, B v w = 0}
  add_mem' hv hv' := fun w hw => by rw [map_add, LinearMap.add_apply, hv w hw, hv' w hw, add_zero]
  zero_mem' := fun w _ => by rw [map_zero, LinearMap.zero_apply]
  smul_mem' c _ hv := fun w hw => by
    rw [map_smul, LinearMap.smul_apply, hv w hw, smul_zero]

theorem mem_orthog {B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ} {S : Submodule ℝ W} {v : W} :
    v ∈ orthog B S ↔ ∀ w ∈ S, B v w = 0 := Iff.rfl

variable {B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ}

/-- **a positive definite form decomposes a finite-dimensional space along any subspace.** -/
theorem exists_mem_sub_mem_orthog [FiniteDimensional ℝ W]
    (hpos : ∀ w : W, w ≠ 0 → 0 < B w w) (S : Submodule ℝ W) (v : W) :
    ∃ s ∈ S, v - s ∈ orthog B S := by
  have hposS : ∀ w : S, w ≠ 0 → 0 < (B.compl₁₂ S.subtype S.subtype) w w := by
    intro w hw
    exact hpos (w : W) (fun h => hw (Subtype.ext h))
  obtain ⟨s, hs⟩ := exists_forall_apply_eq hposS
    { toFun := fun w => -B v (w : W)
      map_add' := fun w w' => by
        simp only [Submodule.coe_add, map_add]
        ring
      map_smul' := fun c w => by
        simp only [Submodule.coe_smul, map_smul, smul_eq_mul, RingHom.id_apply]
        ring }
  refine ⟨(s : W), s.2, fun w hw => ?_⟩
  have h := hs ⟨w, hw⟩
  simp only [LinearMap.compl₁₂_apply, Submodule.subtype_apply, LinearMap.coe_mk,
    AddHom.coe_mk] at h
  rw [map_sub, LinearMap.sub_apply]
  linarith

/-- **the double orthogonal complement of a subspace is the subspace.** -/
theorem orthog_orthog [FiniteDimensional ℝ W] (hsymm : ∀ v w : W, B v w = B w v)
    (hpos : ∀ w : W, w ≠ 0 → 0 < B w w) (S : Submodule ℝ W) :
    orthog B (orthog B S) = S := by
  refine le_antisymm (fun u hu => ?_) (fun s hs => ?_)
  · obtain ⟨s, hs, hr⟩ := exists_mem_sub_mem_orthog hpos S u
    have hzero : B (u - s) (u - s) = 0 := by
      have h1 : B u (u - s) = 0 := hu _ hr
      have h2 : B s (u - s) = 0 := by rw [hsymm]; exact hr s hs
      rw [map_sub, hsymm (u - s) u, hsymm (u - s) s, h1, h2, sub_zero]
    have : u - s = 0 := by
      by_contra hne
      exact absurd hzero (ne_of_gt (hpos _ hne))
    have : u = s := by
      rw [← sub_eq_zero]
      exact this
    rw [this]
    exact hs
  · exact fun v hv => by rw [hsymm]; exact hv s hs

/-- **the Cauchy–Schwarz inequality** for a positive semidefinite symmetric bilinear form -/
theorem sq_apply_le (hsymm : ∀ v w : W, B v w = B w v) (hpos : ∀ w : W, 0 ≤ B w w)
    (v w : W) : B v w ^ 2 ≤ B v v * B w w := by
  have hexpand : ∀ t : ℝ, B (v + t • w) (v + t • w)
      = B v v + 2 * t * B v w + t ^ 2 * B w w := by
    intro t
    simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      hsymm w v]
    ring
  have hnn : ∀ t : ℝ, 0 ≤ B v v + 2 * t * B v w + t ^ 2 * B w w := fun t =>
    hexpand t ▸ hpos (v + t • w)
  by_cases hw : B w w = 0
  · have hzero : B v w = 0 := by
      by_contra hne
      have ht := hnn (-(B v v + 1) / (2 * B v w))
      rw [hw, mul_zero, add_zero] at ht
      have h2 : 2 * (-(B v v + 1) / (2 * B v w)) * B v w = -(B v v + 1) := by
        field_simp
      rw [h2] at ht
      linarith
    rw [hzero, hw]
    simp
  · have hwpos : 0 < B w w := lt_of_le_of_ne (hpos w) (Ne.symm hw)
    have ht := hnn (-(B v w) / B w w)
    have h2 : 2 * (-(B v w) / B w w) * B v w + (-(B v w) / B w w) ^ 2 * B w w
        = -(B v w ^ 2) / B w w := by
      field_simp
      ring
    rw [add_assoc, h2] at ht
    have h3 := mul_le_mul_of_nonneg_right ht hwpos.le
    rw [zero_mul, add_mul, div_mul_cancel₀ _ hwpos.ne'] at h3
    linarith

end OrientedLines.Analysis
