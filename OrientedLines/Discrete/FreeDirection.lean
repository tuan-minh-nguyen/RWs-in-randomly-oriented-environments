module

public import OrientedLines.Discrete.DivForm
public import OrientedLines.Discrete.StreamDivergence
public import OrientedLines.Discrete.Symmetry

/-!
# The free directions of Proposition 2.3

Proposition 2.3 identifies the pure flux block exactly in a free direction: for `j > d_fix`
and every cell `U`, `σ_{R,*}^{-1}(U) e_j = ν^{-1} e_j`. Its proof exhibits the constant pair
`F = 0`, `γ = e_j` as the minimiser of the variational problem at the datum `(0, e_j)`,
checking the two Euler equations, and `coarseForm_pure_flux_eq` already records that step.

This module discharges the two hypotheses of that step from the structure of the problem,
leaving only the manuscript's `∇^*κ_R e_j = 0`.

The flux equation needs the constant field `q` to be orthogonal to `L²_{sol,0}(U)`. That is
not an extra assumption: a constant edge field is itself a gradient, of the linear function
`x ↦ ∑_i a_i x_i`, and `L²_{sol,0}(U)` is orthogonal to every gradient by definition. The
potential equation needs `⟨q, σ^{-1}κ_U ∇u⟩ = 0`, which the skewness of the stream turns
into `⟨κ_U q, ∇u⟩ = 0`; so it holds as soon as the stream of the constant field is itself
orthogonal to the gradients of the zero-boundary potentials, which is exactly
`∇^*κ_R e_j = 0` in the interior — on the boundary nothing is asked, since the potentials
vanish there.

## Main results

* `OrientedLines.Discrete.constField_eq_grad`: a constant edge field is a gradient.
* `OrientedLines.Discrete.Box.edgeInner_solZero_constField`: hence `L²_{sol,0}(U)` is
  orthogonal to the constant fields.
* `OrientedLines.Discrete.Box.coarseForm_pure_flux_eq_of_const`: the minimum at a pure flux
  datum for a coefficient field constant in each direction, given `∇^*κ_U q = 0`.
* `OrientedLines.Discrete.Box.streamForm_constField`: the stream form of a cell on a
  constant field.
* `OrientedLines.Discrete.Box.streamForm_constField_grad`: the plaquette expansion of the
  stream form on a constant field and a gradient.
* `OrientedLines.Discrete.Box.streamNum_constField`: the stream of a constant field at an
  edge, as a sum over the plaquettes carrying that edge.
* `OrientedLines.Discrete.Box.mem_plaquettes_of_interior`: near an interior vertex every
  such plaquette lies in the cell.
* `OrientedLines.Discrete.Box.streamOp_constField_sub_unit`: hence the stream of a constant
  field does not change along the edge's own direction at an interior vertex, as soon as the
  entries it meets do not.
* `OrientedLines.Discrete.Box.edgeInner_grad_streamOp_constField_eq_zero`: which is the
  manuscript's `∇^*κ_R e_j = 0`.
* `OrientedLines.Discrete.Box.coarseForm_pure_flux_eq_of_stream`: the free-direction
  computation with both Euler equations discharged.
* `OrientedLines.Discrete.Box.edgeInner_grad_eq_zero_of_const_along`: a field constant along
  its own direction at the interior vertices satisfies that condition. Only the interior is
  asked about, since off the edges the stream of a field vanishes and the two sides would
  not agree there.
-/

@[expose] public section

namespace OrientedLines.Discrete

variable {d : ℕ}

/-- **a constant edge field is a gradient**, of the linear function `x ↦ ∑_i a_i x_i`. -/
theorem constField_eq_grad (a : Fin d → ℝ) :
    constField a = grad (fun x => ∑ i, a i * (x i : ℝ)) := by
  funext x j
  show a j = (∑ i, a i * (((x + unit j) i : ℤ) : ℝ)) - ∑ i, a i * ((x i : ℤ) : ℝ)
  rw [← Finset.sum_sub_distrib]
  have key : ∀ i ∈ Finset.univ,
      a i * (((x + unit j) i : ℤ) : ℝ) - a i * ((x i : ℤ) : ℝ)
        = if i = j then a j else 0 := by
    intro i _
    have hu : (x + unit j) i = x i + (if j = i then 1 else 0) := by
      simp [unit, Pi.single_apply, eq_comm]
    rw [hu]
    rcases eq_or_ne i j with h | h
    · subst h
      have h1 : (if i = i then (1:ℤ) else 0) = 1 := if_pos rfl
      have h2 : (if i = i then a i else 0) = a i := if_pos rfl
      rw [h1, h2]
      push_cast
      ring
    · rw [if_neg h, if_neg (Ne.symm h)]
      push_cast
      ring
  rw [Finset.sum_congr rfl key]
  simp

/-- the linear function whose gradient is the constant field `a` grows by `a k` along a step
in the direction `k`. -/
theorem linForm_add_unit (a : Fin d → ℝ) (y : Site d) (k : Fin d) :
    (∑ i, a i * (((y + unit k) i : ℤ) : ℝ)) = (∑ i, a i * ((y i : ℤ) : ℝ)) + a k := by
  have h := congrFun (congrFun (constField_eq_grad a) y) k
  simp only [constField, grad] at h
  linarith

@[simp] theorem faceA_constField (a : Fin d → ℝ) (y : Site d) (k l : Fin d) :
    faceA (constField a) y k l = a k := by
  rw [faceA]
  show (a k + a k) / 2 = a k
  ring

@[simp] theorem faceB_constField (a : Fin d → ℝ) (y : Site d) (k l : Fin d) :
    faceB (constField a) y k l = a l := by
  rw [faceB]
  show (a l + a l) / 2 = a l
  ring

theorem unit_bounds (i j : Fin d) : 0 ≤ unit i j ∧ unit i j ≤ 1 := by
  rcases eq_or_ne j i with rfl | h
  · rw [unit_self]; omega
  · rw [unit_of_ne h]; omega

theorem unit_add_unit_bounds {i l : Fin d} (h : i ≠ l) (j : Fin d) :
    0 ≤ (unit i + unit l) j ∧ (unit i + unit l) j ≤ 1 := by
  show 0 ≤ unit i j + unit l j ∧ unit i j + unit l j ≤ 1
  rcases eq_or_ne j i with rfl | hji
  · rw [unit_self, unit_of_ne h]; omega
  · rw [unit_of_ne hji]
    have := unit_bounds l j
    omega

theorem bounds_of_sub (x s : Site d) (hs : ∀ j, 0 ≤ s j ∧ s j ≤ 1) (j : Fin d) :
    x j - 1 ≤ (x - s) j ∧ (x - s) j ≤ x j := by
  have := hs j
  show x j - 1 ≤ x j - s j ∧ x j - s j ≤ x j
  omega

namespace Box

variable (U : Box d)

/-- **the stream form of a cell on a constant field**: the corner averages of a constant
field are its entries, so only the entries in the plaquette's two directions survive. -/
theorem streamForm_constField (κ : Site d → Fin d → Fin d → ℝ) (a : Fin d → ℝ)
    (Q : Site d → Fin d → ℝ) :
    U.streamForm κ (constField a) Q
      = (∑ p ∈ U.plaquettes, U.plaquetteWeight p.1 p.2.1 p.2.2 * κ p.1 p.2.1 p.2.2 *
          (a p.2.1 * faceB Q p.1 p.2.1 p.2.2 - a p.2.2 * faceA Q p.1 p.2.1 p.2.2))
        / U.volume := by
  rw [streamForm]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [faceA_constField, faceB_constField]

/-- **a solenoidal field is orthogonal to the constant fields**. -/
theorem edgeInner_solZero_constField {G : Site d → Fin d → ℝ} (hG : G ∈ U.solZero)
    (a : Fin d → ℝ) : U.edgeInner G (constField a) = 0 := by
  rw [constField_eq_grad a]
  exact hG.2 _

/-- multiplying by a coefficient field constant in each direction turns the pairing of a
constant field with `G` into the pairing of `G` with a constant field. -/
theorem edgeInner_constField_mulHom {c : Site d → Fin d → ℝ} {s : Fin d → ℝ}
    (hc : ∀ x i, c x i = s i) (q : Fin d → ℝ) (G : Site d → Fin d → ℝ) :
    U.edgeInner (constField q) (mulHom c G)
      = U.edgeInner G (constField (fun i => q i * s i)) := by
  unfold edgeInner
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [constField, mulHom_apply, hc]
  ring

/-- **the flux Euler equation at a pure flux datum**, for a coefficient field constant in
each direction. -/
theorem edgeInner_constField_mulHom_solZero {c : Site d → Fin d → ℝ} {s : Fin d → ℝ}
    (hc : ∀ x i, c x i = s i) (q : Fin d → ℝ) {G : Site d → Fin d → ℝ}
    (hG : G ∈ U.solZero) : U.edgeInner (constField q) (mulHom c G) = 0 := by
  rw [U.edgeInner_constField_mulHom hc q G]
  exact U.edgeInner_solZero_constField hG _

/-- **the potential Euler equation at a pure flux datum**: it holds as soon as the stream of
the constant field is orthogonal to the gradients of the zero-boundary potentials, which is
the manuscript's `∇^*κ_U q = 0` in the interior. -/
theorem edgeInner_constField_mulHom_streamOp {c : Site d → Fin d → ℝ} {s : Fin d → ℝ}
    (hc : ∀ x i, c x i = s i) (q : Fin d → ℝ) (κ : Site d → Fin d → Fin d → ℝ)
    (hκ : ∀ u ∈ U.zeroBoundary,
      U.edgeInner (U.streamOp κ (constField (fun i => q i * s i))) (grad u) = 0)
    {F : Site d → Fin d → ℝ} (hF : F ∈ U.potZero) :
    U.edgeInner (constField q) (mulHom c (U.streamOp κ F)) = 0 := by
  obtain ⟨u, hu, rfl⟩ := hF
  set a : Fin d → ℝ := fun i => q i * s i with ha
  calc U.edgeInner (constField q) (mulHom c (U.streamOp κ (grad u)))
      = U.edgeInner (U.streamOp κ (grad u)) (constField a) :=
        U.edgeInner_constField_mulHom hc q _
    _ = U.edgeInner (constField a) (U.streamOp κ (grad u)) := U.edgeInner_comm _ _
    _ = U.streamForm κ (constField a) (grad u) := U.edgeInner_streamOp κ _ _
    _ = -U.streamForm κ (grad u) (constField a) := U.streamForm_skew κ _ _
    _ = -U.edgeInner (grad u) (U.streamOp κ (constField a)) := by
        rw [U.edgeInner_streamOp κ (grad u) (constField a)]
    _ = -U.edgeInner (U.streamOp κ (constField a)) (grad u) := by
        rw [U.edgeInner_comm]
    _ = 0 := by rw [hκ u hu, neg_zero]

/-- **the minimiser in a free direction**, for a coefficient field constant in each
direction: given `∇^*κ_U q = 0`, the coarse-grained form at the pure flux datum `q` is
`⟨q, σ^{-1} q⟩_U`. This is the manuscript's `σ_{R,*}^{-1}(U) e_j = ν^{-1} e_j`, with the
only remaining input the vanishing divergence of the stream of the constant field. -/
theorem coarseForm_pure_flux_eq_of_const {σ : Site d → Fin d → ℝ} (hσpos : ∀ x i, 0 < σ x i)
    {s : Fin d → ℝ} (hσ : ∀ x i, σ x i = s i) (κ : Site d → Fin d → Fin d → ℝ)
    (q : Fin d → ℝ)
    (hκ : ∀ u ∈ U.zeroBoundary,
      U.edgeInner (U.streamOp κ (constField (fun i => q i * (s i)⁻¹))) (grad u) = 0) :
    U.coarseForm σ κ 0 q
      = U.edgeInner (constField q) (mulHom (fun x i => (σ x i)⁻¹) (constField q)) := by
  have hc : ∀ x i, (fun x i => (σ x i)⁻¹) x i = (s i)⁻¹ := fun x i => by
    show (σ x i)⁻¹ = (s i)⁻¹
    rw [hσ]
  exact U.coarseForm_pure_flux_eq hσpos κ q
    (fun _ hG => U.edgeInner_constField_mulHom_solZero hc q hG)
    (fun _ hF => U.edgeInner_constField_mulHom_streamOp hc q κ hκ hF)

/-- **the stream form of a cell on a constant field and a gradient**: the constant field is
the gradient of a linear function, so the plaquette expansion of `(divform)` applies, and the
corner differences of that function are read off from the entries of the constant. This is
the shape in which the free-direction hypothesis `∇^*κ_U q = 0` has to be checked. -/
theorem streamForm_constField_grad (κ : Site d → Fin d → Fin d → ℝ) (a : Fin d → ℝ)
    (u : Site d → ℝ) :
    U.streamForm κ (constField a) (grad u)
      = (∑ p ∈ U.plaquettes, U.plaquetteWeight p.1 p.2.1 p.2.2 * κ p.1 p.2.1 p.2.2 *
          ((a p.2.1 - a p.2.2) * (u (p.1 + unit p.2.1 + unit p.2.2) - u p.1)
            - (a p.2.1 + a p.2.2) * (u (p.1 + unit p.2.1) - u (p.1 + unit p.2.2))) / 2)
        / U.volume := by
  rw [constField_eq_grad a, U.streamForm_grad]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  have h1 : (∑ i, a i * (((p.1 + unit p.2.1) i : ℤ) : ℝ))
      = (∑ i, a i * ((p.1 i : ℤ) : ℝ)) + a p.2.1 := linForm_add_unit a p.1 p.2.1
  have h2 : (∑ i, a i * (((p.1 + unit p.2.2) i : ℤ) : ℝ))
      = (∑ i, a i * ((p.1 i : ℤ) : ℝ)) + a p.2.2 := linForm_add_unit a p.1 p.2.2
  have h3 : (∑ i, a i * (((p.1 + unit p.2.1 + unit p.2.2) i : ℤ) : ℝ))
      = (∑ i, a i * ((p.1 i : ℤ) : ℝ)) + a p.2.1 + a p.2.2 := by
    rw [linForm_add_unit a (p.1 + unit p.2.1) p.2.2, h1]
  rw [h1, h2, h3]
  ring

/-! ### The stream of a constant field, edge by edge -/
/-- a sum over the plaquettes against an indicator pinning the base point and the first
direction collapses to a sum over the second direction. -/
theorem sum_plaquettes_pin_fst {M : Type*} [AddCommMonoid M]
    (β : Fin d → Site d) (i : Fin d) (H : Fin d → M) :
    ∑ p ∈ U.plaquettes, (if p.1 = β p.2.2 ∧ p.2.1 = i then H p.2.2 else 0)
      = ∑ l ∈ Finset.univ.filter (fun l => (β l, i, l) ∈ U.plaquettes), H l := by
  classical
  rw [← Finset.sum_filter]
  have hset : U.plaquettes.filter (fun p => p.1 = β p.2.2 ∧ p.2.1 = i)
      = (Finset.univ.filter (fun l => (β l, i, l) ∈ U.plaquettes)).image
          (fun l => (β l, i, l)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hmem, h1, h2⟩
      refine ⟨p.2.2, ?_, ?_⟩
      · rwa [← h1, ← h2]
      · obtain ⟨a, b, c⟩ := p
        simp_all
    · rintro ⟨l, hl, rfl⟩
      exact ⟨hl, rfl, rfl⟩
  rw [hset, Finset.sum_image (fun l _ l' _ h => congrArg (fun q => q.2.2) h)]

/-- the same, pinning the second direction. -/
theorem sum_plaquettes_pin_snd {M : Type*} [AddCommMonoid M]
    (β : Fin d → Site d) (i : Fin d) (H : Fin d → M) :
    ∑ p ∈ U.plaquettes, (if p.1 = β p.2.1 ∧ p.2.2 = i then H p.2.1 else 0)
      = ∑ k ∈ Finset.univ.filter (fun k => (β k, k, i) ∈ U.plaquettes), H k := by
  classical
  rw [← Finset.sum_filter]
  have hset : U.plaquettes.filter (fun p => p.1 = β p.2.1 ∧ p.2.2 = i)
      = (Finset.univ.filter (fun k => (β k, k, i) ∈ U.plaquettes)).image
          (fun k => (β k, k, i)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hmem, h1, h2⟩
      refine ⟨p.2.1, ?_, ?_⟩
      · rwa [← h1, ← h2]
      · obtain ⟨a, b, c⟩ := p
        simp_all
    · rintro ⟨k, hk, rfl⟩
      exact ⟨hk, rfl, rfl⟩
  rw [hset, Finset.sum_image (fun k _ k' _ h => congrArg (fun q => q.2.1) h)]

/-- The stream at an edge is the sum over the plaquettes incident to that edge. -/
theorem streamNum_eq_sum (κ : Site d → Fin d → Fin d → ℝ)
    (Q : Site d → Fin d → ℝ) (x : Site d) (i : Fin d) :
    U.streamNum κ Q (x, i)
      = (∑ l ∈ Finset.univ.filter (fun l => (x, i, l) ∈ U.plaquettes),
            U.plaquetteWeight x i l * κ x i l * faceB Q x i l / 2)
        + (∑ l ∈ Finset.univ.filter (fun l => (x - unit l, i, l) ∈ U.plaquettes),
            U.plaquetteWeight (x - unit l) i l * κ (x - unit l) i l * faceB Q (x - unit l) i l / 2)
        - (∑ k ∈ Finset.univ.filter (fun k => (x, k, i) ∈ U.plaquettes),
            U.plaquetteWeight x k i * κ x k i * faceA Q x k i / 2)
        - (∑ k ∈ Finset.univ.filter (fun k => (x - unit k, k, i) ∈ U.plaquettes),
            U.plaquetteWeight (x - unit k) k i * κ (x - unit k) k i * faceA Q (x - unit k) k i / 2) := by
  classical
  rw [streamNum]
  have key : ∀ p ∈ U.plaquettes,
      U.plaquetteWeight p.1 p.2.1 p.2.2 * κ p.1 p.2.1 p.2.2 *
        ((if (x, i) = (p.1, p.2.1) then faceB Q p.1 p.2.1 p.2.2 / 2 else 0)
          + (if (x, i) = (p.1 + unit p.2.2, p.2.1) then
              faceB Q p.1 p.2.1 p.2.2 / 2 else 0)
          - (if (x, i) = (p.1, p.2.2) then faceA Q p.1 p.2.1 p.2.2 / 2 else 0)
          - (if (x, i) = (p.1 + unit p.2.1, p.2.2) then
              faceA Q p.1 p.2.1 p.2.2 / 2 else 0))
      = (if p.1 = x ∧ p.2.1 = i then
            U.plaquetteWeight x i p.2.2 * κ x i p.2.2 * faceB Q x i p.2.2 / 2 else 0)
        + (if p.1 = x - unit p.2.2 ∧ p.2.1 = i then
            U.plaquetteWeight (x - unit p.2.2) i p.2.2 * κ (x - unit p.2.2) i p.2.2 * faceB Q (x - unit p.2.2) i p.2.2 / 2 else 0)
        - (if p.1 = x ∧ p.2.2 = i then
            U.plaquetteWeight x p.2.1 i * κ x p.2.1 i * faceA Q x p.2.1 i / 2 else 0)
        - (if p.1 = x - unit p.2.1 ∧ p.2.2 = i then
            U.plaquetteWeight (x - unit p.2.1) p.2.1 i * κ (x - unit p.2.1) p.2.1 i * faceA Q (x - unit p.2.1) p.2.1 i / 2 else 0) := by
    intro p _
    have e1 : U.plaquetteWeight p.1 p.2.1 p.2.2 * κ p.1 p.2.1 p.2.2 *
        (if (x, i) = (p.1, p.2.1) then faceB Q p.1 p.2.1 p.2.2 / 2 else 0)
        = if p.1 = x ∧ p.2.1 = i then
            U.plaquetteWeight x i p.2.2 * κ x i p.2.2 * faceB Q x i p.2.2 / 2 else 0 := by
      by_cases hc : p.1 = x ∧ p.2.1 = i
      · rw [if_pos hc, if_pos (Prod.ext hc.1.symm hc.2.symm), hc.1, hc.2]
        ring
      · rw [if_neg hc, if_neg (fun h => hc ⟨(Prod.mk.injEq _ _ _ _ ▸ h).1.symm,
          (Prod.mk.injEq _ _ _ _ ▸ h).2.symm⟩), mul_zero]
    have e2 : U.plaquetteWeight p.1 p.2.1 p.2.2 * κ p.1 p.2.1 p.2.2 *
        (if (x, i) = (p.1 + unit p.2.2, p.2.1) then faceB Q p.1 p.2.1 p.2.2 / 2 else 0)
        = if p.1 = x - unit p.2.2 ∧ p.2.1 = i then
            U.plaquetteWeight (x - unit p.2.2) i p.2.2 * κ (x - unit p.2.2) i p.2.2 * faceB Q (x - unit p.2.2) i p.2.2 / 2 else 0 := by
      by_cases hc : p.1 = x - unit p.2.2 ∧ p.2.1 = i
      · have hx : x = p.1 + unit p.2.2 := by rw [hc.1]; abel
        rw [if_pos hc, if_pos (Prod.ext hx hc.2.symm), ← hc.1, hc.2]
        ring
      · refine (if_neg hc) ▸ ?_
        rw [if_neg (fun h => hc ⟨by
          have h1 := (Prod.mk.injEq _ _ _ _ ▸ h).1
          rw [h1]; abel, (Prod.mk.injEq _ _ _ _ ▸ h).2.symm⟩), mul_zero]
    have e3 : U.plaquetteWeight p.1 p.2.1 p.2.2 * κ p.1 p.2.1 p.2.2 *
        (if (x, i) = (p.1, p.2.2) then faceA Q p.1 p.2.1 p.2.2 / 2 else 0)
        = if p.1 = x ∧ p.2.2 = i then
            U.plaquetteWeight x p.2.1 i * κ x p.2.1 i * faceA Q x p.2.1 i / 2 else 0 := by
      by_cases hc : p.1 = x ∧ p.2.2 = i
      · rw [if_pos hc, if_pos (Prod.ext hc.1.symm hc.2.symm), hc.1, hc.2]
        ring
      · rw [if_neg hc, if_neg (fun h => hc ⟨(Prod.mk.injEq _ _ _ _ ▸ h).1.symm,
          (Prod.mk.injEq _ _ _ _ ▸ h).2.symm⟩), mul_zero]
    have e4 : U.plaquetteWeight p.1 p.2.1 p.2.2 * κ p.1 p.2.1 p.2.2 *
        (if (x, i) = (p.1 + unit p.2.1, p.2.2) then faceA Q p.1 p.2.1 p.2.2 / 2 else 0)
        = if p.1 = x - unit p.2.1 ∧ p.2.2 = i then
            U.plaquetteWeight (x - unit p.2.1) p.2.1 i * κ (x - unit p.2.1) p.2.1 i * faceA Q (x - unit p.2.1) p.2.1 i / 2 else 0 := by
      by_cases hc : p.1 = x - unit p.2.1 ∧ p.2.2 = i
      · have hx : x = p.1 + unit p.2.1 := by rw [hc.1]; abel
        rw [if_pos hc, if_pos (Prod.ext hx hc.2.symm), ← hc.1, hc.2]
        ring
      · refine (if_neg hc) ▸ ?_
        rw [if_neg (fun h => hc ⟨by
          have h1 := (Prod.mk.injEq _ _ _ _ ▸ h).1
          rw [h1]; abel, (Prod.mk.injEq _ _ _ _ ▸ h).2.symm⟩), mul_zero]
    rw [mul_sub, mul_sub, mul_add, e1, e2, e3, e4]
  refine (Finset.sum_congr rfl key).trans ?_
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, U.sum_plaquettes_pin_fst (fun _ => x) i
      (fun l => U.plaquetteWeight x i l * κ x i l * faceB Q x i l / 2),
    U.sum_plaquettes_pin_fst (fun l => x - unit l) i
      (fun l => U.plaquetteWeight (x - unit l) i l * κ (x - unit l) i l * faceB Q (x - unit l) i l / 2),
    U.sum_plaquettes_pin_snd (fun _ => x) i
      (fun k => U.plaquetteWeight x k i * κ x k i * faceA Q x k i / 2),
    U.sum_plaquettes_pin_snd (fun k => x - unit k) i
      (fun k => U.plaquetteWeight (x - unit k) k i * κ (x - unit k) k i * faceA Q (x - unit k) k i / 2)]

theorem streamNum_constField (κ : Site d → Fin d → Fin d → ℝ)
    (a : Fin d → ℝ) (x : Site d) (i : Fin d) :
    U.streamNum κ (constField a) (x, i)
      = (∑ l ∈ Finset.univ.filter (fun l => (x, i, l) ∈ U.plaquettes),
            U.plaquetteWeight x i l * κ x i l * a l / 2)
        + (∑ l ∈ Finset.univ.filter (fun l => (x - unit l, i, l) ∈ U.plaquettes),
            U.plaquetteWeight (x - unit l) i l * κ (x - unit l) i l * a l / 2)
        - (∑ k ∈ Finset.univ.filter (fun k => (x, k, i) ∈ U.plaquettes),
            U.plaquetteWeight x k i * κ x k i * a k / 2)
        - (∑ k ∈ Finset.univ.filter (fun k => (x - unit k, k, i) ∈ U.plaquettes),
            U.plaquetteWeight (x - unit k) k i * κ (x - unit k) k i * a k / 2) := by
  simpa only [faceA_constField, faceB_constField] using
    U.streamNum_eq_sum κ (constField a) x i

/-- the plaquette weight of `(y,k,l)` is a product over the directions other than `k` and
`l`, so it does not see the `k`-th or `l`-th coordinate of `y`. -/
theorem plaquetteWeight_congr {y y' : Site d} {k l : Fin d}
    (h : ∀ j, j ≠ k → j ≠ l → y j = y' j) :
    U.plaquetteWeight y k l = U.plaquetteWeight y' k l := by
  classical
  unfold plaquetteWeight
  refine Finset.prod_congr rfl fun j hj => ?_
  have hj' : ¬(j = k ∨ j = l) := by simpa using hj
  unfold faceWeight
  rw [h j (fun hc => hj' (Or.inl hc)) (fun hc => hj' (Or.inr hc))]

/-- shifting the base point back along one of the plaquette's own directions does not change
its weight. -/
theorem plaquetteWeight_sub_unit (y : Site d) {i k l : Fin d} (hi : i = k ∨ i = l) :
    U.plaquetteWeight (y - unit i) k l = U.plaquetteWeight y k l := by
  refine U.plaquetteWeight_congr fun j hjk hjl => ?_
  have hji : j ≠ i := by rcases hi with h | h <;> rw [h] <;> assumption
  show y j - unit i j = y j
  rw [unit_of_ne hji, sub_zero]

/-- **near an interior vertex every plaquette lies in the cell**: a base point within one
step back of an interior vertex in each coordinate carries a plaquette of the cell. -/
theorem mem_plaquettes_of_interior {x : Site d} (hx : x ∈ U.interior) {k l : Fin d}
    (hkl : k < l) {y : Site d} (hy : ∀ j, x j - 1 ≤ y j ∧ y j ≤ x j) :
    (y, k, l) ∈ U.plaquettes := by
  rw [mem_interior] at hx
  have hz : ∀ z : Site d, (∀ j, y j ≤ z j ∧ z j ≤ y j + 1) → z ∈ U.vertices := by
    intro z hzy
    rw [mem_vertices]
    intro j
    exact ⟨le_trans (by linarith [(hx j).1, (hy j).1]) (hzy j).1,
      le_trans (hzy j).2 (by linarith [(hx j).2, (hy j).2])⟩
  have hkl' : k ≠ l := ne_of_lt hkl
  rw [mem_plaquettes]
  refine ⟨hz y fun j => ⟨le_refl _, by linarith⟩, hkl, hz _ fun j => ?_, hz _ fun j => ?_,
    hz _ fun j => ?_⟩
  · rcases eq_or_ne j k with rfl | hjk
    · show y j ≤ y j + unit j j ∧ y j + unit j j ≤ y j + 1
      rw [unit_self]
      constructor <;> linarith
    · show y j ≤ y j + unit k j ∧ y j + unit k j ≤ y j + 1
      rw [unit_of_ne hjk]
      constructor <;> linarith
  · rcases eq_or_ne j l with rfl | hjl
    · show y j ≤ y j + unit j j ∧ y j + unit j j ≤ y j + 1
      rw [unit_self]
      constructor <;> linarith
    · show y j ≤ y j + unit l j ∧ y j + unit l j ≤ y j + 1
      rw [unit_of_ne hjl]
      constructor <;> linarith
  · show y j ≤ y j + unit k j + unit l j ∧ y j + unit k j + unit l j ≤ y j + 1
    rcases eq_or_ne j k with rfl | hjk
    · rw [unit_self, unit_of_ne hkl', add_zero]
      constructor <;> linarith
    · rw [unit_of_ne hjk]
      rcases eq_or_ne j l with rfl | hjl
      · rw [unit_self]
        constructor <;> linarith
      · rw [unit_of_ne hjl]
        constructor <;> linarith

/-! ### The stream of a constant field along its own direction -/

/-- near an interior vertex the plaquettes whose first direction is `i` and whose base point
stays within one step back are indexed exactly by the directions above `i`. -/
theorem filter_plaquettes_fst {x : Site d} (hx : x ∈ U.interior) (i : Fin d)
    (β : Fin d → Site d) (hβ : ∀ l, i < l → ∀ j, x j - 1 ≤ β l j ∧ β l j ≤ x j) :
    Finset.univ.filter (fun l => (β l, i, l) ∈ U.plaquettes)
      = Finset.univ.filter (fun l => i < l) := by
  ext l
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => (U.mem_plaquettes.1 h).2.1,
    fun h => U.mem_plaquettes_of_interior hx h (hβ l h)⟩

/-- the same for the plaquettes whose second direction is `i`. -/
theorem filter_plaquettes_snd {x : Site d} (hx : x ∈ U.interior) (i : Fin d)
    (β : Fin d → Site d) (hβ : ∀ k, k < i → ∀ j, x j - 1 ≤ β k j ∧ β k j ≤ x j) :
    Finset.univ.filter (fun k => (β k, k, i) ∈ U.plaquettes)
      = Finset.univ.filter (fun k => k < i) := by
  ext k
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun h => (U.mem_plaquettes.1 h).2.1,
    fun h => U.mem_plaquettes_of_interior hx h (hβ k h)⟩

/-- On either edge in direction `i` incident to an interior vertex, the
finite-cell stream coincides with the full-lattice stream. -/
theorem streamOp_eq_streamFull_of_interior {x y : Site d} (hx : x ∈ U.interior)
    (i : Fin d) (hy : y = x ∨ y = x - unit i)
    (κ : Site d → Fin d → Fin d → ℝ)
    (hκ : ∀ z k l, κ z k l = -κ z l k)
    (Q : Site d → Fin d → ℝ) :
    U.streamOp κ Q y i = streamFull κ Q y i := by
  classical
  have hyb : ∀ j, x j - 1 ≤ y j ∧ y j ≤ x j := by
    rcases hy with rfl | rfl
    · intro j; omega
    · exact bounds_of_sub x (unit i) (unit_bounds i)
  have hsub : ∀ l, l ≠ i → ∀ j, x j - 1 ≤ (y - unit l) j ∧ (y - unit l) j ≤ x j := by
    intro l hl
    rcases hy with rfl | rfl
    · exact bounds_of_sub y (unit l) (unit_bounds l)
    · rw [sub_sub]
      exact bounds_of_sub x _ (unit_add_unit_bounds hl.symm)
  have hw : U.edgeWeight y i = 1 := by
    rcases hy with rfl | rfl
    · exact U.edgeWeight_interior hx i
    · exact U.edgeWeight_sub_unit hx i
  have hpw : ∀ k l, U.plaquetteWeight x k l = 1 := by
    intro k l
    unfold plaquetteWeight
    exact Finset.prod_eq_one fun j _ => U.faceWeight_interior hx j
  have hpy : ∀ l, U.plaquetteWeight y i l = 1 ∧ U.plaquetteWeight y l i = 1 := by
    intro l
    rcases hy with rfl | rfl
    · exact ⟨hpw _ _, hpw _ _⟩
    · rw [U.plaquetteWeight_sub_unit x (Or.inl rfl),
        U.plaquetteWeight_sub_unit x (Or.inr rfl)]
      exact ⟨hpw _ _, hpw _ _⟩
  rw [streamOp, hw, div_one, U.streamNum_eq_sum,
    U.filter_plaquettes_fst hx i (fun _ => y) (fun _ _ => hyb),
    U.filter_plaquettes_fst hx i (fun l => y - unit l) (fun l hl => hsub l (ne_of_gt hl)),
    U.filter_plaquettes_snd hx i (fun _ => y) (fun _ _ => hyb),
    U.filter_plaquettes_snd hx i (fun l => y - unit l) (fun l hl => hsub l (ne_of_lt hl))]
  simp only [U.plaquetteWeight_sub_unit y (Or.inr rfl),
    U.plaquetteWeight_sub_unit y (Or.inl rfl), (hpy _).1, (hpy _).2, one_mul]
  rw [Finset.sum_filter, Finset.sum_filter, Finset.sum_filter, Finset.sum_filter,
    streamFull, Finset.sum_div]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  rcases lt_trichotomy i j with hlt | heq | hgt
  · simp only [hlt, if_true, not_lt_of_gt hlt, if_false, sub_zero, faceB]
    ring
  · subst j
    have h0 : ∀ z, κ z i i = 0 := fun z => by linarith [hκ z i i]
    simp [h0]
  · simp only [hgt, if_true, not_lt_of_gt hgt, if_false, zero_add, faceA]
    rw [hκ y j i, hκ (y - unit j) j i]
    ring

/-- The finite-cell divergence form agrees with the drift representation at
every interior vertex. -/
theorem adjDiv_alpha_interior {x : Site d} (hx : x ∈ U.interior)
    (κ : Site d → Fin d → Fin d → ℝ) (hκ : ∀ z i j, κ z i j = -κ z j i)
    (v : Site d → Fin d → ℝ) (hv : ∀ z i, v (z + unit i) i = v z i)
    (hcurl : ∀ z i, (∑ j, (κ z i j - κ (z - unit j) i j)) = -4 * v z i)
    (ν : ℝ) (f : Site d → ℝ) :
    -(1 / 2) * U.adjDiv (ν • grad f + U.streamOp κ (grad f)) x =
      ν / 2 * (∑ i, (f (x + unit i) + f (x - unit i) - 2 * f x)) +
        ∑ i, v x i * (f (x + unit i) - f (x - unit i)) := by
  rw [U.adjDiv_interior hx]
  have h := adjDivFull_alpha κ hκ v hv hcurl ν f x
  rw [adjDivFull] at h
  rw [← h]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [U.streamOp_eq_streamFull_of_interior hx i (Or.inr rfl) κ hκ,
    U.streamOp_eq_streamFull_of_interior hx i (Or.inl rfl) κ hκ]

/-- **the stream of a constant field does not change along the edge's own direction** at an
interior vertex, as soon as the plaquette entries it meets do not. This is the manuscript's
`∇^*κ_R e_j = 0` reduced to a condition on the entries `κ_{ij}`. -/
theorem streamOp_constField_sub_unit {κ : Site d → Fin d → Fin d → ℝ} {a : Fin d → ℝ}
    {x : Site d} (hx : x ∈ U.interior) (i : Fin d)
    (h1 : ∀ (y : Site d) (l : Fin d), a l * κ (y - unit i) i l = a l * κ y i l)
    (h2 : ∀ (y : Site d) (k : Fin d), a k * κ (y - unit i) k i = a k * κ y k i) :
    U.streamOp κ (constField a) (x - unit i) i = U.streamOp κ (constField a) x i := by
  classical
  have hzero : ∀ j : Fin d, (0:ℤ) ≤ (0 : Site d) j ∧ (0 : Site d) j ≤ 1 := fun j => by
    constructor <;> simp
  have hb0 : ∀ (l : Fin d), ∀ j, x j - 1 ≤ x j ∧ x j ≤ x j := fun _ j => ⟨by omega, le_refl _⟩
  have hbi : ∀ (l : Fin d), ∀ j, x j - 1 ≤ (x - unit i) j ∧ (x - unit i) j ≤ x j :=
    fun _ => bounds_of_sub x (unit i) (unit_bounds i)
  have hbl : ∀ l : Fin d, i < l → ∀ j, x j - 1 ≤ (x - unit l) j ∧ (x - unit l) j ≤ x j :=
    fun l _ => bounds_of_sub x (unit l) (unit_bounds l)
  have hbk : ∀ k : Fin d, k < i → ∀ j, x j - 1 ≤ (x - unit k) j ∧ (x - unit k) j ≤ x j :=
    fun k _ => bounds_of_sub x (unit k) (unit_bounds k)
  have hbil : ∀ l : Fin d, i < l → ∀ j,
      x j - 1 ≤ (x - unit i - unit l) j ∧ (x - unit i - unit l) j ≤ x j := by
    intro l hl j
    rw [sub_sub]
    exact bounds_of_sub x _ (unit_add_unit_bounds (ne_of_lt hl)) j
  have hbki : ∀ k : Fin d, k < i → ∀ j,
      x j - 1 ≤ (x - unit i - unit k) j ∧ (x - unit i - unit k) j ≤ x j := by
    intro k hk j
    rw [sub_sub]
    exact bounds_of_sub x _ (unit_add_unit_bounds (Ne.symm (ne_of_lt hk))) j
  rw [streamOp, streamOp, U.edgeWeight_sub_unit hx i, U.edgeWeight_interior hx i,
    U.streamNum_constField, U.streamNum_constField,
    U.filter_plaquettes_fst hx i (fun _ => x - unit i) (fun l _ => hbi l),
    U.filter_plaquettes_fst hx i (fun l => x - unit i - unit l) hbil,
    U.filter_plaquettes_snd hx i (fun _ => x - unit i) (fun k _ => hbi k),
    U.filter_plaquettes_snd hx i (fun k => x - unit i - unit k) hbki,
    U.filter_plaquettes_fst hx i (fun _ => x) (fun l _ => hb0 l),
    U.filter_plaquettes_fst hx i (fun l => x - unit l) hbl,
    U.filter_plaquettes_snd hx i (fun _ => x) (fun k _ => hb0 k),
    U.filter_plaquettes_snd hx i (fun k => x - unit k) hbk]
  have e1 : (∑ l ∈ Finset.univ.filter (fun l => i < l),
        U.plaquetteWeight (x - unit i) i l * κ (x - unit i) i l * a l / 2)
      = ∑ l ∈ Finset.univ.filter (fun l => i < l),
        U.plaquetteWeight x i l * κ x i l * a l / 2 :=
    Finset.sum_congr rfl fun l _ => by
      rw [U.plaquetteWeight_sub_unit x (Or.inl rfl)]
      linear_combination (U.plaquetteWeight x i l / 2) * h1 x l
  have e2 : (∑ l ∈ Finset.univ.filter (fun l => i < l),
        U.plaquetteWeight (x - unit i - unit l) i l * κ (x - unit i - unit l) i l * a l / 2)
      = ∑ l ∈ Finset.univ.filter (fun l => i < l),
        U.plaquetteWeight (x - unit l) i l * κ (x - unit l) i l * a l / 2 :=
    Finset.sum_congr rfl fun l _ => by
      rw [show x - unit i - unit l = (x - unit l) - unit i by abel,
        U.plaquetteWeight_sub_unit (x - unit l) (Or.inl rfl)]
      linear_combination (U.plaquetteWeight (x - unit l) i l / 2) * h1 (x - unit l) l
  have e3 : (∑ k ∈ Finset.univ.filter (fun k => k < i),
        U.plaquetteWeight (x - unit i) k i * κ (x - unit i) k i * a k / 2)
      = ∑ k ∈ Finset.univ.filter (fun k => k < i),
        U.plaquetteWeight x k i * κ x k i * a k / 2 :=
    Finset.sum_congr rfl fun k _ => by
      rw [U.plaquetteWeight_sub_unit x (Or.inr rfl)]
      linear_combination (U.plaquetteWeight x k i / 2) * h2 x k
  have e4 : (∑ k ∈ Finset.univ.filter (fun k => k < i),
        U.plaquetteWeight (x - unit i - unit k) k i * κ (x - unit i - unit k) k i * a k / 2)
      = ∑ k ∈ Finset.univ.filter (fun k => k < i),
        U.plaquetteWeight (x - unit k) k i * κ (x - unit k) k i * a k / 2 :=
    Finset.sum_congr rfl fun k _ => by
      rw [show x - unit i - unit k = (x - unit k) - unit i by abel,
        U.plaquetteWeight_sub_unit (x - unit k) (Or.inr rfl)]
      linear_combination (U.plaquetteWeight (x - unit k) k i / 2) * h2 (x - unit k) k
  rw [e1, e2, e3, e4]

/-! ### Fields constant along their own direction -/

/-- the converse of `adjDiv_eq_zero_of_forall_zeroBoundary`: a field whose divergence
vanishes in the interior is orthogonal to the gradients of the zero-boundary potentials,
because those potentials are supported there. -/
theorem edgeInner_grad_eq_zero_of_adjDiv_interior {G : Site d → Fin d → ℝ}
    (h : ∀ x ∈ U.interior, U.adjDiv G x = 0) {u : Site d → ℝ} (hu : u ∈ U.zeroBoundary) :
    U.edgeInner G (grad u) = 0 := by
  classical
  rw [U.edgeInner_comm, U.edgeInner_grad, Box.inner]
  have hzero : ∀ x ∈ U.vertices, U.vertexWeight x * u x * U.adjDiv G x = 0 := by
    intro x _
    by_cases hx : x ∈ U.interior
    · rw [h x hx, mul_zero]
    · rw [hu x hx, mul_zero, zero_mul]
  rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero, zero_div]

/-- **a field constant along its own direction has vanishing divergence in the interior**.
The weight `w_U(x,i)` is a product over the directions other than `i`, so it does not see
the `i`-th coordinate of `x`; at an interior vertex the two terms of `∇^*` therefore cancel
term by term. -/
theorem adjDiv_eq_zero_of_const_along {G : Site d → Fin d → ℝ}
    (hG : ∀ x ∈ U.interior, ∀ i, G (x - unit i) i = G x i) {x : Site d}
    (hx : x ∈ U.interior) : U.adjDiv G x = 0 := by
  rw [U.adjDiv_interior hx]
  exact Finset.sum_eq_zero fun i _ => by rw [hG x hx i, sub_self]

/-- hence such a field is orthogonal to the gradients of the zero-boundary potentials: the
form in which the free-direction computation needs `∇^*κ_R e_j = 0`. -/
theorem edgeInner_grad_eq_zero_of_const_along {G : Site d → Fin d → ℝ}
    (hG : ∀ x ∈ U.interior, ∀ i, G (x - unit i) i = G x i) {u : Site d → ℝ}
    (hu : u ∈ U.zeroBoundary) :
    U.edgeInner G (grad u) = 0 :=
  U.edgeInner_grad_eq_zero_of_adjDiv_interior
    (fun _ hx => U.adjDiv_eq_zero_of_const_along hG hx) hu

/-- **the free-direction hypothesis for a stream**: if the plaquette entries that the edge
`(x,i)` meets do not change along `i` wherever `a` is nonzero, the stream of the constant
field `a` is orthogonal to the gradients of the zero-boundary potentials. This is the
manuscript's `∇^*κ_R e_j = 0`, reduced to a condition on the entries of `κ`. -/
theorem edgeInner_grad_streamOp_constField_eq_zero {κ : Site d → Fin d → Fin d → ℝ}
    {a : Fin d → ℝ}
    (h1 : ∀ (y : Site d) (i l : Fin d), a l * κ (y - unit i) i l = a l * κ y i l)
    (h2 : ∀ (y : Site d) (i k : Fin d), a k * κ (y - unit i) k i = a k * κ y k i)
    {u : Site d → ℝ} (hu : u ∈ U.zeroBoundary) :
    U.edgeInner (U.streamOp κ (constField a)) (grad u) = 0 :=
  U.edgeInner_grad_eq_zero_of_const_along
    (fun _ hx i => U.streamOp_constField_sub_unit hx i (fun y l => h1 y i l)
      (fun y k => h2 y i k)) hu

/-- **the minimiser in a free direction, in full**: for a coefficient field constant in each
direction and a plaquette field whose entries do not change along the directions they are
paired with, the coarse-grained form at the pure flux datum `q` is `⟨q, σ^{-1} q⟩_U`. This is
the manuscript's `σ_{R,*}^{-1}(U) e_j = ν^{-1} e_j`: both Euler equations are now discharged
from the structure of the problem, the flux one because a constant field is a gradient, the
potential one because the stream of a constant field does not change along the edge's own
direction. -/
theorem coarseForm_pure_flux_eq_of_stream {σ : Site d → Fin d → ℝ} (hσpos : ∀ x i, 0 < σ x i)
    {s : Fin d → ℝ} (hσ : ∀ x i, σ x i = s i) (κ : Site d → Fin d → Fin d → ℝ)
    (q : Fin d → ℝ)
    (h1 : ∀ (y : Site d) (i l : Fin d),
      q l * (s l)⁻¹ * κ (y - unit i) i l = q l * (s l)⁻¹ * κ y i l)
    (h2 : ∀ (y : Site d) (i k : Fin d),
      q k * (s k)⁻¹ * κ (y - unit i) k i = q k * (s k)⁻¹ * κ y k i) :
    U.coarseForm σ κ 0 q
      = U.edgeInner (constField q) (mulHom (fun x i => (σ x i)⁻¹) (constField q)) :=
  U.coarseForm_pure_flux_eq_of_const hσpos hσ κ q
    (fun _ hu => U.edgeInner_grad_streamOp_constField_eq_zero h1 h2 hu)

end Box

end OrientedLines.Discrete
