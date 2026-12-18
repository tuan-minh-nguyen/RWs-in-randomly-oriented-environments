module

public import OrientedLines.Discrete.MoserIdentity

/-!
# The joined Markov generator

Step 1 of Proposition 5.1 builds the generator the Moser iteration runs on. The cell carries
a symmetric gradient form and the antisymmetric matrix `K` of the stream operator. Two copies
of the cell are taken, with the second carrying `-K`, and their boundaries are identified; the
manuscript's display for the resulting vertex matrix is

`[[K_II, 0, K_IB], [0, -K_II, -K_IB], [K_BI, -K_BI, 0]]`,

whose bottom-right block vanishes because the two boundary blocks cancel.

This module carries out that construction for an abstract cell `I ⊕ B` — an interior `I` and a
boundary `B` — and proves what the manuscript asserts about it. The joined antisymmetric part
is skew-symmetric, and it annihilates constants: on an interior copy because the part of the
cell does, and on the identified boundary by the cancellation between the two copies, with no
condition at all on the boundary rows of `K`. The joined rates are nonnegative as soon as `K`
is dominated by the symmetric part, which is the manuscript's `|φ_i| ≤ 1`. Finally, splitting
the weighted rates into a symmetric and an antisymmetric part with vanishing row sums is by
itself enough for the stationarity `∑_x m(x)c(x,y) = m(y)∑_x c(y,x)` and for the identification
`m(x)c(x,y) + m(y)c(y,x) = w(e)` of the symmetric form, so both hold here; and they hold for
the perturbing rates too, which carry no symmetric part and whose individual values may have
either sign.

The vertex weights are those of the cell on each interior copy and twice those of the cell on
the identified boundary, as the manuscript sets them; the boundary-to-boundary weights of the
symmetric part are doubled for the same reason.

## Main results

* `OrientedLines.isStationaryRate_of_split`: stationarity from such a splitting.
* `OrientedLines.sum_joinSkew`: the joined antisymmetric part annihilates constants.
* `OrientedLines.joinSymm_add_joinSkew_nonneg`: the joined rates are nonnegative.
* `OrientedLines.isStationaryRate_joinedRate`, `OrientedLines.weight_joinedRate`: the two
  identities of Step 1.
* `OrientedLines.dirichletPsi_le_joined`: the absorption step of Step 2, carried by this
  construction.
-/

@[expose] public section

open Finset

namespace OrientedLines

/-! ### A generator from a symmetric and an antisymmetric part -/

variable {V : Type*} [Fintype V]

/-- **stationarity from a decomposition**: if the weighted rates split into a symmetric part
and an antisymmetric one whose rows sum to zero, the weights are stationary. -/
theorem isStationaryRate_of_split {m : V → ℝ} {c A K : V → V → ℝ}
    (hsplit : ∀ x y, m x * c x y = A x y + K x y) (hA : ∀ x y, A x y = A y x)
    (hK : ∀ x y, K x y = -K y x) (hrow : ∀ x, ∑ y, K x y = 0) :
    IsStationaryRate m c := by
  intro y
  have hleft : ∑ x, m x * c x y = (∑ x, A y x) + ∑ x, K x y := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => by rw [hsplit x y, hA x y]
  have hzero : ∑ x, K x y = 0 := by
    have : ∑ x, K x y = -∑ x, K y x := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun x _ => hK x y
    rw [this, hrow y, neg_zero]
  have hright : m y * ∑ x, c y x = ∑ x, A y x := by
    rw [Finset.mul_sum]
    have : ∑ x, m y * c y x = (∑ x, A y x) + ∑ x, K y x := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun x _ => hsplit y x
    rw [this, hrow y, add_zero]
  rw [hleft, hzero, hright, add_zero]

/-- the symmetric edge weight of such a generator is twice its symmetric part. -/
theorem weight_of_split {W : Type*} {m : W → ℝ} {c A K : W → W → ℝ}
    (hsplit : ∀ x y, m x * c x y = A x y + K x y) (hA : ∀ x y, A x y = A y x)
    (hK : ∀ x y, K x y = -K y x) (x y : W) :
    m x * c x y + m y * c y x = 2 * A x y := by
  rw [hsplit x y, hsplit y x, hA y x, hK y x]
  ring

/-! ### Doubling a cell along its boundary -/

variable {I B : Type*}

/-- the sign of a copy of the interior. -/
def copySign (σ : Bool) : ℝ := if σ then 1 else -1

theorem copySign_mul_self (σ : Bool) : copySign σ * copySign σ = 1 := by
  cases σ <;> norm_num [copySign]

theorem abs_copySign (σ : Bool) : |copySign σ| = 1 := by
  cases σ <;> norm_num [copySign]

/-- the vertex weights of the joined cell: those of the cell on each interior copy, doubled on
the identified boundary. -/
def joinWeight (m : I ⊕ B → ℝ) : (I × Bool) ⊕ B → ℝ
  | .inl (x, _) => m (.inl x)
  | .inr b => 2 * m (.inr b)

/-- the symmetric part on the joined cell: the symmetric part of the cell on each copy, with
the boundary-to-boundary weights doubled by the identification. -/
def joinSymm (A : I ⊕ B → I ⊕ B → ℝ) : (I × Bool) ⊕ B → (I × Bool) ⊕ B → ℝ
  | .inl (x, σ), .inl (y, τ) => if σ = τ then A (.inl x) (.inl y) else 0
  | .inl (x, _), .inr b => A (.inl x) (.inr b)
  | .inr b, .inl (y, _) => A (.inr b) (.inl y)
  | .inr b, .inr b' => 2 * A (.inr b) (.inr b')

/-- the antisymmetric part on the joined cell: the antisymmetric part of the cell on the first
copy and its negative on the second, with the two boundary blocks cancelling. -/
def joinSkew (K : I ⊕ B → I ⊕ B → ℝ) : (I × Bool) ⊕ B → (I × Bool) ⊕ B → ℝ
  | .inl (x, σ), .inl (y, τ) => if σ = τ then copySign σ * K (.inl x) (.inl y) else 0
  | .inl (x, σ), .inr b => copySign σ * K (.inl x) (.inr b)
  | .inr b, .inl (y, τ) => copySign τ * K (.inr b) (.inl y)
  | .inr _, .inr _ => 0

theorem joinSymm_comm {A : I ⊕ B → I ⊕ B → ℝ} (hA : ∀ u v, A u v = A v u)
    (p q : (I × Bool) ⊕ B) : joinSymm A p q = joinSymm A q p := by
  match p, q with
  | .inl (x, σ), .inl (y, τ) =>
      simp only [joinSymm]
      rcases eq_or_ne σ τ with h | h
      · rw [if_pos h, if_pos h.symm]
        exact hA _ _
      · rw [if_neg h, if_neg (Ne.symm h)]
  | .inl (x, _), .inr b => simpa [joinSymm] using hA _ _
  | .inr b, .inl (y, _) => simpa [joinSymm] using hA _ _
  | .inr b, .inr b' => simp only [joinSymm]; rw [hA]

theorem joinSkew_neg {K : I ⊕ B → I ⊕ B → ℝ} (hK : ∀ u v, K u v = -K v u)
    (p q : (I × Bool) ⊕ B) : joinSkew K p q = -joinSkew K q p := by
  match p, q with
  | .inl (x, σ), .inl (y, τ) =>
      simp only [joinSkew]
      rcases eq_or_ne σ τ with h | h
      · rw [if_pos h, if_pos h.symm, h, hK (.inl x) (.inl y)]
        ring
      · rw [if_neg h, if_neg (Ne.symm h), neg_zero]
  | .inl (x, σ), .inr b =>
      simp only [joinSkew]
      rw [hK (.inl x) (.inr b)]
      ring
  | .inr b, .inl (y, τ) =>
      simp only [joinSkew]
      rw [hK (.inr b) (.inl y)]
      ring
  | .inr b, .inr b' => simp [joinSkew]

theorem add_copySign_mul_nonneg {u v : ℝ} (h : |v| ≤ u) (σ : Bool) :
    0 ≤ u + copySign σ * v := by
  have hv := abs_le.1 h
  cases σ
  · have hs : copySign false = -1 := by norm_num [copySign]
    rw [hs]
    linarith [hv.2]
  · have hs : copySign true = 1 := by norm_num [copySign]
    rw [hs]
    linarith [hv.1]


/-- **the joined rates are nonnegative** when the antisymmetric part of the cell is dominated
by its symmetric part, the manuscript's `|φ_i| ≤ 1`. -/
theorem joinSymm_add_joinSkew_nonneg {A K : I ⊕ B → I ⊕ B → ℝ} (hbd : ∀ u v, |K u v| ≤ A u v)
    (p q : (I × Bool) ⊕ B) : 0 ≤ joinSymm A p q + joinSkew K p q := by
  have hA : ∀ u v, 0 ≤ A u v := fun u v => le_trans (abs_nonneg _) (hbd u v)
  match p, q with
  | .inl (x, σ), .inl (y, τ) =>
      simp only [joinSymm, joinSkew]
      rcases eq_or_ne σ τ with h | h
      · rw [if_pos h, if_pos h]
        exact add_copySign_mul_nonneg (hbd _ _) σ
      · rw [if_neg h, if_neg h, add_zero]
  | .inl (x, σ), .inr b =>
      simp only [joinSymm, joinSkew]
      exact add_copySign_mul_nonneg (hbd _ _) σ
  | .inr b, .inl (y, τ) =>
      simp only [joinSymm, joinSkew]
      exact add_copySign_mul_nonneg (hbd _ _) τ
  | .inr b, .inr b' =>
      simp only [joinSymm, joinSkew, add_zero]
      linarith [hA (.inr b) (.inr b')]


/-- **the size of a joined perturbation**: an antisymmetric part of the cell bounded by `ε`
times the symmetric edge weight gives a joined part bounded by `ε` times the joined one. -/
theorem abs_joinSkew_le {A K : I ⊕ B → I ⊕ B → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hA : ∀ u v, 0 ≤ A u v) (hbd : ∀ u v, |K u v| ≤ ε * (2 * A u v))
    (p q : (I × Bool) ⊕ B) : |joinSkew K p q| ≤ ε * (2 * joinSymm A p q) := by
  match p, q with
  | .inl (x, σ), .inl (y, τ) =>
      simp only [joinSymm, joinSkew]
      rcases eq_or_ne σ τ with h | h
      · rw [if_pos h, if_pos h, abs_mul, abs_copySign, one_mul]
        exact hbd _ _
      · rw [if_neg h, if_neg h, abs_zero, mul_zero, mul_zero]
  | .inl (x, σ), .inr b =>
      simp only [joinSymm, joinSkew]
      rw [abs_mul, abs_copySign, one_mul]
      exact hbd _ _
  | .inr b, .inl (y, τ) =>
      simp only [joinSymm, joinSkew]
      rw [abs_mul, abs_copySign, one_mul]
      exact hbd _ _
  | .inr b, .inr b' =>
      simp only [joinSymm, joinSkew, abs_zero]
      have := hA (.inr b) (.inr b')
      nlinarith

/-! ### The joined generator -/


/-- the jump rates of the joined generator. -/
noncomputable def joinedRate (m : I ⊕ B → ℝ) (A K : I ⊕ B → I ⊕ B → ℝ) :
    (I × Bool) ⊕ B → (I × Bool) ⊕ B → ℝ :=
  fun p q => (joinSymm A p q + joinSkew K p q) / joinWeight m p


theorem joinWeight_mul_joinedRate {m : I ⊕ B → ℝ} (hm : ∀ p, joinWeight m p ≠ 0)
    (A K : I ⊕ B → I ⊕ B → ℝ) (p q : (I × Bool) ⊕ B) :
    joinWeight m p * joinedRate m A K p q = joinSymm A p q + joinSkew K p q := by
  rw [joinedRate, mul_div_cancel₀ _ (hm p)]


/-- **the symmetric edge weight of the joined generator**. -/
theorem weight_joinedRate {m : I ⊕ B → ℝ} (hm : ∀ p, joinWeight m p ≠ 0)
    {A K : I ⊕ B → I ⊕ B → ℝ} (hA : ∀ u v, A u v = A v u) (hK : ∀ u v, K u v = -K v u)
    (p q : (I × Bool) ⊕ B) :
    joinWeight m p * joinedRate m A K p q + joinWeight m q * joinedRate m A K q p
      = 2 * joinSymm A p q :=
  weight_of_split (joinWeight_mul_joinedRate hm A K) (joinSymm_comm hA) (joinSkew_neg hK) p q


/-- the perturbing rates of the manuscript: an antisymmetric part alone. -/
noncomputable def joinedPerturb (m : I ⊕ B → ℝ) (K : I ⊕ B → I ⊕ B → ℝ) :
    (I × Bool) ⊕ B → (I × Bool) ⊕ B → ℝ :=
  fun p q => joinSkew K p q / joinWeight m p


theorem joinWeight_mul_joinedPerturb {m : I ⊕ B → ℝ} (hm : ∀ p, joinWeight m p ≠ 0)
    (K : I ⊕ B → I ⊕ B → ℝ) (p q : (I × Bool) ⊕ B) :
    joinWeight m p * joinedPerturb m K p q = joinSkew K p q := by
  rw [joinedPerturb, mul_div_cancel₀ _ (hm p)]

section Finite

variable [Fintype I] [Fintype B]


/-- **the joined antisymmetric part annihilates constants**: on an interior copy because the
part of the cell does, and on the identified boundary by cancellation between the two copies,
with no condition on the boundary rows of `K`. -/
theorem sum_joinSkew {K : I ⊕ B → I ⊕ B → ℝ} (hrow : ∀ x : I, ∑ z, K (Sum.inl x) z = 0)
    (p : (I × Bool) ⊕ B) : ∑ q, joinSkew K p q = 0 := by
  match p with
  | .inl (x, σ) =>
      have hx := hrow x
      rw [Fintype.sum_sum_type] at hx
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      have h1 : ∀ y : I, ∑ τ : Bool, joinSkew K (.inl (x, σ)) (.inl (y, τ))
          = copySign σ * K (.inl x) (.inl y) := by
        intro y
        rw [Fintype.sum_bool]
        cases σ <;> simp [joinSkew]
      have h2 : ∀ b : B, joinSkew K (.inl (x, σ)) (.inr b)
          = copySign σ * K (.inl x) (.inr b) := fun _ => rfl
      simp only [h1, h2, ← Finset.mul_sum]
      rw [← mul_add, hx, mul_zero]
  | .inr b =>
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      have h1 : ∀ y : I, ∑ τ : Bool, joinSkew K (.inr b) (.inl (y, τ)) = (0:ℝ) := by
        intro y
        rw [Fintype.sum_bool]
        simp [joinSkew, copySign]
      have h2 : ∑ b' : B, joinSkew K (.inr b) (.inr b') = (0:ℝ) :=
        Finset.sum_eq_zero fun _ _ => rfl
      rw [Finset.sum_congr rfl fun y (_ : y ∈ Finset.univ) => h1 y, Finset.sum_const_zero,
        h2, add_zero]


/-- **the joined weights are stationary for the joined rates**. -/
theorem isStationaryRate_joinedRate {m : I ⊕ B → ℝ} (hm : ∀ p, joinWeight m p ≠ 0)
    {A K : I ⊕ B → I ⊕ B → ℝ} (hA : ∀ u v, A u v = A v u) (hK : ∀ u v, K u v = -K v u)
    (hrow : ∀ x : I, ∑ z, K (Sum.inl x) z = 0) :
    IsStationaryRate (joinWeight m) (joinedRate m A K) :=
  isStationaryRate_of_split (joinWeight_mul_joinedRate hm A K) (joinSymm_comm hA)
    (joinSkew_neg hK) (sum_joinSkew hrow)


/-- **the perturbing rates have vanishing weighted column sums**, as the manuscript records,
although their individual values may have either sign. -/
theorem isStationaryRate_joinedPerturb {m : I ⊕ B → ℝ} (hm : ∀ p, joinWeight m p ≠ 0)
    {K : I ⊕ B → I ⊕ B → ℝ} (hK : ∀ u v, K u v = -K v u)
    (hrow : ∀ x : I, ∑ z, K (Sum.inl x) z = 0) :
    IsStationaryRate (joinWeight m) (joinedPerturb m K) := by
  refine isStationaryRate_of_split (A := fun _ _ => (0:ℝ)) ?_ (fun _ _ => rfl)
    (joinSkew_neg hK) (sum_joinSkew hrow)
  intro p q
  rw [joinWeight_mul_joinedPerturb hm K, zero_add]

/-- **the absorption step on the joined cell**: the rates built from a symmetric part `A`, an
antisymmetric part `K` dominated by it, and a perturbing antisymmetric part `K'` of relative
size `ε`, meet every hypothesis of the absorption step, so half of the lower bound for the
Dirichlet form of `Ψ(f)` survives the perturbation. -/
theorem dirichletPsi_le_joined {a : ℝ} (ha : a ≠ 0) {k : ℝ} (hk : 2 ≤ k)
    {m : I ⊕ B → ℝ} (hm : ∀ p, joinWeight m p ≠ 0)
    {A K K' : I ⊕ B → I ⊕ B → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (hA : ∀ u v, A u v = A v u) (hK : ∀ u v, K u v = -K v u) (hK' : ∀ u v, K' u v = -K' v u)
    (hrow : ∀ x : I, ∑ z, K (Sum.inl x) z = 0)
    (hrow' : ∀ x : I, ∑ z, K' (Sum.inl x) z = 0)
    (hbd : ∀ u v, |K u v| ≤ A u v) (hbd' : ∀ u v, |K' u v| ≤ ε * (2 * A u v))
    (hsmall : 32768 * k ^ 4 * ε ≤ 1) (f : (I × Bool) ⊕ B → ℝ) :
    jumpDirichlet (joinWeight m) (joinedRate m A K) (fun p => moserPsi k a (f p))
      ≤ 2048 * k * -∑ p, joinWeight m p * moserPhi' k a (f p)
          * (jumpGenerator (joinedRate m A K) f p
            + jumpGenerator (joinedPerturb m K') f p) := by
  refine dirichletPsi_le_of_small (w := fun p q => 2 * joinSymm A p q) ha hk
    (isStationaryRate_joinedRate hm hA hK hrow)
    (isStationaryRate_joinedPerturb hm hK' hrow') (fun p q => ?_)
    (weight_joinedRate hm hA hK) (fun p q => ?_) hsmall f
  · rw [joinWeight_mul_joinedRate hm]
    exact joinSymm_add_joinSkew_nonneg hbd p q
  · rw [joinWeight_mul_joinedPerturb hm]
    exact abs_joinSkew_le hε (fun u v => le_trans (abs_nonneg _) (hbd u v)) hbd' p q

end Finite

end OrientedLines
