module

public import OrientedLines.Discrete.MoserIdentity

/-!
# The maximum principle for the Dirichlet problem

Proposition `orig` opens by asserting that the forward or adjoint Dirichlet equation with affine
boundary data is solvable: the symmetric Dirichlet form is positive definite *even if some rates
vanish*, so the operator is invertible. The manuscript's reason is a maximum principle followed
along positive-rate edges:

> At an interior maximum equality propagates along every outgoing edge. In an oriented
> direction, at least one of the two rates is positive and remains constant along that
> coordinate line, so we can follow positive-rate edges to the boundary; a free direction has
> both outgoing neighbors.

Both halves are proved here for an abstract finite state space. At a point where the generator
annihilates `f` and `f` is maximal, every term of `∑ y, c(x,y)[f(y) - f(x)]` is nonpositive, so
each one vanishes and equality propagates to every neighbour of positive rate. Iterating along a
chain of such edges carries the maximum to wherever the chain ends, and a solution with zero
boundary data whose interior points all reach the boundary is therefore zero. Injectivity on a
finite-dimensional space is invertibility, which is the assertion the manuscript uses; the
geometric hypothesis `Reaches` is exactly what the quoted sentence supplies for the lattice.

## Main results

* `OrientedLines.Discrete.eq_of_isMax_of_pos_rate`: equality propagates along one outgoing edge.
* `OrientedLines.Discrete.eq_of_reaches`: and hence along a chain.
* `OrientedLines.Discrete.eq_zero_of_dirichlet`: uniqueness for the Dirichlet problem.
* `OrientedLines.Discrete.injective_of_dirichlet`: the same statement as injectivity.
* `OrientedLines.Discrete.eq_zero_of_jumpDirichlet_eq_zero`: the symmetric Dirichlet form is
  positive definite on zero-boundary functions, even if some rates vanish.
-/

@[expose] public section

namespace OrientedLines.Discrete

variable {V : Type*}

/-- `x` reaches `y` along edges of positive rate whose tails lie in `A`. This is the manuscript's
"follow positive-rate edges to the boundary"; the last vertex is free to leave `A`. -/
def Reaches (c : V → V → ℝ) (A : Finset V) : V → V → Prop :=
  Relation.ReflTransGen fun u v => u ∈ A ∧ 0 < c u v

theorem Reaches.refl {c : V → V → ℝ} {A : Finset V} (x : V) : Reaches c A x x :=
  Relation.ReflTransGen.refl

theorem Reaches.tail {c : V → V → ℝ} {A : Finset V} {x y z : V} (h : Reaches c A x y)
    (hy : y ∈ A) (hyz : 0 < c y z) : Reaches c A x z :=
  Relation.ReflTransGen.tail h ⟨hy, hyz⟩

/-- a function constant across every edge of positive rate is constant along every chain of
them. -/
theorem eq_of_reaches_of_edge {c : V → V → ℝ} {A : Finset V} {f : V → ℝ}
    (hedge : ∀ u v, 0 < c u v → f v = f u) {x y : V} (h : Reaches c A x y) : f y = f x := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => rename_i b z _; exact (hedge b z hstep.2).trans ih

variable [Fintype V]

/-- **equality propagates along an outgoing edge**: at a maximum of `f` annihilated by the
generator, every term of the sum is nonpositive, so every term of positive rate vanishes. -/
theorem eq_of_isMax_of_pos_rate {c : V → V → ℝ} {f : V → ℝ} {x y : V}
    (hc : ∀ u v, 0 ≤ c u v) (hL : jumpGenerator c f x = 0) (hmax : ∀ z, f z ≤ f x)
    (hxy : 0 < c x y) : f y = f x := by
  have hterm : ∀ z ∈ Finset.univ, c x z * (f z - f x) ≤ 0 := fun z _ =>
    mul_nonpos_of_nonneg_of_nonpos (hc x z) (sub_nonpos.2 (hmax z))
  have hzero : ∀ z ∈ Finset.univ, c x z * (f z - f x) = 0 := by
    refine fun z hz => le_antisymm (hterm z hz) ?_
    by_contra hneg
    have hsum : (∑ w, c x w * (f w - f x)) < ∑ _w : V, (0:ℝ) :=
      Finset.sum_lt_sum (fun w hw => hterm w hw) ⟨z, hz, not_le.1 hneg⟩
    rw [Finset.sum_const_zero] at hsum
    exact absurd hL (ne_of_lt (by rw [jumpGenerator]; exact hsum))
  have := hzero y (Finset.mem_univ y)
  rcases mul_eq_zero.1 this with h | h
  · exact absurd h (ne_of_gt hxy)
  · linarith [sub_eq_zero.1 h]

/-- **equality propagates along a chain**: the maximum is carried to the end of any chain of
positive-rate edges issuing from a maximum point. -/
theorem eq_of_reaches {c : V → V → ℝ} {A : Finset V} {f : V → ℝ} {x₀ x y : V}
    (hc : ∀ u v, 0 ≤ c u v) (hL : ∀ z ∈ A, jumpGenerator c f z = 0) (hmax : ∀ z, f z ≤ f x₀)
    (hreach : Reaches c A x y) (hx : f x = f x₀) : f y = f x₀ := by
  induction hreach with
  | refl => exact hx
  | tail _ hstep ih =>
      rename_i b z _
      obtain ⟨hbA, hbz⟩ := hstep
      have hbmax : ∀ w, f w ≤ f b := fun w => by rw [ih]; exact hmax w
      rw [eq_of_isMax_of_pos_rate hc (hL b hbA) hbmax hbz]
      exact ih

theorem jumpGenerator_neg (c : V → V → ℝ) (f : V → ℝ) (x : V) :
    jumpGenerator c (fun y => -f y) x = -jumpGenerator c f x := by
  rw [jumpGenerator, jumpGenerator, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun y _ => by ring

/-- a solution with zero boundary data is nonpositive, when every interior point reaches the
boundary along positive-rate edges. -/
theorem nonpos_of_dirichlet [Nonempty V] {c : V → V → ℝ} {A : Finset V} {f : V → ℝ}
    (hc : ∀ u v, 0 ≤ c u v) (hL : ∀ x ∈ A, jumpGenerator c f x = 0)
    (hbd : ∀ x, x ∉ A → f x = 0) (hreach : ∀ x ∈ A, ∃ b, b ∉ A ∧ Reaches c A x b) :
    ∀ x, f x ≤ 0 := by
  obtain ⟨x₀, hx₀⟩ := Finite.exists_max f
  have hle : f x₀ ≤ 0 := by
    by_cases hmem : x₀ ∈ A
    · obtain ⟨b, hbA, hb⟩ := hreach x₀ hmem
      have := eq_of_reaches hc hL hx₀ hb rfl
      rw [← this, hbd b hbA]
    · rw [hbd x₀ hmem]
  exact fun x => (hx₀ x).trans hle

/-- **uniqueness for the Dirichlet problem**. -/
theorem eq_zero_of_dirichlet [Nonempty V] {c : V → V → ℝ} {A : Finset V} {f : V → ℝ}
    (hc : ∀ u v, 0 ≤ c u v) (hL : ∀ x ∈ A, jumpGenerator c f x = 0)
    (hbd : ∀ x, x ∉ A → f x = 0) (hreach : ∀ x ∈ A, ∃ b, b ∉ A ∧ Reaches c A x b) :
    ∀ x, f x = 0 := by
  have hup := nonpos_of_dirichlet hc hL hbd hreach
  have hdown := nonpos_of_dirichlet (f := fun y => -f y) hc
    (fun x hx => by rw [jumpGenerator_neg, hL x hx, neg_zero])
    (fun x hx => by rw [hbd x hx, neg_zero]) hreach
  exact fun x => le_antisymm (hup x) (by linarith [hdown x])

/-- the same statement as injectivity of the Dirichlet operator: two solutions with the same
boundary data agree. On a finite-dimensional space this is the invertibility the manuscript
uses. -/
theorem injective_of_dirichlet [Nonempty V] {c : V → V → ℝ} {A : Finset V} {f g : V → ℝ}
    (hc : ∀ u v, 0 ≤ c u v) (hf : ∀ x ∈ A, jumpGenerator c f x = 0)
    (hg : ∀ x ∈ A, jumpGenerator c g x = 0) (hbd : ∀ x, x ∉ A → f x = g x)
    (hreach : ∀ x ∈ A, ∃ b, b ∉ A ∧ Reaches c A x b) :
    ∀ x, f x = g x := by
  have hdiff : ∀ x ∈ A, jumpGenerator c (fun y => f y - g y) x = 0 := by
    intro x hx
    have : jumpGenerator c (fun y => f y - g y) x
        = jumpGenerator c f x - jumpGenerator c g x := by
      rw [jumpGenerator, jumpGenerator, jumpGenerator, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun y _ => by ring
    rw [this, hf x hx, hg x hx, sub_zero]
  have := eq_zero_of_dirichlet hc hdiff (fun x hx => by rw [hbd x hx, sub_self]) hreach
  exact fun x => by linarith [this x]

/-- **the symmetric Dirichlet form is positive definite**, which is the manuscript's reason for
invertibility: a zero-boundary function of vanishing energy is constant across every edge of
positive rate, hence equal to its value at the end of a chain reaching the boundary. Note that
no rate is required to be positive; only the reaching hypothesis is. -/
theorem eq_zero_of_jumpDirichlet_eq_zero {m : V → ℝ} {c : V → V → ℝ} {A : Finset V} {f : V → ℝ}
    (hm : ∀ x, 0 < m x) (hc : ∀ u v, 0 ≤ c u v) (hD : jumpDirichlet m c f = 0)
    (hbd : ∀ x, x ∉ A → f x = 0) (hreach : ∀ x ∈ A, ∃ b, b ∉ A ∧ Reaches c A x b) :
    ∀ x, f x = 0 := by
  have hnonneg : ∀ x ∈ Finset.univ, (0:ℝ) ≤ ∑ y, m x * c x y * (f y - f x) ^ 2 := fun x _ =>
    Finset.sum_nonneg fun y _ =>
      mul_nonneg (mul_nonneg (hm x).le (hc x y)) (sq_nonneg _)
  have houter := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).1 (by rw [← jumpDirichlet]; exact hD)
  have hedge : ∀ u v, 0 < c u v → f v = f u := by
    intro u v huv
    have hinner := (Finset.sum_eq_zero_iff_of_nonneg
      (fun y (_ : y ∈ Finset.univ) =>
        mul_nonneg (mul_nonneg (hm u).le (hc u y)) (sq_nonneg (f y - f u)))).1
      (houter u (Finset.mem_univ u)) v (Finset.mem_univ v)
    have hpos : 0 < m u * c u v := mul_pos (hm u) huv
    have hsq : (f v - f u) ^ 2 = 0 := by
      rcases mul_eq_zero.1 hinner with h | h
      · exact absurd h (ne_of_gt hpos)
      · exact h
    have := pow_eq_zero_iff (n := 2) (by norm_num) |>.1 hsq
    linarith [sub_eq_zero.1 this]
  intro x
  by_cases hmem : x ∈ A
  · obtain ⟨b, hbA, hb⟩ := hreach x hmem
    rw [← eq_of_reaches_of_edge hedge hb, hbd b hbA]
  · exact hbd x hmem

end OrientedLines.Discrete
