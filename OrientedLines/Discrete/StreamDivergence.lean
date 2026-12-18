module

public import OrientedLines.Discrete.DivForm

/-!
# The divergence form of the stream operator

The manuscript verifies the representation `(divform)` of the generator by collecting, in the
plaquette sum of the display `(stream)`, the coefficient of `u(x)h(x ± e_i)`. This module
carries out that collection on the full lattice and draws the conclusion.

`streamFull` is the coefficient of `F_i(x)` in that plaquette sum, with every weight one: the
plaquettes carrying the edge `(x,i)` are those based at `x` and at `x - e_j`, and the
regrouping gives

`(κ Q)_i(x) = ¼ ∑_j [κ_ij(x)(Q_j(x) + Q_j(x+e_i)) + κ_ij(x-e_j)(Q_j(x-e_j) + Q_j(x-e_j+e_i))]`.

That this is the operator of `(stream)` is proved, not assumed: for every edge field of finite
support, pairing with `streamFull` gives the manuscript's plaquette sum over the plaquettes
`(x,i,j)` with `i < j`, the base points being those of the support and their backward
neighbours. On constant fields with constant coefficients it is multiplication by the
antisymmetric matrix, as the manuscript also records.

The divergence of its action on a gradient is then computed. Expanding gives a double sum over
directions whose terms at the far corner of each plaquette cancel in pairs under the
antisymmetry of `κ`, and what is left collects into the differences
`∑_j [κ_ij(x) - κ_ij(x-e_j)]` that `(curl)` names, one at `x` for the forward neighbours and
one at `x - e_i` for the backward ones. With `(curl)` as a hypothesis this is the manuscript's

`∇^*κ∇h(x) = -2 ∑_k v_k(τ_x ω)[h(x+k) - h(x)]`,

the two halves of the sum over `𝓔` appearing as the forward and backward families. When the
drift is constant along its own direction — which is what `∇_i U_{i,j} = 0` gives for the
multipliers of `(fourier)` — the two families join, and adding the symmetric part `ν I` gives
the representation `(cutgen)`.

## Main results

* `OrientedLines.Discrete.sum_mul_streamFull_plaquette`: the display `(stream)`.
* `OrientedLines.Discrete.sum_streamPair_eq`: the collection of the coefficients.
* `OrientedLines.Discrete.adjDivFull_streamFull_grad_sub`: the divergence, in terms of those
  differences.
* `OrientedLines.Discrete.adjDivFull_streamFull_grad_of_curl`: the display `(divform)`.
* `OrientedLines.Discrete.adjDivFull_alpha`: the representation `(cutgen)`, for a drift that
  is constant along its own direction, as the multipliers of `(fourier)` make it.
* `OrientedLines.Discrete.sum_grad_mul_streamFull_grad`: the display `(proj)` of Lemma 4.4.
* `OrientedLines.Discrete.adjDivFull_streamFull_unit`: the first identity of `(rep)`.
-/

@[expose] public section

open Finset

namespace OrientedLines.Discrete

variable {d : ℕ}

/-- **the stream operator on the full lattice**: the coefficient of `F_i(x)` in the plaquette
sum of the display `(stream)`, with every weight one. -/
noncomputable def streamFull (κ : Site d → Fin d → Fin d → ℝ) (Q : Site d → Fin d → ℝ)
    (x : Site d) (i : Fin d) : ℝ :=
  (∑ j, (κ x i j * (Q x j + Q (x + unit i) j)
      + κ (x - unit j) i j * (Q (x - unit j) j + Q (x - unit j + unit i) j))) / 4

/-- the adjoint divergence on the full lattice -/
noncomputable def adjDivFull (F : Site d → Fin d → ℝ) (x : Site d) : ℝ :=
  ∑ i, (F (x - unit i) i - F x i)

/-- the double sum the divergence of a stream of a gradient expands into -/
noncomputable def streamTerm (κ : Site d → Fin d → Fin d → ℝ) (h : Site d → ℝ) (x : Site d)
    (i j : Fin d) : ℝ :=
  κ (x - unit i) i j * (h (x - unit i + unit j) - h (x - unit i) + h (x + unit j) - h x)
    + κ (x - unit i - unit j) i j
        * (h (x - unit i) - h (x - unit i - unit j) + h x - h (x - unit j))
    - κ x i j * (h (x + unit j) - h x + h (x + unit i + unit j) - h (x + unit i))
    - κ (x - unit j) i j
        * (h x - h (x - unit j) + h (x + unit i) - h (x - unit j + unit i))

theorem adjDivFull_streamFull_grad_eq (κ : Site d → Fin d → Fin d → ℝ) (h : Site d → ℝ)
    (x : Site d) :
    adjDivFull (streamFull κ (grad h)) x = (∑ i, ∑ j, streamTerm κ h x i j) / 4 := by
  have e1 : ∀ i : Fin d, x - unit i + unit i = x := fun i => by abel
  have e2 : ∀ i j : Fin d, x - unit i - unit j + unit i = x - unit j := fun i j => by abel
  have e3 : ∀ j : Fin d, x - unit j + unit j = x := fun j => by abel
  have e4 : ∀ i j : Fin d, x - unit j + unit i + unit j = x + unit i := fun i j => by abel
  have e5 : ∀ i j : Fin d, x - unit i - unit j + unit j = x - unit i := fun i j => by abel
  have hstep : ∀ i : Fin d, streamFull κ (grad h) (x - unit i) i - streamFull κ (grad h) x i
      = (∑ j, streamTerm κ h x i j) / 4 := by
    intro i
    rw [streamFull, streamFull, div_sub_div_same, ← Finset.sum_sub_distrib]
    refine congrArg (· / 4) (Finset.sum_congr rfl fun j _ => ?_)
    simp only [grad, streamTerm, e1 i, e2 i j, e3 j, e4 i j, e5 i j]
    ring
  rw [adjDivFull, Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hstep i, ← Finset.sum_div]

/-- the symmetrised double sum, after the antisymmetry of `κ` has cancelled the terms at the
far corners of the plaquettes -/
noncomputable def streamPair (κ : Site d → Fin d → Fin d → ℝ) (h : Site d → ℝ) (x : Site d)
    (i j : Fin d) : ℝ :=
  κ (x - unit i) i j * (h (x + unit j) - h (x - unit i))
    + κ (x - unit i - unit j) i j * (h (x - unit i) - h (x - unit j))
    + κ x i j * (h (x + unit i) - h (x + unit j))
    + κ (x - unit j) i j * (h (x - unit j) - h (x + unit i))

theorem streamTerm_add_swap (κ : Site d → Fin d → Fin d → ℝ)
    (hκ : ∀ y i j, κ y i j = -κ y j i) (h : Site d → ℝ) (x : Site d) (i j : Fin d) :
    streamTerm κ h x i j + streamTerm κ h x j i
      = streamPair κ h x i j + streamPair κ h x i j := by
  have p1 : x - unit j - unit i = x - unit i - unit j := by abel
  have p2 : x + unit j + unit i = x + unit i + unit j := by abel
  simp only [streamTerm, streamPair, p1, p2]
  rw [hκ (x - unit j) j i, hκ (x - unit i - unit j) j i, hκ x j i, hκ (x - unit i) j i]
  ring

theorem sum_streamTerm_eq (κ : Site d → Fin d → Fin d → ℝ)
    (hκ : ∀ y i j, κ y i j = -κ y j i) (h : Site d → ℝ) (x : Site d) :
    (∑ i, ∑ j, streamTerm κ h x i j) = ∑ i, ∑ j, streamPair κ h x i j := by
  have hcomb : ∀ A B : Fin d → Fin d → ℝ,
      (∑ i, ∑ j, A i j) + (∑ i, ∑ j, B i j) = ∑ i, ∑ j, (A i j + B i j) := by
    intro A B
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib.symm
  have hswap : (∑ i, ∑ j, streamTerm κ h x i j) = ∑ i, ∑ j, streamTerm κ h x j i :=
    Finset.sum_comm
  have key : (∑ i, ∑ j, streamTerm κ h x i j) + (∑ i, ∑ j, streamTerm κ h x i j)
      = (∑ i, ∑ j, streamPair κ h x i j) + ∑ i, ∑ j, streamPair κ h x i j := by
    nth_rewrite 2 [hswap]
    rw [hcomb, hcomb]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      streamTerm_add_swap κ hκ h x i j
  linarith [key]

theorem sum_sum_mul_const (c : Fin d → Fin d → ℝ) (b : Fin d → ℝ) :
    (∑ i, ∑ j, c i j * b i) = ∑ i, (∑ j, c i j) * b i :=
  Finset.sum_congr rfl fun _ _ => (Finset.sum_mul _ _ _).symm

/-- **the coefficients of `u(x)h(x ± e_i)`**: the symmetrised double sum collects into the
differences of the plaquette coefficients that `(curl)` names. -/
theorem sum_streamPair_eq (κ : Site d → Fin d → Fin d → ℝ)
    (hκ : ∀ y i j, κ y i j = -κ y j i) (h : Site d → ℝ) (x : Site d) :
    (∑ i, ∑ j, streamPair κ h x i j)
      = 2 * ∑ k, (∑ j, (κ x k j - κ (x - unit j) k j)) * h (x + unit k)
        - 2 * ∑ k, (∑ j, (κ (x - unit k) k j - κ (x - unit k - unit j) k j))
            * h (x - unit k) := by
  -- the eight double sums of the expansion
  have hexp : (∑ i, ∑ j, streamPair κ h x i j)
      = ((∑ i, ∑ j, κ (x - unit i) i j * h (x + unit j))
          - ∑ i, ∑ j, κ (x - unit i) i j * h (x - unit i))
        + ((∑ i, ∑ j, κ (x - unit i - unit j) i j * h (x - unit i))
          - ∑ i, ∑ j, κ (x - unit i - unit j) i j * h (x - unit j))
        + ((∑ i, ∑ j, κ x i j * h (x + unit i)) - ∑ i, ∑ j, κ x i j * h (x + unit j))
        + ((∑ i, ∑ j, κ (x - unit j) i j * h (x - unit j))
          - ∑ i, ∑ j, κ (x - unit j) i j * h (x + unit i)) := by
    have hterm : ∀ i j : Fin d, streamPair κ h x i j
        = (κ (x - unit i) i j * h (x + unit j) - κ (x - unit i) i j * h (x - unit i))
          + (κ (x - unit i - unit j) i j * h (x - unit i)
              - κ (x - unit i - unit j) i j * h (x - unit j))
          + (κ x i j * h (x + unit i) - κ x i j * h (x + unit j))
          + (κ (x - unit j) i j * h (x - unit j) - κ (x - unit j) i j * h (x + unit i)) := by
      intro i j
      rw [streamPair]
      ring
    simp only [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  -- the four cancellations between the swapped families
  have hswapA : (∑ i, ∑ j, κ (x - unit i) i j * h (x + unit j))
      = -∑ i, ∑ j, κ (x - unit j) i j * h (x + unit i) := by
    rw [show (∑ i, ∑ j, κ (x - unit i) i j * h (x + unit j))
        = ∑ i, ∑ j, κ (x - unit j) j i * h (x + unit i) from Finset.sum_comm,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hκ (x - unit j) j i]; ring
  have hswapB : (∑ i, ∑ j, κ (x - unit i - unit j) i j * h (x - unit j))
      = -∑ i, ∑ j, κ (x - unit i - unit j) i j * h (x - unit i) := by
    rw [show (∑ i, ∑ j, κ (x - unit i - unit j) i j * h (x - unit j))
        = ∑ i, ∑ j, κ (x - unit j - unit i) j i * h (x - unit i) from Finset.sum_comm,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hp : x - unit j - unit i = x - unit i - unit j := by abel
    rw [hp, hκ (x - unit i - unit j) j i]
    ring
  have hswapC : (∑ i, ∑ j, κ x i j * h (x + unit j))
      = -∑ i, ∑ j, κ x i j * h (x + unit i) := by
    rw [show (∑ i, ∑ j, κ x i j * h (x + unit j))
        = ∑ i, ∑ j, κ x j i * h (x + unit i) from Finset.sum_comm,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hκ x j i]; ring
  have hswapD : (∑ i, ∑ j, κ (x - unit j) i j * h (x - unit j))
      = -∑ i, ∑ j, κ (x - unit i) i j * h (x - unit i) := by
    rw [show (∑ i, ∑ j, κ (x - unit j) i j * h (x - unit j))
        = ∑ i, ∑ j, κ (x - unit i) j i * h (x - unit i) from Finset.sum_comm,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [hκ (x - unit i) j i]; ring
  -- the right side, split
  have hR1 : (∑ k, (∑ j, (κ x k j - κ (x - unit j) k j)) * h (x + unit k))
      = (∑ k, (∑ j, κ x k j) * h (x + unit k))
        - ∑ k, (∑ j, κ (x - unit j) k j) * h (x + unit k) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_sub_distrib]; ring
  have hR2 : (∑ k, (∑ j, (κ (x - unit k) k j - κ (x - unit k - unit j) k j)) * h (x - unit k))
      = (∑ k, (∑ j, κ (x - unit k) k j) * h (x - unit k))
        - ∑ k, (∑ j, κ (x - unit k - unit j) k j) * h (x - unit k) := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [Finset.sum_sub_distrib]; ring
  rw [hexp, hswapA, hswapB, hswapC, hswapD, hR1, hR2,
    sum_sum_mul_const (fun i j => κ (x - unit j) i j) (fun i => h (x + unit i)),
    sum_sum_mul_const (fun i j => κ (x - unit i) i j) (fun i => h (x - unit i)),
    sum_sum_mul_const (fun i j => κ (x - unit i - unit j) i j) (fun i => h (x - unit i)),
    sum_sum_mul_const (fun i j => κ x i j) (fun i => h (x + unit i))]
  ring

/-- **the divergence of the stream of a gradient**, with the coefficients collected. -/
theorem adjDivFull_streamFull_grad (κ : Site d → Fin d → Fin d → ℝ)
    (hκ : ∀ y i j, κ y i j = -κ y j i) (h : Site d → ℝ) (x : Site d) :
    adjDivFull (streamFull κ (grad h)) x
      = (∑ k, (∑ j, (κ x k j - κ (x - unit j) k j)) * h (x + unit k)) / 2
        - (∑ k, (∑ j, (κ (x - unit k) k j - κ (x - unit k - unit j) k j))
            * h (x - unit k)) / 2 := by
  rw [adjDivFull_streamFull_grad_eq, sum_streamTerm_eq κ hκ, sum_streamPair_eq κ hκ]
  ring

/-- the same, with the value at `x` subtracted, so that only the increments appear. -/
theorem adjDivFull_streamFull_grad_sub (κ : Site d → Fin d → Fin d → ℝ)
    (hκ : ∀ y i j, κ y i j = -κ y j i) (h : Site d → ℝ) (x : Site d) :
    adjDivFull (streamFull κ (grad h)) x
      = (∑ k, (∑ j, (κ x k j - κ (x - unit j) k j)) * (h (x + unit k) - h x)) / 2
        - (∑ k, (∑ j, (κ (x - unit k) k j - κ (x - unit k - unit j) k j))
            * (h (x - unit k) - h x)) / 2 := by
  have hg : grad (fun y => h y - h x) = grad h := by
    funext y i
    simp only [grad]
    ring
  have hmain := adjDivFull_streamFull_grad κ hκ (fun y => h y - h x) x
  rw [hg] at hmain
  exact hmain

/-- **the display `(divform)` at a vertex**: for plaquette coefficients satisfying `(curl)`,
the divergence of the stream of a gradient is the generator of the drift. -/
theorem adjDivFull_streamFull_grad_of_curl (κ : Site d → Fin d → Fin d → ℝ)
    (hκ : ∀ y i j, κ y i j = -κ y j i) (v : Site d → Fin d → ℝ)
    (hcurl : ∀ y i, (∑ j, (κ y i j - κ (y - unit j) i j)) = -4 * v y i)
    (h : Site d → ℝ) (x : Site d) :
    adjDivFull (streamFull κ (grad h)) x
      = -2 * ∑ k, v x k * (h (x + unit k) - h x)
        + 2 * ∑ k, v (x - unit k) k * (h (x - unit k) - h x) := by
  have h1 : ∀ k : Fin d, (∑ j, (κ x k j - κ (x - unit j) k j)) * (h (x + unit k) - h x)
      = -4 * v x k * (h (x + unit k) - h x) := fun k => by rw [hcurl x k]
  have h2 : ∀ k : Fin d, (∑ j, (κ (x - unit k) k j - κ (x - unit k - unit j) k j))
        * (h (x - unit k) - h x)
      = -4 * v (x - unit k) k * (h (x - unit k) - h x) := fun k => by rw [hcurl (x - unit k) k]
  have h3 : (∑ k, -4 * v x k * (h (x + unit k) - h x))
      = -4 * ∑ k, v x k * (h (x + unit k) - h x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  have h4 : (∑ k, -4 * v (x - unit k) k * (h (x - unit k) - h x))
      = -4 * ∑ k, v (x - unit k) k * (h (x - unit k) - h x) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [adjDivFull_streamFull_grad_sub κ hκ,
    Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => h1 k,
    Finset.sum_congr rfl fun k (_ : k ∈ Finset.univ) => h2 k, h3, h4]
  ring

/-- on constant fields with constant coefficients the operator is multiplication by the
antisymmetric matrix, as the manuscript records of the display `(stream)`. -/
theorem streamFull_const (c : Fin d → Fin d → ℝ) (q : Fin d → ℝ) (x : Site d) (i : Fin d) :
    streamFull (fun _ => c) (fun _ => q) x i = ∑ j, c i j * q j := by
  have h : (∑ j, (c i j * (q j + q j) + c i j * (q j + q j))) = 4 * ∑ j, c i j * q j := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [streamFull, h]
  ring

/-! ### The regrouping: `streamFull` is the coefficient of `F_i(x)` in the plaquette sum -/

/-- the base points of the plaquettes that an edge field supported on `s` can reach -/
noncomputable def streamBase (s : Finset (Site d)) : Finset (Site d) :=
  s ∪ Finset.univ.biUnion fun j : Fin d => s.image (· - unit j)

theorem mem_streamBase_self {s : Finset (Site d)} {y : Site d} (hy : y ∈ s) :
    y ∈ streamBase s := Finset.mem_union_left _ hy

theorem mem_streamBase_sub {s : Finset (Site d)} {y : Site d} (hy : y ∈ s) (j : Fin d) :
    y - unit j ∈ streamBase s :=
  Finset.mem_union_right _
    (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, Finset.mem_image_of_mem _ hy⟩)

theorem sum_shift (j : Fin d) (f : Site d → ℝ) (s : Finset (Site d)) :
    (∑ y ∈ s, f y) = ∑ x ∈ s.image (· - unit j), f (x + unit j) := by
  rw [Finset.sum_image (fun a _ b _ h => by
    have := congrArg (· + unit j) h
    simpa using this)]
  exact Finset.sum_congr rfl fun y _ => by rw [sub_add_cancel]

/-- **the regrouping**: `streamFull` is the coefficient of `F_i(x)` in the plaquette sum, in
the form with the ordered pair of directions. -/
theorem sum_mul_streamFull (κ : Site d → Fin d → Fin d → ℝ) (Q F : Site d → Fin d → ℝ)
    (s : Finset (Site d)) (hs : ∀ y i, F y i ≠ 0 → y ∈ s) :
    (∑ y ∈ s, ∑ i, F y i * streamFull κ Q y i)
      = ∑ x ∈ streamBase s, ∑ i, ∑ j, κ x i j * (faceA F x i j * faceB Q x i j) := by
  classical
  have hzero : ∀ y, y ∉ s → ∀ i, F y i = 0 := fun y hy i => by
    by_contra hne
    exact hy (hs y i hne)
  have hsub : s ⊆ streamBase s := fun y hy => mem_streamBase_self hy
  have hterm : ∀ y i, F y i * streamFull κ Q y i
      = (∑ j, (F y i * κ y i j * (Q y j + Q (y + unit i) j)
          + F y i * κ (y - unit j) i j
              * (Q (y - unit j) j + Q (y - unit j + unit i) j))) / 4 := by
    intro y i
    rw [streamFull, mul_div_assoc', Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring
  have hL4 : 4 * (∑ y ∈ s, ∑ i, F y i * streamFull κ Q y i)
      = (∑ y ∈ s, ∑ i, ∑ j, F y i * κ y i j * (Q y j + Q (y + unit i) j))
        + ∑ y ∈ s, ∑ i, ∑ j, F y i * κ (y - unit j) i j
            * (Q (y - unit j) j + Q (y - unit j + unit i) j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hterm y i, ← Finset.sum_add_distrib]
    ring
  have hA : (∑ y ∈ s, ∑ i, ∑ j, F y i * κ y i j * (Q y j + Q (y + unit i) j))
      = ∑ x ∈ streamBase s, ∑ i, ∑ j, F x i * κ x i j * (Q x j + Q (x + unit i) j) := by
    refine Finset.sum_subset hsub fun x _ hx => ?_
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      rw [hzero x hx i]; ring
  have hB : (∑ y ∈ s, ∑ i, ∑ j, F y i * κ (y - unit j) i j
            * (Q (y - unit j) j + Q (y - unit j + unit i) j))
      = ∑ x ∈ streamBase s, ∑ i, ∑ j, F (x + unit j) i * κ x i j
            * (Q x j + Q (x + unit i) j) := by
    have hswap1 : (∑ y ∈ s, ∑ i, ∑ j, F y i * κ (y - unit j) i j
            * (Q (y - unit j) j + Q (y - unit j + unit i) j))
        = ∑ j, ∑ y ∈ s, ∑ i, F y i * κ (y - unit j) i j
            * (Q (y - unit j) j + Q (y - unit j + unit i) j) := by
      rw [Finset.sum_congr rfl fun y (_ : y ∈ s) =>
        Finset.sum_comm (s := (Finset.univ : Finset (Fin d)))
          (t := (Finset.univ : Finset (Fin d)))
          (f := fun i j => F y i * κ (y - unit j) i j
            * (Q (y - unit j) j + Q (y - unit j + unit i) j))]
      exact Finset.sum_comm
    have hswap2 : (∑ x ∈ streamBase s, ∑ i, ∑ j, F (x + unit j) i * κ x i j
            * (Q x j + Q (x + unit i) j))
        = ∑ j, ∑ x ∈ streamBase s, ∑ i, F (x + unit j) i * κ x i j
            * (Q x j + Q (x + unit i) j) := by
      rw [Finset.sum_congr rfl fun x (_ : x ∈ streamBase s) =>
        Finset.sum_comm (s := (Finset.univ : Finset (Fin d)))
          (t := (Finset.univ : Finset (Fin d)))
          (f := fun i j => F (x + unit j) i * κ x i j * (Q x j + Q (x + unit i) j))]
      exact Finset.sum_comm
    rw [hswap1, hswap2]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [sum_shift j (fun y => ∑ i, F y i * κ (y - unit j) i j
      * (Q (y - unit j) j + Q (y - unit j + unit i) j)) s]
    have hshift : ∀ x : Site d, (∑ i, F (x + unit j) i * κ (x + unit j - unit j) i j
          * (Q (x + unit j - unit j) j + Q (x + unit j - unit j + unit i) j))
        = ∑ i, F (x + unit j) i * κ x i j * (Q x j + Q (x + unit i) j) := by
      intro x
      rw [show x + unit j - unit j = x from by abel]
    rw [Finset.sum_congr rfl fun x (_ : x ∈ s.image (· - unit j)) => hshift x]
    refine Finset.sum_subset (fun x hx => ?_) (fun x _ hx => ?_)
    · rw [Finset.mem_image] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      exact mem_streamBase_sub hy j
    · refine Finset.sum_eq_zero fun i _ => ?_
      have hnot : x + unit j ∉ s := fun hmem =>
        hx (Finset.mem_image.2 ⟨x + unit j, hmem, by abel⟩)
      rw [hzero _ hnot i]
      ring
  have hR4 : 4 * (∑ x ∈ streamBase s, ∑ i, ∑ j, κ x i j * (faceA F x i j * faceB Q x i j))
      = (∑ x ∈ streamBase s, ∑ i, ∑ j, F x i * κ x i j * (Q x j + Q (x + unit i) j))
        + ∑ x ∈ streamBase s, ∑ i, ∑ j, F (x + unit j) i * κ x i j
            * (Q x j + Q (x + unit i) j) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [faceA, faceB]
    ring
  linarith [hL4, hA, hB, hR4]

theorem sum_add_sum_comm (Y : Fin d → Fin d → ℝ) :
    (∑ i, ∑ j, Y i j) + (∑ i, ∑ j, Y i j) = ∑ i, ∑ j, (Y i j + Y j i) := by
  nth_rewrite 2 [Finset.sum_comm]
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_add_distrib.symm

/-- a symmetric array with zero diagonal sums to twice its strictly upper part. -/
theorem two_mul_sum_lt (X : Fin d → Fin d → ℝ) (hsymm : ∀ i j, X j i = X i j)
    (hdiag : ∀ i, X i i = 0) :
    2 * (∑ p ∈ Finset.univ.filter fun p : Fin d × Fin d => p.1 < p.2, X p.1 p.2)
      = ∑ i, ∑ j, X i j := by
  have hkey : (∑ i, ∑ j, if i < j then 2 * X i j else 0) = ∑ i, ∑ j, X i j := by
    have h1 := sum_add_sum_comm (fun i j => if i < j then 2 * X i j else 0)
    have h2 := sum_add_sum_comm X
    have h3 : ∀ i j : Fin d,
        ((if i < j then 2 * X i j else 0) + if j < i then 2 * X j i else 0)
          = X i j + X j i := by
      intro i j
      rcases lt_trichotomy i j with hlt | heq | hgt
      · rw [if_pos hlt, if_neg (not_lt.2 hlt.le), hsymm i j]
        ring
      · subst heq
        rw [if_neg (lt_irrefl i), hdiag i]
      · rw [if_neg (not_lt.2 hgt.le), if_pos hgt, hsymm j i]
        ring
    rw [Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) =>
      Finset.sum_congr rfl fun j (_ : j ∈ Finset.univ) => h3 i j] at h1
    linarith [h1, h2]
  rw [Finset.sum_filter, ← Finset.univ_product_univ, Finset.sum_product, ← hkey, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by split_ifs <;> ring

theorem sum_mul_faceB_faceA (κ : Site d → Fin d → Fin d → ℝ)
    (hκ : ∀ y i j, κ y i j = -κ y j i) (F Q : Site d → Fin d → ℝ) (x : Site d) :
    (∑ i, ∑ j, κ x i j * (faceB F x i j * faceA Q x i j))
      = -∑ i, ∑ j, κ x i j * (faceA F x i j * faceB Q x i j) := by
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [faceA, faceA, faceB, faceB, hκ x j i]
  ring

/-- **the display `(stream)` on the full lattice**: `streamFull` is the operator the plaquette
sum of the manuscript defines, for every edge field of finite support. -/
theorem sum_mul_streamFull_plaquette (κ : Site d → Fin d → Fin d → ℝ)
    (hκ : ∀ y i j, κ y i j = -κ y j i) (Q F : Site d → Fin d → ℝ) (s : Finset (Site d))
    (hs : ∀ y i, F y i ≠ 0 → y ∈ s) :
    (∑ y ∈ s, ∑ i, F y i * streamFull κ Q y i)
      = ∑ x ∈ streamBase s, ∑ p ∈ Finset.univ.filter fun p : Fin d × Fin d => p.1 < p.2,
          κ x p.1 p.2 * (faceA F x p.1 p.2 * faceB Q x p.1 p.2
            - faceB F x p.1 p.2 * faceA Q x p.1 p.2) := by
  rw [sum_mul_streamFull κ Q F s hs]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hX : ∀ i j : Fin d,
      κ x j i * (faceA F x j i * faceB Q x j i - faceB F x j i * faceA Q x j i)
        = κ x i j * (faceA F x i j * faceB Q x i j - faceB F x i j * faceA Q x i j) := by
    intro i j
    rw [faceA, faceA, faceB, faceB, faceA, faceA, faceB, faceB, hκ x j i]
    ring
  have hdiag : ∀ i : Fin d,
      κ x i i * (faceA F x i i * faceB Q x i i - faceB F x i i * faceA Q x i i) = 0 := by
    intro i
    have h0 : κ x i i = 0 := by
      have := hκ x i i
      linarith
    rw [h0]
    ring
  have h2 := two_mul_sum_lt (fun i j => κ x i j
    * (faceA F x i j * faceB Q x i j - faceB F x i j * faceA Q x i j)) hX hdiag
  have hsplit : (∑ i, ∑ j, κ x i j
        * (faceA F x i j * faceB Q x i j - faceB F x i j * faceA Q x i j))
      = (∑ i, ∑ j, κ x i j * (faceA F x i j * faceB Q x i j))
        - ∑ i, ∑ j, κ x i j * (faceB F x i j * faceA Q x i j) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hsplit, sum_mul_faceB_faceA κ hκ F Q x] at h2
  linarith [h2]

/-! ### The representation `(cutgen)` -/

theorem adjDivFull_add (F G : Site d → Fin d → ℝ) (x : Site d) :
    adjDivFull (fun y i => F y i + G y i) x = adjDivFull F x + adjDivFull G x := by
  rw [adjDivFull, adjDivFull, adjDivFull, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem adjDivFull_smul_grad (ν : ℝ) (f : Site d → ℝ) (x : Site d) :
    adjDivFull (fun y i => ν * grad f y i) x
      = -ν * ∑ i, (f (x + unit i) + f (x - unit i) - 2 * f x) := by
  rw [adjDivFull, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [grad, grad, show x - unit i + unit i = x from by abel]
  ring

/-- **the representation `(cutgen)`**: for a symmetric part `ν I` and a stream whose plaquette
coefficients satisfy `(curl)` with a drift constant along its own direction, the divergence
form of `α = ν I + κ` is the symmetric generator with the drift left explicit. -/
theorem adjDivFull_alpha (κ : Site d → Fin d → Fin d → ℝ) (hκ : ∀ y i j, κ y i j = -κ y j i)
    (v : Site d → Fin d → ℝ) (hv : ∀ y i, v (y + unit i) i = v y i)
    (hcurl : ∀ y i, (∑ j, (κ y i j - κ (y - unit j) i j)) = -4 * v y i)
    (ν : ℝ) (f : Site d → ℝ) (x : Site d) :
    -(1 / 2) * adjDivFull (fun y i => ν * grad f y i + streamFull κ (grad f) y i) x
      = ν / 2 * (∑ i, (f (x + unit i) + f (x - unit i) - 2 * f x))
        + ∑ i, v x i * (f (x + unit i) - f (x - unit i)) := by
  have hback : ∀ k : Fin d, v (x - unit k) k = v x k := by
    intro k
    have h := hv (x - unit k) k
    rw [show x - unit k + unit k = x from by abel] at h
    exact h.symm
  have hcollect : (-2 * ∑ k, v x k * (f (x + unit k) - f x)
        + 2 * ∑ k, v (x - unit k) k * (f (x - unit k) - f x))
      = -2 * ∑ k, v x k * (f (x + unit k) - f (x - unit k)) := by
    have hsum : (∑ k, v (x - unit k) k * (f (x - unit k) - f x))
        = ∑ k, v x k * (f (x - unit k) - f x) :=
      Finset.sum_congr rfl fun k _ => by rw [hback k]
    rw [hsum, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [adjDivFull_add, adjDivFull_smul_grad,
    adjDivFull_streamFull_grad_of_curl κ hκ v hcurl f x, hcollect, Finset.mul_sum,
    Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### Summation by parts, and the display `(proj)` -/

/-- **summation by parts on the full lattice**: for a potential of finite support, pairing its
gradient with an edge field is pairing it with the divergence. -/
theorem sum_grad_mul_eq (u : Site d → ℝ) (G : Site d → Fin d → ℝ) (s : Finset (Site d))
    (hs : ∀ y, u y ≠ 0 → y ∈ s) :
    (∑ x ∈ streamBase s, ∑ i, grad u x i * G x i) = ∑ x ∈ s, u x * adjDivFull G x := by
  classical
  have hzero : ∀ y, y ∉ s → u y = 0 := fun y hy => by
    by_contra hne
    exact hy (hs y hne)
  have hsub : s ⊆ streamBase s := fun y hy => mem_streamBase_self hy
  have hsplit : (∑ x ∈ streamBase s, ∑ i, grad u x i * G x i)
      = (∑ x ∈ streamBase s, ∑ i, u (x + unit i) * G x i)
        - ∑ x ∈ streamBase s, ∑ i, u x * G x i := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by rw [grad]; ring
  have hswap : (∑ x ∈ streamBase s, ∑ i, u (x + unit i) * G x i)
      = ∑ i, ∑ x ∈ streamBase s, u (x + unit i) * G x i := Finset.sum_comm
  have hfwd : ∀ i : Fin d, (∑ x ∈ streamBase s, u (x + unit i) * G x i)
      = ∑ y ∈ s, u y * G (y - unit i) i := by
    intro i
    have hres : (∑ x ∈ s.image (· - unit i), u (x + unit i) * G x i)
        = ∑ x ∈ streamBase s, u (x + unit i) * G x i := by
      refine Finset.sum_subset (fun x hx => ?_) (fun x _ hx => ?_)
      · rw [Finset.mem_image] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact mem_streamBase_sub hy i
      · have hnot : x + unit i ∉ s := fun hmem =>
          hx (Finset.mem_image.2 ⟨x + unit i, hmem, by abel⟩)
        rw [hzero _ hnot]
        ring
    rw [← hres, sum_shift i (fun y => u y * G (y - unit i) i) s]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [show x + unit i - unit i = x from by abel]
  have hback : (∑ x ∈ streamBase s, ∑ i, u x * G x i) = ∑ x ∈ s, ∑ i, u x * G x i := by
    refine (Finset.sum_subset hsub fun x _ hx => ?_).symm
    exact Finset.sum_eq_zero fun i _ => by rw [hzero x hx]; ring
  rw [hsplit, hswap, hback, Finset.sum_congr rfl fun i (_ : i ∈ Finset.univ) => hfwd i,
    Finset.sum_comm]
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [adjDivFull, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **the display `(proj)`**: for a potential of finite support, pairing the stream of its
gradient with another gradient leaves only the drift against the symmetric difference. -/
theorem sum_grad_mul_streamFull_grad (κ : Site d → Fin d → Fin d → ℝ)
    (hκ : ∀ y i j, κ y i j = -κ y j i) (v : Site d → Fin d → ℝ)
    (hv : ∀ y i, v (y + unit i) i = v y i)
    (hcurl : ∀ y i, (∑ j, (κ y i j - κ (y - unit j) i j)) = -4 * v y i)
    (u f : Site d → ℝ) (s : Finset (Site d)) (hs : ∀ y, u y ≠ 0 → y ∈ s) :
    (∑ x ∈ streamBase s, ∑ i, grad u x i * streamFull κ (grad f) x i)
      = -2 * ∑ x ∈ s, u x * ∑ i, v x i * (f (x + unit i) - f (x - unit i)) := by
  rw [sum_grad_mul_eq u (streamFull κ (grad f)) s hs, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have hback : ∀ k : Fin d, v (x - unit k) k = v x k := by
    intro k
    have h := hv (x - unit k) k
    rw [show x - unit k + unit k = x from by abel] at h
    exact h.symm
  have hsum : (∑ k, v (x - unit k) k * (f (x - unit k) - f x))
      = ∑ k, v x k * (f (x - unit k) - f x) :=
    Finset.sum_congr rfl fun k _ => by rw [hback k]
  rw [adjDivFull_streamFull_grad_of_curl κ hκ v hcurl f x, hsum, Finset.mul_sum, Finset.mul_sum,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **the first identity of `(rep)`**: the stream of a constant field has divergence twice the
drift, because a constant field is the gradient of a coordinate. -/
theorem adjDivFull_streamFull_unit (κ : Site d → Fin d → Fin d → ℝ)
    (hκ : ∀ y i j, κ y i j = -κ y j i) (v : Site d → Fin d → ℝ)
    (hv : ∀ y i, v (y + unit i) i = v y i)
    (hcurl : ∀ y i, (∑ j, (κ y i j - κ (y - unit j) i j)) = -4 * v y i)
    (i : Fin d) (x : Site d) :
    adjDivFull (streamFull κ fun _ k => if k = i then (1:ℝ) else 0) x = -4 * v x i := by
  have hgrad : grad (fun y : Site d => (y i : ℝ)) = fun _ k => if k = i then (1:ℝ) else 0 := by
    funext y k
    rw [grad, unit, Pi.add_apply, Pi.single_apply]
    by_cases hk : k = i
    · subst hk
      simp
    · rw [if_neg (fun hik => hk hik.symm), if_neg hk]
      push_cast
      ring
  have hback : v (x - unit i) i = v x i := by
    have h := hv (x - unit i) i
    rw [show x - unit i + unit i = x from by abel] at h
    exact h.symm
  rw [← hgrad, adjDivFull_streamFull_grad_of_curl κ hκ v hcurl _ x]
  have hfwd : (∑ k, v x k * (((x + unit k) i : ℝ) - (x i : ℝ))) = v x i := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) ?_]
    · rw [unit, Pi.add_apply, Pi.single_apply, if_pos rfl]
      push_cast
      ring
    · intro k _ hk
      rw [unit, Pi.add_apply, Pi.single_apply, if_neg (fun hik => hk hik.symm)]
      push_cast
      ring
  have hbwd : (∑ k, v (x - unit k) k * (((x - unit k) i : ℝ) - (x i : ℝ))) = -v x i := by
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) ?_]
    · rw [hback, unit, Pi.sub_apply, Pi.single_apply, if_pos rfl]
      push_cast
      ring
    · intro k _ hk
      rw [unit, Pi.sub_apply, Pi.single_apply, if_neg (fun hik => hk hik.symm)]
      push_cast
      ring
  rw [hfwd, hbwd]
  ring

end OrientedLines.Discrete
