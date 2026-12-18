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

On constant fields with constant coefficients this is multiplication by the antisymmetric
matrix, as the manuscript records. That this is the operator of `(stream)` is taken as the
definition here; the regrouping itself, which the manuscript performs in words, is not
formalised.

The divergence of its action on a gradient is then computed. Expanding gives a double sum over
directions whose terms at the far corner of each plaquette cancel in pairs under the
antisymmetry of `κ`, and what is left collects into the differences
`∑_j [κ_ij(x) - κ_ij(x-e_j)]` that `(curl)` names, one at `x` for the forward neighbours and
one at `x - e_i` for the backward ones. With `(curl)` as a hypothesis this is the manuscript's

`∇^*κ∇h(x) = -2 ∑_k v_k(τ_x ω)[h(x+k) - h(x)]`,

the two halves of the sum over `𝓔` appearing as the forward and backward families.

## Main results

* `OrientedLines.Discrete.sum_streamPair_eq`: the collection of the coefficients.
* `OrientedLines.Discrete.adjDivFull_streamFull_grad_sub`: the divergence, in terms of those
  differences.
* `OrientedLines.Discrete.adjDivFull_streamFull_grad_of_curl`: the display `(divform)`.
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

end OrientedLines.Discrete
