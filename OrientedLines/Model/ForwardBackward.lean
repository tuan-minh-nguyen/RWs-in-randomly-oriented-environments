module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.LinearCombination

/-!
# The drift identity behind the forward-backward decomposition

Section 6.1 writes an additive functional as the sum of a forward and a backward martingale:

> Adding the two martingales and applying `p_k + p_{-k}∘τ_k = 1`, we have
> `∫₀^t ∇*V(η_s) ds = M_t^V + M̂_S^V - M̂_{(S-t)-}^V`.

The jump sums of the two compensated martingales cancel, so what has to be checked is that
their drifts add to the divergence of the current. That check is the identity proved here: it
is pointwise and algebraic, and uses only that the rates in each direction and its reverse add
to one along the corresponding shift, which is the doubly stochastic condition of Section 2.1.

The martingales themselves, their brackets and the exponential estimate that follows are not
proved here.

## Main results

* `OrientedLines.Model.forward_add_backward_drift`: the two drifts add to the divergence.
-/

@[expose] public section

namespace OrientedLines.Model

open Finset

/-- **the drift identity**: the forward compensator `∑_j [p_{e_j}V_j - p_{-e_j}V_j∘τ_{-e_j}]`
and the backward one `∑_j [(p_{-e_j}∘τ_{e_j})V_j - (p_{e_j}∘τ_{-e_j})V_j∘τ_{-e_j}]` add to the
discrete divergence `∑_j [V_j - V_j∘τ_{-e_j}]`, because the two rates along each coordinate
line add to one. -/
theorem forward_add_backward_drift {Ω : Type*} {d : ℕ}
    (fwd bwd : Fin d → Ω → Ω) (pf pb : Fin d → Ω → ℝ) (V : Fin d → Ω → ℝ)
    (hf : ∀ j ω, pf j ω + pb j (fwd j ω) = 1)
    (hb : ∀ j ω, pb j ω + pf j (bwd j ω) = 1) (ω : Ω) :
    (∑ j, (pf j ω * V j ω - pb j ω * V j (bwd j ω)))
        + ∑ j, (pb j (fwd j ω) * V j ω - pf j (bwd j ω) * V j (bwd j ω))
      = ∑ j, (V j ω - V j (bwd j ω)) := by
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  linear_combination V j ω * hf j ω - V j (bwd j ω) * hb j ω

end OrientedLines.Model
