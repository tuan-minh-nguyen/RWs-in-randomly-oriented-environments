module

public import OrientedLines.Path.Skorokhod

/-!
# First properties of `J₁` convergence

These lemmas were written and checked by the independent audit of the statement of
Theorem 1.1 (17 December 2026).
-/

@[expose] public section

open Filter Set OrientedLines OrientedLines.SkorokhodSpace
open scoped NNReal ENNReal Topology

namespace OrientedLines

variable {E : Type*} [PseudoEMetricSpace E]

/-- Sanity 1: `J₁` convergence forces convergence of the initial values
(an increasing bijection of `[0,∞)` fixes `0`). Hence the topology is not indiscrete. -/
theorem tendsto_eval_zero {x : SkorokhodSpace E} {y : ℕ → SkorokhodSpace E}
    (h : x.IsJ1Limit y) : Tendsto (fun n => y n 0) atTop (𝓝 (x 0)) := by
  obtain ⟨e, he⟩ := h
  rw [EMetric.tendsto_nhds]
  intro ε hε
  filter_upwards [he 0 ε hε] with n hn
  have h0 : e n 0 = 0 := by
    have := (e n).map_bot
    simpa using this
  have := hn.2 0 le_rfl
  rw [h0] at this
  rwa [edist_comm]

/-- Sanity 2: if the limit path is continuous, `J₁` convergence implies pointwise
convergence at every time. -/
theorem tendsto_eval_of_continuous {x : SkorokhodSpace E} {y : ℕ → SkorokhodSpace E}
    (h : x.IsJ1Limit y) (hx : Continuous x.toFun) (t : ℝ≥0) :
    Tendsto (fun n => y n t) atTop (𝓝 (x t)) := by
  obtain ⟨e, he⟩ := h
  rw [EMetric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := ENNReal.half_pos hε.ne'
  obtain ⟨δ, hδ, hcont⟩ := EMetric.continuousAt_iff.mp hx.continuousAt (ε / 2) hε2
  have hmin : 0 < min δ (min (ε / 2) 1) := lt_min hδ (lt_min hε2 one_pos)
  filter_upwards [he (t + 1) _ hmin] with n hn
  set s := (e n).symm t with hs
  have hes : e n s = t := (e n).apply_symm_apply t
  have h1 : edist t s < min δ (min (ε / 2) 1) := by
    have := hn.1 s
    rwa [hes] at this
  have hsδ : edist s t < δ := by
    rw [edist_comm]; exact lt_of_lt_of_le h1 (min_le_left _ _)
  have hs1 : edist s t < 1 := by
    rw [edist_comm]
    exact lt_of_lt_of_le h1 ((min_le_right _ _).trans (min_le_right _ _))
  have hsle : s ≤ t + 1 := by
    rw [edist_nndist] at hs1
    have h2 : nndist s t < 1 := by exact_mod_cast hs1
    have h3 : |(s : ℝ) - (t : ℝ)| < 1 := by
      have : dist s t < 1 := by
        rw [dist_nndist]; exact_mod_cast h2
      simpa [NNReal.dist_eq] using this
    have h4 : (s : ℝ) ≤ t + 1 := by
      have := abs_lt.mp h3
      linarith [this.2]
    exact_mod_cast h4
  have hxy : edist (x s) (y n (e n s)) < min δ (min (ε / 2) 1) := hn.2 s hsle
  rw [hes] at hxy
  have hxy' : edist (x s) (y n t) < ε / 2 :=
    lt_of_lt_of_le hxy ((min_le_right _ _).trans (min_le_left _ _))
  have hxx : edist (x s) (x t) < ε / 2 := hcont hsδ
  calc edist (y n t) (x t) ≤ edist (y n t) (x s) + edist (x s) (x t) := edist_triangle _ _ _
    _ < ε / 2 + ε / 2 := by
        rw [edist_comm (y n t)]
        exact ENNReal.add_lt_add hxy' hxx
    _ = ε := ENNReal.add_halves ε

/-- Sanity 3: evaluation at time `0` is continuous for the topology of the candidate. -/
theorem continuous_eval_zero : Continuous (fun x : SkorokhodSpace E => x 0) := by
  rw [continuous_def]
  intro U hU
  rw [SkorokhodSpace.isOpen_iff]
  intro x hx y hy
  exact (tendsto_eval_zero hy).eventually (hU.mem_nhds hx)

end OrientedLines
