module

public import OrientedLines.Discrete.Energy

/-!
# The relaxed minimiser

The proof of Lemma 4.3 replaces the admissible class of `(energy)` by a larger one: the
solenoidal component is only asked to have zero divergence in the interior, with no
prescribed mean. Writing `Z̄` for the minimiser over that larger class and `Z` for the
minimiser over the original one, the manuscript's `(relaxen)` reads

`𝓔(Z - Z̄) ≤ 𝓔(Z) + 𝓔(W) - 2`,

and the words it rests on are "by orthogonality at the relaxed minimum".

That orthogonality needs no description of the larger class: it is enough that `Z̄`
minimises the energy along the line through `Z̄` and `Z`, which it does whenever that line
stays in the larger class. So this module proves the Euler equation and the Pythagoras
identity for a single direction, and then `(relaxen)` itself, with the comparison
`𝓔(Z̄) + 𝓔(W) ≥ 2` as a hypothesis — that is the inequality `two_dot_le_energy_add` supplies
once `Z̄` is known to pair with `W` as the manuscript records.

## Main results

* `OrientedLines.Discrete.Box.energyBil_eq_zero_of_isMin_line`: the Euler equation along one
  direction.
* `OrientedLines.Discrete.Box.energy_eq_add_of_isMin_line`: the energy of the smaller
  minimiser splits as that of the relaxed one plus that of the difference.
* `OrientedLines.Discrete.Box.energyBil_sub_le`: the display `(relaxen)`.
-/

@[expose] public section

namespace OrientedLines.Discrete

namespace Box

variable {d : ℕ} (U : Box d)

/-- **the Euler equation along one direction**: if the energy does not decrease along the line
through `z` in the direction `v`, the energy form annihilates `v` at `z`. -/
theorem energyBil_eq_zero_of_isMin_line {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    (κ : Site d → Fin d → Fin d → ℝ) {z v : EdgePair d}
    (hmin : ∀ t : ℝ, U.energy σ κ z ≤ U.energy σ κ (z + t • v)) :
    U.energyBil σ κ z v = 0 := by
  by_contra hne
  set c : ℝ := U.energyBil σ κ z v with hc
  set a : ℝ := U.energyBil σ κ v v with ha
  have hanneg : 0 ≤ a := by
    have := U.energy_nonneg (fun x i => (hσ x i).le) κ v
    rwa [energy] at this
  have hkey : ∀ t : ℝ, U.energy σ κ (z + t • v)
      = U.energy σ κ z + 2 * t * c + t ^ 2 * a := by
    intro t
    unfold energy
    simp only [map_add, LinearMap.add_apply, map_smul, LinearMap.smul_apply, smul_eq_mul]
    have hmix : U.energyBil σ κ v z = U.energyBil σ κ z v := U.energyBil_comm σ κ _ _
    rw [hmix, ← hc, ← ha]
    ring
  rcases lt_or_gt_of_ne hne with hcneg | hcpos
  · have ht : (0 : ℝ) < min 1 (-c / (a + 1)) :=
      lt_min one_pos (div_pos (by linarith) (by linarith))
    set t := min 1 (-c / (a + 1)) with htdef
    have hle := hmin t
    rw [hkey t] at hle
    have ht1 : t ≤ 1 := min_le_left _ _
    have ht2 : t ≤ -c / (a + 1) := min_le_right _ _
    have ha1 : (0:ℝ) < a + 1 := by linarith
    have hta : t * (a + 1) ≤ -c := by
      rw [← le_div_iff₀ ha1]
      exact ht2
    nlinarith [sq_nonneg t, ht.le]
  · have ht : (0 : ℝ) < min 1 (c / (a + 1)) :=
      lt_min one_pos (div_pos hcpos (by linarith))
    set t := min 1 (c / (a + 1)) with htdef
    have hle := hmin (-t)
    rw [hkey (-t)] at hle
    have ht1 : t ≤ 1 := min_le_left _ _
    have ht2 : t ≤ c / (a + 1) := min_le_right _ _
    have ha1 : (0:ℝ) < a + 1 := by linarith
    have hta : t * (a + 1) ≤ c := by
      rw [← le_div_iff₀ ha1]
      exact ht2
    nlinarith [sq_nonneg t, ht.le]

/-- **orthogonality at the relaxed minimum**: the energy of `z` is that of the relaxed
minimiser `zbar` plus the energy of their difference. -/
theorem energy_eq_add_of_isMin_line {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    (κ : Site d → Fin d → Fin d → ℝ) {z zbar : EdgePair d}
    (hmin : ∀ t : ℝ, U.energy σ κ zbar ≤ U.energy σ κ (zbar + t • (z - zbar))) :
    U.energy σ κ z = U.energy σ κ zbar + U.energyBil σ κ (z - zbar) (z - zbar) := by
  have heuler := U.energyBil_eq_zero_of_isMin_line hσ κ hmin
  have hz : z = zbar + (z - zbar) := by abel
  have hmix : U.energyBil σ κ (z - zbar) zbar = U.energyBil σ κ zbar (z - zbar) :=
    U.energyBil_comm σ κ _ _
  conv_lhs => rw [hz]
  unfold energy
  simp only [map_add, LinearMap.add_apply]
  rw [hmix, heuler]
  ring

/-- **the display `(relaxen)`**: the energy of the difference between the minimiser and the
relaxed minimiser is at most the gap in the comparison of the two energies. -/
theorem energyBil_sub_le {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    (κ : Site d → Fin d → Fin d → ℝ) {z zbar w : EdgePair d} {c : ℝ}
    (hmin : ∀ t : ℝ, U.energy σ κ zbar ≤ U.energy σ κ (zbar + t • (z - zbar)))
    (hge : c ≤ U.energy σ κ zbar + U.energy σ κ w) :
    U.energyBil σ κ (z - zbar) (z - zbar) ≤ U.energy σ κ z + U.energy σ κ w - c := by
  have h := U.energy_eq_add_of_isMin_line hσ κ hmin
  linarith

end Box

end OrientedLines.Discrete
