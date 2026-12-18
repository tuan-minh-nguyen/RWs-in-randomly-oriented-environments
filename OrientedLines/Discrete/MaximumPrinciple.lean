module

public import OrientedLines.Discrete.Subspaces

/-!
# The discrete maximum principle

Lemma 4.3 and Proposition 5.1 bound the minimizing potentials by the maximum principle: the
comparison functions solve scalar equations whose off-diagonal jump rates are nonnegative, so
after subtracting an affine value at a corner they are controlled by their boundary values.

The principle proved here is the weak one, for an operator

`(L h)(x) = ∑_i [ c_i(x) (h(x+e_i) - h(x)) + c_i^-(x) (h(x-e_i) - h(x)) ]`

with nonnegative coefficients. If `L h ≥ 0` at every interior vertex then `h` attains its
maximum over the cell at a vertex that is not interior, provided one coefficient is strictly
positive — enough to leave any interior vertex in a fixed direction.

No connectivity argument and no induction is needed. Among the vertices where the maximum is
attained, take one whose coordinate in that direction is largest. If it were interior, every
term of `L h` there would be nonpositive while their sum is nonnegative, so each would vanish;
the strictly positive coefficient would then force the neighbour one step further in that
direction to attain the maximum too, and its coordinate is larger.

## Main results

* `OrientedLines.Discrete.Box.exists_notMem_interior_isMaxOn`: the maximum is attained off the
  interior.
* `OrientedLines.Discrete.Box.le_of_notMem_interior_le`: hence a bound on the boundary values
  bounds the function.
* `OrientedLines.Discrete.Box.abs_le_of_notMem_interior_abs_le`: for a solution, the two-sided
  bound, which is the form `‖u‖_∞ ≤ …` the manuscript uses.
* `OrientedLines.Discrete.Box.abs_sub_affine_le_of_notMem_interior`: the same after
  subtracting an affine function, which a balanced operator annihilates — the manuscript's
  "after subtraction of the affine value at a corner".
-/

@[expose] public section

namespace OrientedLines.Discrete

namespace Box

variable {d : ℕ} (U : Box d)

/-- the operator of the maximum principle -/
noncomputable def jumpOp (c cm : Site d → Fin d → ℝ) (h : Site d → ℝ) (x : Site d) : ℝ :=
  ∑ i, (c x i * (h (x + unit i) - h x) + cm x i * (h (x - unit i) - h x))

/-- **the discrete maximum principle**: a function whose jump operator is nonnegative in the
interior attains its maximum over the cell at a vertex that is not interior. -/
theorem exists_notMem_interior_isMaxOn (hne : U.vertices.Nonempty)
    {h : Site d → ℝ} {c cm : Site d → Fin d → ℝ} (i₀ : Fin d)
    (hc : ∀ x i, 0 ≤ c x i) (hcm : ∀ x i, 0 ≤ cm x i)
    (hpos : ∀ x ∈ U.interior, 0 < c x i₀)
    (hL : ∀ x ∈ U.interior, 0 ≤ jumpOp c cm h x) :
    ∃ x ∈ U.vertices, x ∉ U.interior ∧ ∀ y ∈ U.vertices, h y ≤ h x := by
  classical
  obtain ⟨x₀, hx₀mem, hx₀max⟩ := U.vertices.exists_max_image h hne
  set S := U.vertices.filter (fun x => h x = h x₀) with hS
  have hSne : S.Nonempty := ⟨x₀, by simp [hS, hx₀mem]⟩
  obtain ⟨x, hxS, hxmax⟩ := S.exists_max_image (fun x => x i₀) hSne
  have hxmem : x ∈ U.vertices := (Finset.mem_filter.1 hxS).1
  have hxM : h x = h x₀ := (Finset.mem_filter.1 hxS).2
  have hle : ∀ y ∈ U.vertices, h y ≤ h x := fun y hy => by rw [hxM]; exact hx₀max y hy
  refine ⟨x, hxmem, ?_, hle⟩
  intro hxint
  -- every term of the operator is nonpositive at a maximiser
  have hterm : ∀ i : Fin d,
      c x i * (h (x + unit i) - h x) + cm x i * (h (x - unit i) - h x) ≤ 0 := by
    intro i
    have h1 : h (x + unit i) - h x ≤ 0 :=
      sub_nonpos.2 (hle _ (U.add_unit_mem_vertices hxint i))
    have h2 : h (x - unit i) - h x ≤ 0 :=
      sub_nonpos.2 (hle _ (U.sub_unit_mem_vertices hxint i))
    have e1 : c x i * (h (x + unit i) - h x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hc x i) h1
    have e2 : cm x i * (h (x - unit i) - h x) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hcm x i) h2
    linarith
  -- so they all vanish
  have hsum0 : jumpOp c cm h x = 0 :=
    le_antisymm (Finset.sum_nonpos fun i _ => hterm i) (hL x hxint)
  have hi₀ := (Finset.sum_eq_zero_iff_of_nonpos fun i _ => hterm i).1 hsum0 i₀
    (Finset.mem_univ i₀)
  -- the strictly positive coefficient forces the next vertex to attain the maximum
  have h1 : h (x + unit i₀) - h x ≤ 0 :=
    sub_nonpos.2 (hle _ (U.add_unit_mem_vertices hxint i₀))
  have h2 : h (x - unit i₀) - h x ≤ 0 :=
    sub_nonpos.2 (hle _ (U.sub_unit_mem_vertices hxint i₀))
  have e2 : cm x i₀ * (h (x - unit i₀) - h x) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (hcm x i₀) h2
  have e1 : c x i₀ * (h (x + unit i₀) - h x) = 0 := by
    have e1' : c x i₀ * (h (x + unit i₀) - h x) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hc x i₀) h1
    linarith
  have hnext : h (x + unit i₀) = h x₀ := by
    have := (mul_eq_zero.1 e1).resolve_left (ne_of_gt (hpos x hxint))
    rw [← hxM]
    linarith
  have hmemS : x + unit i₀ ∈ S := by
    rw [hS, Finset.mem_filter]
    exact ⟨U.add_unit_mem_vertices hxint i₀, hnext⟩
  have := hxmax _ hmemS
  rw [show (x + unit i₀) i₀ = x i₀ + 1 by simp [unit_self]] at this
  omega

/-- hence a bound on the vertices that are not interior bounds the function on the cell. -/
theorem le_of_notMem_interior_le (hne : U.vertices.Nonempty)
    {h : Site d → ℝ} {c cm : Site d → Fin d → ℝ} (i₀ : Fin d) {m : ℝ}
    (hc : ∀ x i, 0 ≤ c x i) (hcm : ∀ x i, 0 ≤ cm x i)
    (hpos : ∀ x ∈ U.interior, 0 < c x i₀)
    (hL : ∀ x ∈ U.interior, 0 ≤ jumpOp c cm h x)
    (hbd : ∀ x ∈ U.vertices, x ∉ U.interior → h x ≤ m) :
    ∀ y ∈ U.vertices, h y ≤ m := by
  obtain ⟨x, hxmem, hxint, hxmax⟩ :=
    U.exists_notMem_interior_isMaxOn hne i₀ hc hcm hpos hL
  exact fun y hy => le_trans (hxmax y hy) (hbd x hxmem hxint)

theorem jumpOp_neg (c cm : Site d → Fin d → ℝ) (h : Site d → ℝ) (x : Site d) :
    jumpOp c cm (fun y => -h y) x = -jumpOp c cm h x := by
  rw [jumpOp, jumpOp, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **the discrete minimum principle**, the maximum principle for `-h`. -/
theorem exists_notMem_interior_isMinOn (hne : U.vertices.Nonempty)
    {h : Site d → ℝ} {c cm : Site d → Fin d → ℝ} (i₀ : Fin d)
    (hc : ∀ x i, 0 ≤ c x i) (hcm : ∀ x i, 0 ≤ cm x i)
    (hpos : ∀ x ∈ U.interior, 0 < c x i₀)
    (hL : ∀ x ∈ U.interior, jumpOp c cm h x ≤ 0) :
    ∃ x ∈ U.vertices, x ∉ U.interior ∧ ∀ y ∈ U.vertices, h x ≤ h y := by
  obtain ⟨x, hxmem, hxint, hxmax⟩ :=
    U.exists_notMem_interior_isMaxOn hne (h := fun y => -h y) i₀ hc hcm hpos
      (fun x hx => by rw [jumpOp_neg]; linarith [hL x hx])
  exact ⟨x, hxmem, hxint, fun y hy => by linarith [hxmax y hy]⟩

/-- **the two-sided bound** for a solution of the jump equation: it is controlled on the cell
by its values at the vertices that are not interior. -/
theorem abs_le_of_notMem_interior_abs_le (hne : U.vertices.Nonempty)
    {h : Site d → ℝ} {c cm : Site d → Fin d → ℝ} (i₀ : Fin d) {m : ℝ}
    (hc : ∀ x i, 0 ≤ c x i) (hcm : ∀ x i, 0 ≤ cm x i)
    (hpos : ∀ x ∈ U.interior, 0 < c x i₀)
    (hL : ∀ x ∈ U.interior, jumpOp c cm h x = 0)
    (hbd : ∀ x ∈ U.vertices, x ∉ U.interior → |h x| ≤ m) :
    ∀ y ∈ U.vertices, |h y| ≤ m := by
  intro y hy
  have hup : h y ≤ m :=
    U.le_of_notMem_interior_le hne i₀ hc hcm hpos (fun x hx => (hL x hx).ge)
      (fun x hxm hxi => le_trans (le_abs_self _) (hbd x hxm hxi)) y hy
  obtain ⟨x, hxmem, hxint, hxmin⟩ :=
    U.exists_notMem_interior_isMinOn hne i₀ hc hcm hpos (fun x hx => (hL x hx).le)
  have hlow : -m ≤ h y := by
    have := hxmin y hy
    have hb := hbd x hxmem hxint
    have := abs_le.1 hb
    linarith [this.1]
  exact abs_le.2 ⟨hlow, hup⟩

/-! ### Subtracting an affine function -/

theorem jumpOp_sub (c cm : Site d → Fin d → ℝ) (h g : Site d → ℝ) (x : Site d) :
    jumpOp c cm (fun y => h y - g y) x = jumpOp c cm h x - jumpOp c cm g x := by
  rw [jumpOp, jumpOp, jumpOp, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- an affine function grows by `p i` along a step in the direction `i`. -/
theorem affine_add_unit (p : Fin d → ℝ) (c₀ : ℝ) (y : Site d) (i : Fin d) :
    (∑ m, p m * (((y + unit i) m : ℤ) : ℝ)) + c₀
      = ((∑ m, p m * ((y m : ℤ) : ℝ)) + c₀) + p i := by
  have key : ∀ m ∈ Finset.univ,
      p m * (((y + unit i) m : ℤ) : ℝ) - p m * ((y m : ℤ) : ℝ)
        = if m = i then p i else 0 := by
    intro m _
    have hu : (y + unit i) m = y m + (if m = i then 1 else 0) := by
      simp [unit, Pi.single_apply, eq_comm]
    rw [hu]
    rcases eq_or_ne m i with rfl | hmi
    · have h1 : (if m = m then (1:ℤ) else 0) = 1 := if_pos rfl
      have h2 : (if m = m then p m else 0) = p m := if_pos rfl
      rw [h1, h2]
      push_cast
      ring
    · rw [if_neg hmi, if_neg hmi]
      push_cast
      ring
  have hsum : (∑ m, p m * (((y + unit i) m : ℤ) : ℝ)) - ∑ m, p m * ((y m : ℤ) : ℝ) = p i := by
    rw [← Finset.sum_sub_distrib, Finset.sum_congr rfl key]
    simp
  linarith

/-- **a balanced jump operator annihilates the affine functions**. -/
theorem jumpOp_affine (c : Site d → Fin d → ℝ) (p : Fin d → ℝ) (c₀ : ℝ) (x : Site d) :
    jumpOp c c (fun y => (∑ m, p m * ((y m : ℤ) : ℝ)) + c₀) x = 0 := by
  refine Finset.sum_eq_zero fun i _ => ?_
  have hplus := affine_add_unit p c₀ x i
  have hminus := affine_add_unit p c₀ (x - unit i) i
  rw [sub_add_cancel] at hminus
  have e1 : (∑ m, p m * (((x + unit i) m : ℤ) : ℝ)) + c₀
      - ((∑ m, p m * ((x m : ℤ) : ℝ)) + c₀) = p i := by linarith [hplus]
  have e2 : (∑ m, p m * (((x - unit i) m : ℤ) : ℝ)) + c₀
      - ((∑ m, p m * ((x m : ℤ) : ℝ)) + c₀) = -p i := by linarith [hminus]
  show c x i * ((∑ m, p m * (((x + unit i) m : ℤ) : ℝ)) + c₀
      - ((∑ m, p m * ((x m : ℤ) : ℝ)) + c₀))
    + c x i * ((∑ m, p m * (((x - unit i) m : ℤ) : ℝ)) + c₀
      - ((∑ m, p m * ((x m : ℤ) : ℝ)) + c₀)) = 0
  rw [e1, e2]
  ring

/-- **the maximum principle after subtracting an affine function**: a solution of a balanced
jump equation differs from an affine function, on the whole cell, by at most what it does at
the vertices that are not interior. -/
theorem abs_sub_affine_le_of_notMem_interior (hne : U.vertices.Nonempty)
    {h : Site d → ℝ} {c : Site d → Fin d → ℝ} (i₀ : Fin d) {m : ℝ}
    (p : Fin d → ℝ) (c₀ : ℝ)
    (hc : ∀ x i, 0 ≤ c x i) (hpos : ∀ x ∈ U.interior, 0 < c x i₀)
    (hL : ∀ x ∈ U.interior, jumpOp c c h x = 0)
    (hbd : ∀ x ∈ U.vertices, x ∉ U.interior →
      |h x - ((∑ m, p m * ((x m : ℤ) : ℝ)) + c₀)| ≤ m) :
    ∀ y ∈ U.vertices, |h y - ((∑ m, p m * ((y m : ℤ) : ℝ)) + c₀)| ≤ m := by
  refine U.abs_le_of_notMem_interior_abs_le hne i₀ hc hc hpos (fun x hx => ?_) hbd
  rw [jumpOp_sub, hL x hx, jumpOp_affine, sub_zero]

end Box

end OrientedLines.Discrete
