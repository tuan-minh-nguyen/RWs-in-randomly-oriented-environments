module
public import OrientedLines.Model.MixedMartingale
public import OrientedLines.Model.WalkMean

/-! # The deterministic stopping argument for removal of the corrector -/
@[expose] public section
open MeasureTheory Filter Set Finset
open scoped ENNReal NNReal Topology
namespace OrientedLines
open Discrete Analysis

/-- A nearest-neighbour walk can first leave a cube only at a jump,
at a position no more than one unit beyond each face. -/
theorem exists_first_cube_exit (z : WalkSpace) (S : ℝ≥0) {b : ℝ} (hb : 0≤b)
    (h : ∃ t≤S,∃ i : Axis,b< |(continuousPath 0 z t i:ℝ)|) :
    ∃ t≤S,(∃ i : Axis,b< |(continuousPath 0 z t i:ℝ)|) ∧
      (∀ i : Axis, |(continuousPath 0 z t i:ℝ)|≤b+1) := by
  let c := realizedJumpClock z.1
  let P := fun k : ℕ=>∃ i : Axis,b< |(walkState 0 z.2 k i:ℝ)|
  obtain ⟨t,ht,hx⟩ := h
  have hp : ∃ k,P k := ⟨c.count t,hx⟩
  let k := Nat.find hp
  have hk : P k := Nat.find_spec hp
  have hk₀ : k≠0 := by
    intro h0
    have hh := hk
    rw [h0] at hh
    obtain ⟨i,hi⟩ := hh
    simpa [walkState_zero,not_lt.mpr hb] using hi
  have hkS : k≤c.count t := Nat.find_min' hp hx
  obtain ⟨n,hn⟩ := Nat.exists_eq_succ_of_ne_zero hk₀
  have hnS : n<c.count t := by omega
  let v := (c.jumpTime n).toNNReal
  have hv : (v:ℝ)=c.jumpTime n := Real.coe_toNNReal _ (c.first_pos.trans_le (c.strictMono.monotone (Nat.zero_le n))).le
  have hvt : v≤t := by
    have hh := c.jumpTime_le_of_lt_count hnS
    exact_mod_cast (hv ▸ hh : (v:ℝ)≤(t:ℝ))
  refine ⟨v,hvt.trans ht,?_⟩
  have hcount : c.count v=k := by rw [hv,c.count_jumpTime,hn]
  change P (c.count v) ∧ ∀ i : Axis, |(walkState 0 z.2 (c.count v) i:ℝ)|≤b+1
  rw [hcount]
  refine ⟨hk,?_⟩
  intro i
  have hprev : ¬P n := Nat.find_min hp (by omega)
  have hprev' : |(walkState 0 z.2 n i:ℝ)|≤b := le_of_not_gt fun hh=>hprev ⟨i,hh⟩
  rw [hn,walkState_succ,Pi.add_apply,Int.cast_add]
  exact (abs_add_le _ _).trans (add_le_add hprev' (abs_spatialJump_le (z.2 n) i))

/-- Pathwise removal of a corrector on a cube, provided the compensated
path stays strictly inside a smaller cube. Only oriented components
require correction. For free components the approximation is exact. -/
theorem correctedPath_uniform_error_of_cube
    (z : WalkSpace) (S : ℝ≥0) (a : ℝ) (ha : 0<a) (L ε : ℝ) (hL : 0≤L)
    (hε : 0≤ε) (M : Axis→ℝ≥0→ℝ) (u : Axis→Lattice→ℝ) (D : Axis→ℝ≥0→ℝ)
    (hM : ∀ i t, M i t=(continuousPath 0 z t i:ℝ)+u i (continuousPath 0 z t)-u i 0-D i t)
    (hu : ∀ i x,(∀ j : Axis, |(x j:ℝ)|≤L*a+1)→ |u i x|≤ε*a)
    (hD : ∀ i t,t≤S→ |D i t|≤ε*a)
    (hsmall : ∀ i t,t≤S→ |M i t|≤(L-3*ε)*a) :
    ∀ i t,t≤S→ |(continuousPath 0 z t i:ℝ)-M i t|≤3*ε*a := by
  have herr (i : Axis) (t : ℝ≥0) (ht : t≤S)
      (hx : ∀ j : Axis, |(continuousPath 0 z t j:ℝ)|≤L*a+1) :
      |(continuousPath 0 z t i:ℝ)-M i t|≤3*ε*a := by
    have hu₀ := hu i 0 (by intro j; simp only [Pi.zero_apply,Int.cast_zero,abs_zero]; positivity)
    have h := hu i _ hx
    rw [hM]
    have he : (continuousPath 0 z t i:ℝ)-
          ((continuousPath 0 z t i:ℝ)+u i (continuousPath 0 z t)-u i 0-D i t)=
          (u i 0-u i (continuousPath 0 z t))+D i t := by ring
    rw [he]
    calc
      _≤ |u i 0-u i (continuousPath 0 z t)|+|D i t| := abs_add_le _ _
      _≤ |u i 0|+|u i (continuousPath 0 z t)|+|D i t| := by
        gcongr
        simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (u i 0) (-u i (continuousPath 0 z t))
      _≤ _ := by linarith only [hu₀,h,hD i t ht]
  have hstay : ∀ t≤S,∀ i : Axis, |(continuousPath 0 z t i:ℝ)|≤L*a := by
    by_contra! h
    obtain ⟨t,ht,⟨i,hi⟩,hx⟩ := exists_first_cube_exit z S (mul_nonneg hL ha.le) h
    have he := herr i t ht hx
    have hm := hsmall i t ht
    have habs : |(continuousPath 0 z t i:ℝ)|≤ |(continuousPath 0 z t i:ℝ)-M i t|+|M i t| := by
      simpa only [sub_add_cancel] using abs_add_le ((continuousPath 0 z t i:ℝ)-M i t) (M i t)
    nlinarith only [hi,he,hm,habs]
  intro i t ht
  exact herr i t ht (fun j=>(hstay t ht j).trans (by linarith))

end OrientedLines
