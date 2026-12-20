module


public import OrientedLines.Discrete.AdjointExpectedContraction
public import OrientedLines.Model.BoundaryCutoff
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
public import Mathlib.Analysis.Calculus.Deriv.Support
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Normed.Group.Bounded
public import Mathlib.Analysis.Calculus.MeanValue

/-! # Smooth product cutoffs on rectangular slabs. -/

@[expose] public section


namespace OrientedLines

/-- The fixed smooth function used in the slab cutoff. -/
noncomputable def slabProfile : ContDiffBump (1/2:ℝ) where
  rIn := 1/4
  rOut := 3/8
  rIn_pos := by norm_num
  rIn_lt_rOut := by norm_num

theorem slabProfile_nonneg_le_one (x : ℝ) : 0≤slabProfile x ∧ slabProfile x≤1 :=
  ⟨slabProfile.nonneg,slabProfile.le_one⟩

theorem slabProfile_eq_one {x : ℝ} (hx : 1/4≤x) (hy : x≤3/4) : slabProfile x=1 := by
  apply slabProfile.one_of_mem_closedBall
  change dist x (1/2:ℝ)≤1/4
  rw [Real.dist_eq,abs_le]
  constructor <;> linarith

theorem slabProfile_eq_zero {x : ℝ} (hx : x≤0 ∨ 1≤x) : slabProfile x=0 := by
  apply slabProfile.zero_of_le_dist
  change (3/8:ℝ)≤dist x (1/2)
  rw [Real.dist_eq,le_abs]
  rcases hx with h|h
  · right; linarith
  · left; linarith

/-- A uniform bound on the first two derivatives of the single fixed profile. -/
theorem exists_slabProfile_deriv_bounds :
    ∃ C : ℝ,1≤C ∧ (∀ x,|deriv slabProfile x|≤C) ∧ (∀ x,|deriv (deriv slabProfile) x|≤C) := by
  have h₁ : Continuous (deriv slabProfile) := slabProfile.contDiff.continuous_deriv (n:=1) (by norm_num)
  have hcd : ContDiff ℝ 1 (deriv slabProfile) := (contDiff_succ_iff_deriv.mp (slabProfile.contDiff (n:=2))).2.2
  have h₂ := hcd.continuous_deriv_one
  obtain ⟨C₁,hC₁⟩ := h₁.bounded_above_of_compact_support slabProfile.hasCompactSupport.deriv
  obtain ⟨C₂,hC₂⟩ := h₂.bounded_above_of_compact_support slabProfile.hasCompactSupport.deriv.deriv
  exact ⟨max 1 (max C₁ C₂),le_max_left _ _,fun x=>(hC₁ x).trans ((le_max_left _ _).trans (le_max_right _ _)),
    fun x=>(hC₂ x).trans ((le_max_right _ _).trans (le_max_right _ _))⟩

theorem slabProfile_first_diff_le {C : ℝ} (hC : ∀ x,|deriv slabProfile x|≤C)
    (x y : ℝ) : |slabProfile y-slabProfile x|≤C*|y-x| := by
  have hd : Differentiable ℝ slabProfile := slabProfile.contDiff.differentiable (n:=1) (by norm_num)
  have h := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _=>hd z) (fun z _=>hC z) (Set.mem_univ x) (Set.mem_univ y)
  simpa only [Real.norm_eq_abs] using h

theorem slabProfile_diff_variation_le {C : ℝ} (hC : ∀ x,|deriv (deriv slabProfile) x|≤C)
    (x y h : ℝ) :
    |(slabProfile (y+h)-slabProfile y)-(slabProfile (x+h)-slabProfile x)|≤C*|h| * |y-x| := by
  have hd : Differentiable ℝ slabProfile := slabProfile.contDiff.differentiable (n:=1) (by norm_num)
  have hcd : ContDiff ℝ 1 (deriv slabProfile) := (contDiff_succ_iff_deriv.mp (slabProfile.contDiff (n:=2))).2.2
  have hd' := hcd.differentiable (by norm_num)
  have hder (t : ℝ) : |deriv slabProfile (t+h)-deriv slabProfile t|≤C*|h| := by
    have hh := convex_univ.norm_image_sub_le_of_norm_deriv_le
      (fun z _=>hd' z) (fun z _=>hC z) (Set.mem_univ t) (Set.mem_univ (t+h))
    simpa only [Real.norm_eq_abs,add_sub_cancel_left] using hh
  let f := fun t=>slabProfile (t+h)-slabProfile t
  have hf (t : ℝ) : HasDerivAt f (deriv slabProfile (t+h)-deriv slabProfile t) t := by
    have h₁ := (hd (t+h)).hasDerivAt.comp t ((hasDerivAt_id t).add_const h)
    have h₂ := h₁.sub (hd t).hasDerivAt
    rw [mul_one] at h₂
    exact h₂
  have hh := convex_univ.norm_image_sub_le_of_norm_deriv_le
    (fun z _=>(hf z).differentiableAt) (fun z _=>by rw [(hf z).deriv]; exact hder z)
    (Set.mem_univ x) (Set.mem_univ y)
  simpa only [Real.norm_eq_abs,f] using hh

end OrientedLines

namespace OrientedLines.Discrete.Box
open Finset
variable {d : ℕ} (U : Box d)

/-- The fixed product cutoff on a rectangular slab. -/
noncomputable def slabCutoff (x : Site d) : ℝ :=
  ∏ i, slabProfile (((x i:ℝ)-(U.corner i:ℝ))/(U.size i:ℝ))

theorem slabCutoff_nonneg_le_one (x : Site d) : 0≤U.slabCutoff x ∧ U.slabCutoff x≤1 :=
  ⟨prod_nonneg fun _ _=>slabProfile.nonneg,
    prod_le_one (fun _ _=>slabProfile.nonneg) (fun _ _=>slabProfile.le_one)⟩

theorem slabCutoff_eq_one (x : Site d)
    (hx : ∀ i, 1/4≤((x i:ℝ)-(U.corner i:ℝ))/(U.size i:ℝ) ∧
      ((x i:ℝ)-(U.corner i:ℝ))/(U.size i:ℝ)≤3/4) : U.slabCutoff x=1 := by
  unfold slabCutoff
  exact Finset.prod_eq_one fun i _=>slabProfile_eq_one (hx i).1 (hx i).2

theorem slabCutoff_eq_zero (x : Site d) (hsize : ∀ i,0<U.size i)
    (hx : ∃ i, x i≤U.corner i ∨ U.corner i+(U.size i:ℤ)≤x i) : U.slabCutoff x=0 := by
  obtain ⟨i,hi⟩ := hx
  unfold slabCutoff
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  apply slabProfile_eq_zero
  have hs : (0:ℝ)<U.size i := by exact_mod_cast hsize i
  rcases hi with h|h
  · left
    exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast h)) hs.le
  · right
    rw [le_div_iff₀ hs]
    have hh : (U.corner i:ℝ)+(U.size i:ℝ)≤(x i:ℝ) := by exact_mod_cast h
    linarith

theorem grad_slabCutoff_eq (x : Site d) (i : Fin d) :
    grad U.slabCutoff x i =
      (slabProfile (((x i:ℝ)-(U.corner i:ℝ))/(U.size i:ℝ)+1/(U.size i:ℝ))-
        slabProfile (((x i:ℝ)-(U.corner i:ℝ))/(U.size i:ℝ))) *
        ∏ j∈({i}:Finset (Fin d))ᶜ, slabProfile (((x j:ℝ)-(U.corner j:ℝ))/(U.size j:ℝ)) := by
  classical
  unfold grad slabCutoff
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  rw [show (Finset.univ.erase i : Finset (Fin d))=({i}:Finset (Fin d))ᶜ by ext j; simp]
  have hp :
      (∏ j∈({i}:Finset (Fin d))ᶜ,
        slabProfile (((((x+unit i) j:ℤ):ℝ)-(U.corner j:ℝ))/(U.size j:ℝ))) =
      ∏ j∈({i}:Finset (Fin d))ᶜ,
        slabProfile (((x j:ℝ)-(U.corner j:ℝ))/(U.size j:ℝ)) := by
    apply Finset.prod_congr rfl
    intro j hj
    have hn : j≠i := by simpa using hj
    simp [Pi.add_apply,unit_of_ne hn]
  rw [hp]
  have harg : ((((x+unit i) i:ℤ):ℝ)-(U.corner i:ℝ))/(U.size i:ℝ)=
      ((x i:ℝ)-(U.corner i:ℝ))/(U.size i:ℝ)+1/(U.size i:ℝ) := by
    simp [Pi.add_apply]
    ring
  rw [harg]
  ring

theorem abs_grad_slabCutoff_le {C : ℝ} (hC : 0≤C)
    (hder : ∀ x,|deriv slabProfile x|≤C) (x : Site d) (i : Fin d) (hi : 0<U.size i) :
    |grad U.slabCutoff x i|≤C/(U.size i:ℝ) := by
  rw [U.grad_slabCutoff_eq x i,abs_mul]
  have hs : (0:ℝ)<U.size i := by exact_mod_cast hi
  have h := slabProfile_first_diff_le hder
    (((x i:ℝ)-(U.corner i:ℝ))/(U.size i:ℝ))
    (((x i:ℝ)-(U.corner i:ℝ))/(U.size i:ℝ)+1/(U.size i:ℝ))
  rw [add_sub_cancel_left,abs_of_nonneg (by positivity : 0≤1/(U.size i:ℝ))] at h
  have hp : 0≤∏ j∈({i}:Finset (Fin d))ᶜ,slabProfile (((x j:ℝ)-(U.corner j:ℝ))/(U.size j:ℝ)) :=
    prod_nonneg fun _ _=>slabProfile.nonneg
  rw [abs_of_nonneg hp]
  have hp' : (∏ j∈({i}:Finset (Fin d))ᶜ,slabProfile (((x j:ℝ)-(U.corner j:ℝ))/(U.size j:ℝ)))≤1 :=
    prod_le_one (fun _ _=>slabProfile.nonneg) (fun _ _=>slabProfile.le_one)
  calc
    _ ≤ (C*(1/(U.size i:ℝ)))*1 := mul_le_mul h hp' hp (by positivity)
    _ = _ := by ring


/-- Variation of a cutoff gradient between two edge base points in a slab. -/
theorem abs_grad_slabCutoff_sub_le {C ρ : ℝ} (hC : 0≤C) (hρ : 0≤ρ)
    (hder : ∀ x,|deriv slabProfile x|≤C)
    (hder₂ : ∀ x,|deriv (deriv slabProfile) x|≤C)
    (x y : Site d) (i : Fin d) (hi : 0<U.size i)
    (hxy : ∀ j, |(x j:ℝ)-(y j:ℝ)|/(U.size j:ℝ)≤ρ) :
    |grad U.slabCutoff x i-grad U.slabCutoff y i|≤
      (C*(1+(d:ℝ)*C)*ρ)/(U.size i:ℝ) := by
  classical
  let t (z : Site d) (j : Fin d) := ((z j:ℝ)-(U.corner j:ℝ))/(U.size j:ℝ)
  let A (z : Site d) := slabProfile (t z i+1/(U.size i:ℝ))-slabProfile (t z i)
  let B (z : Site d) := ∏ j∈({i}:Finset (Fin d))ᶜ,slabProfile (t z j)
  have hs : (0:ℝ)<U.size i := by exact_mod_cast hi
  have ht (j : Fin d) : |t x j-t y j|≤ρ := by
    unfold t
    rw [← sub_div,show (x j:ℝ)-(U.corner j:ℝ)-((y j:ℝ)-(U.corner j:ℝ))=(x j:ℝ)-(y j:ℝ) by ring,
      abs_div,abs_of_nonneg (Nat.cast_nonneg (U.size j) : (0:ℝ)≤U.size j)]
    exact hxy j
  have hA (z : Site d) : |A z|≤C/(U.size i:ℝ) := by
    have h := slabProfile_first_diff_le hder (t z i) (t z i+1/(U.size i:ℝ))
    rw [add_sub_cancel_left,abs_of_nonneg (by positivity : 0≤1/(U.size i:ℝ))] at h
    simpa only [A,mul_one_div] using h
  have hAA : |A x-A y|≤C/(U.size i:ℝ)*ρ := by
    have h := slabProfile_diff_variation_le hder₂ (t y i) (t x i) (1/(U.size i:ℝ))
    rw [abs_of_nonneg (by positivity : 0≤1/(U.size i:ℝ)),mul_one_div] at h
    exact h.trans (mul_le_mul_of_nonneg_left (ht i) (by positivity))
  have hB (z : Site d) : |B z|≤1 := by
    unfold B
    rw [abs_of_nonneg (prod_nonneg fun _ _=>slabProfile.nonneg)]
    exact prod_le_one (fun _ _=>slabProfile.nonneg) (fun _ _=>slabProfile.le_one)
  have hBB : |B x-B y|≤(d:ℝ)*C*ρ := by
    have h := OrientedLines.Discrete.abs_prod_sub_prod_le
      (({i}:Finset (Fin d))ᶜ) (fun j=>slabProfile (t x j)) (fun j=>slabProfile (t y j))
      (C*ρ) (mul_nonneg hC hρ) (fun _ _=>⟨slabProfile.nonneg,slabProfile.le_one⟩)
      (fun _ _=>⟨slabProfile.nonneg,slabProfile.le_one⟩)
      (fun j _=>(slabProfile_first_diff_le hder (t y j) (t x j)).trans
        (mul_le_mul_of_nonneg_left (ht j) hC))
    have hc : ((({i}:Finset (Fin d))ᶜ).card:ℝ)≤d := by
      exact_mod_cast (Finset.card_le_univ (({i}:Finset (Fin d))ᶜ)).trans_eq (Fintype.card_fin d)
    exact h.trans (by rw [mul_assoc]; gcongr)
  rw [U.grad_slabCutoff_eq x i,U.grad_slabCutoff_eq y i]
  change |A x*B x-A y*B y|≤_
  calc
    _ ≤ |A x| * |B x-B y| + |A x-A y| * |B y| := by
      simpa only [smul_eq_mul,Real.norm_eq_abs] using norm_smul_sub_smul_le (A x) (A y) (B x) (B y)
    _ ≤ (C/(U.size i:ℝ))*((d:ℝ)*C*ρ)+(C/(U.size i:ℝ)*ρ)*1 :=
      add_le_add (mul_le_mul (hA x) hBB (abs_nonneg _) (by positivity))
        (mul_le_mul hAA (hB y) (abs_nonneg _) (by positivity))
    _ = _ := by ring

theorem slabCutoff_mem_zeroBoundary (hsize : ∀ i,0<U.size i) :
    U.slabCutoff∈U.zeroBoundary := by
  rw [U.mem_zeroBoundary]
  intro x hx
  apply U.slabCutoff_eq_zero x hsize
  rw [U.mem_interior] at hx
  by_contra h
  apply hx
  intro i
  have hh := not_exists.mp h i
  exact ⟨lt_of_not_ge (fun h₁=>hh (Or.inl h₁)),lt_of_not_ge (fun h₂=>hh (Or.inr h₂))⟩

/-- A weighted edge mean lies within the oscillation bound of any value on its edges. -/
theorem abs_sub_edgeMean_le_of_oscillation (hsize : ∀ j,0<U.size j)
    (F : Site d→Fin d→ℝ) (x : Site d) (i : Fin d) (D : ℝ)
    (hD : ∀ y∈U.edgeSet i,|F x i-F y i|≤D) :
    |F x i-U.edgeMean F i|≤D := by
  have hmean := U.edgeMean_of_const hsize (F:=fun _ _=>F x i) i (fun _=>rfl)
  have hlo := U.edgeMean_of_const hsize (F:=fun _ _=>-D) i (fun _=>rfl)
  have hhi := U.edgeMean_of_const hsize (F:=fun _ _=>D) i (fun _=>rfl)
  rw [abs_le]
  constructor
  · have h := U.edgeMean_mono (F:=fun _ _=>-D) (G:=(fun _ _=>F x i)-F) i
      (fun y hy=>(abs_le.mp (hD y hy)).1)
    rwa [hlo,U.edgeMean_sub,hmean] at h
  · have h := U.edgeMean_mono (G:=fun _ _=>D) (F:=(fun _ _=>F x i)-F) i
      (fun y hy=>(abs_le.mp (hD y hy)).2)
    rwa [hhi,U.edgeMean_sub,hmean] at h

theorem abs_grad_slabCutoff_sub_edgeMean_le (Q : Box d)
    (hsize : ∀ j,0<Q.size j) {C ρ : ℝ} (hC : 0≤C) (hρ : 0≤ρ)
    (hder : ∀ x,|deriv slabProfile x|≤C) (hder₂ : ∀ x,|deriv (deriv slabProfile) x|≤C)
    (x : Site d) (i : Fin d) (hx : (x,i)∈Q.edges) (hi : 0<U.size i)
    (hq : ∀ j,(Q.size j:ℝ)/(U.size j:ℝ)≤ρ) :
    |grad U.slabCutoff x i-Q.edgeMean (grad U.slabCutoff) i|≤
      (C*(1+(d:ℝ)*C)*ρ)/(U.size i:ℝ) := by
  apply Q.abs_sub_edgeMean_le_of_oscillation hsize
  intro y hy
  apply U.abs_grad_slabCutoff_sub_le hC hρ hder hder₂ x y i hi
  intro j
  have hx' := Q.mem_vertices.mp (Q.mem_edges.mp hx).1 j
  have hy' := Q.mem_vertices.mp (Q.mem_edgeSet_iff.mp hy).1 j
  have h₁ : |(x j:ℝ)-(y j:ℝ)|≤(Q.size j:ℝ) := by
    have hxL : (Q.corner j:ℝ)≤x j := by exact_mod_cast hx'.1
    have hxR : (x j:ℝ)≤(Q.corner j:ℝ)+(Q.size j:ℝ) := by exact_mod_cast hx'.2
    have hyL : (Q.corner j:ℝ)≤y j := by exact_mod_cast hy'.1
    have hyR : (y j:ℝ)≤(Q.corner j:ℝ)+(Q.size j:ℝ) := by exact_mod_cast hy'.2
    rw [abs_le]
    constructor <;> linarith
  exact (div_le_div_of_nonneg_right h₁ (Nat.cast_nonneg _)).trans (hq j)

end OrientedLines.Discrete.Box
