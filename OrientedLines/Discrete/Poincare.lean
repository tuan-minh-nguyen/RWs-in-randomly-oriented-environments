module

public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Data.Real.Basic
public import Mathlib.Tactic.Ring
public import OrientedLines.Discrete.Subspaces

/-!
# The one-dimensional discrete Poincaré inequality

Lemma 4.3 and Proposition 5.2 bound the minimizing potentials by "zero-boundary Poincaré",
applied along the lines of a cell. The content of that inequality is one-dimensional: a
sequence vanishing at one end is controlled by its increments, by telescoping and
Cauchy–Schwarz.

That is what this module proves, in the two forms the application needs: the pointwise bound
on a single value, and the bound on the sum of the squares along the whole line.

## Main results

* `OrientedLines.Discrete.sq_le_mul_sum_sq`: `|f n|² ≤ N ∑_{t<N} |f(t+1) - f(t)|²`.
* `OrientedLines.Discrete.sum_sq_le_mul_sum_sq`: the same summed along the line.
* `OrientedLines.Discrete.Box.sum_vertices_eq_sum_lowerFace`: a sum over the vertices of a
  cell splits along the lines in a fixed direction.
* `OrientedLines.Discrete.Box.sum_sq_le_of_zeroBoundary`: hence the inequality on a cell, with
  the square of the side length in that direction.
-/

@[expose] public section

namespace OrientedLines.Discrete

/-- **the one-dimensional discrete Poincaré inequality**: a sequence vanishing at `0` is
bounded at every point of `[0,N]` by the sum of the squares of its increments, by telescoping
and Cauchy–Schwarz. -/
theorem sq_le_mul_sum_sq {f : ℕ → ℝ} (hf : f 0 = 0) {n N : ℕ} (hn : n ≤ N) :
    (f n) ^ 2 ≤ (N : ℝ) * ∑ t ∈ Finset.range N, (f (t + 1) - f t) ^ 2 := by
  have htel : f n = ∑ t ∈ Finset.range n, (f (t + 1) - f t) := by
    rw [Finset.sum_range_sub, hf, sub_zero]
  have hcs : (∑ t ∈ Finset.range n, (f (t + 1) - f t)) ^ 2
      ≤ (n : ℝ) * ∑ t ∈ Finset.range n, (f (t + 1) - f t) ^ 2 := by
    simpa using sq_sum_le_card_mul_sum_sq (s := Finset.range n)
      (f := fun t => f (t + 1) - f t)
  have hmono : (∑ t ∈ Finset.range n, (f (t + 1) - f t) ^ 2)
      ≤ ∑ t ∈ Finset.range N, (f (t + 1) - f t) ^ 2 :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hn)
      (fun t _ _ => sq_nonneg _)
  have hnn : (0:ℝ) ≤ ∑ t ∈ Finset.range n, (f (t + 1) - f t) ^ 2 :=
    Finset.sum_nonneg fun t _ => sq_nonneg _
  have hcast : (n : ℝ) ≤ (N : ℝ) := by exact_mod_cast hn
  have hnnn : (0:ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  calc (f n) ^ 2 = (∑ t ∈ Finset.range n, (f (t + 1) - f t)) ^ 2 := by rw [htel]
    _ ≤ (n : ℝ) * ∑ t ∈ Finset.range n, (f (t + 1) - f t) ^ 2 := hcs
    _ ≤ (N : ℝ) * ∑ t ∈ Finset.range N, (f (t + 1) - f t) ^ 2 := by
        exact mul_le_mul hcast hmono hnn (le_trans hnnn hcast)

/-- **the same summed along the line**, which is the form in which the inequality enters an
energy estimate. -/
theorem sum_sq_le_mul_sum_sq {f : ℕ → ℝ} (hf : f 0 = 0) (N : ℕ) :
    ∑ n ∈ Finset.range (N + 1), (f n) ^ 2
      ≤ (N : ℝ) * (N + 1) * ∑ t ∈ Finset.range N, (f (t + 1) - f t) ^ 2 := by
  have hbd : ∀ n ∈ Finset.range (N + 1),
      (f n) ^ 2 ≤ (N : ℝ) * ∑ t ∈ Finset.range N, (f (t + 1) - f t) ^ 2 := by
    intro n hn
    exact sq_le_mul_sum_sq hf (Nat.lt_succ_iff.1 (Finset.mem_range.1 hn))
  calc ∑ n ∈ Finset.range (N + 1), (f n) ^ 2
      ≤ ∑ _n ∈ Finset.range (N + 1),
          (N : ℝ) * ∑ t ∈ Finset.range N, (f (t + 1) - f t) ^ 2 :=
        Finset.sum_le_sum hbd
    _ = (N : ℝ) * (N + 1) * ∑ t ∈ Finset.range N, (f (t + 1) - f t) ^ 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]
        ring

namespace Box

variable {d : ℕ} (U : Box d)

/-- the lower face of the cell in the direction `i₀` -/
noncomputable def lowerFace (i₀ : Fin d) : Finset (Site d) :=
  U.vertices.filter fun x => x i₀ = U.corner i₀

/-- the point of a line of the cell at height `t` -/
def liftAt (i₀ : Fin d) (y : Site d) (t : ℕ) : Site d :=
  Function.update y i₀ (U.corner i₀ + t)

theorem liftAt_self (i₀ : Fin d) (y : Site d) (t : ℕ) :
    U.liftAt i₀ y t i₀ = U.corner i₀ + t := by simp [liftAt]

theorem liftAt_of_ne {i₀ j : Fin d} (h : j ≠ i₀) (y : Site d) (t : ℕ) :
    U.liftAt i₀ y t j = y j := by simp [liftAt, Function.update_of_ne h]

/-- the projection of a vertex to the lower face -/
def proj (i₀ : Fin d) (x : Site d) : Site d := Function.update x i₀ (U.corner i₀)

theorem liftAt_proj (i₀ : Fin d) {x : Site d} (hx : x ∈ U.vertices) :
    U.liftAt i₀ (U.proj i₀ x) ((x i₀ - U.corner i₀).toNat) = x := by
  have hb := U.mem_vertices.1 hx i₀
  funext j
  by_cases hj : j = i₀
  · subst hj
    rw [liftAt_self]
    have : ((x j - U.corner j).toNat : ℤ) = x j - U.corner j := Int.toNat_of_nonneg (by omega)
    omega
  · rw [U.liftAt_of_ne hj, proj, Function.update_of_ne hj]

theorem proj_mem_lowerFace (i₀ : Fin d) {x : Site d} (hx : x ∈ U.vertices) :
    U.proj i₀ x ∈ U.lowerFace i₀ := by
  rw [lowerFace, Finset.mem_filter]
  refine ⟨?_, by simp [proj]⟩
  rw [U.mem_vertices]
  intro j
  by_cases hj : j = i₀
  · subst hj
    rw [proj, Function.update_self]
    have := U.mem_vertices.1 hx j
    omega
  · rw [proj, Function.update_of_ne hj]
    exact U.mem_vertices.1 hx j

theorem toNat_le (i₀ : Fin d) {x : Site d} (hx : x ∈ U.vertices) :
    (x i₀ - U.corner i₀).toNat ≤ U.size i₀ := by
  have := U.mem_vertices.1 hx i₀
  omega

/-- **a sum over the vertices splits along the lines** in a fixed direction. -/
theorem sum_vertices_eq_sum_lowerFace (i₀ : Fin d) (F : Site d → ℝ) :
    ∑ x ∈ U.vertices, F x
      = ∑ y ∈ U.lowerFace i₀, ∑ t ∈ Finset.range (U.size i₀ + 1), F (U.liftAt i₀ y t) := by
  classical
  have himg : U.vertices
      = ((U.lowerFace i₀) ×ˢ Finset.range (U.size i₀ + 1)).image
          (fun p => U.liftAt i₀ p.1 p.2) := by
    ext x
    simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range]
    constructor
    · intro hx
      exact ⟨(U.proj i₀ x, (x i₀ - U.corner i₀).toNat),
        ⟨U.proj_mem_lowerFace i₀ hx, Nat.lt_succ_of_le (U.toNat_le i₀ hx)⟩,
        U.liftAt_proj i₀ hx⟩
    · rintro ⟨⟨y, t⟩, ⟨hy, ht⟩, rfl⟩
      have hyv : y ∈ U.vertices := (Finset.mem_filter.1 hy).1
      have hy0 : y i₀ = U.corner i₀ := (Finset.mem_filter.1 hy).2
      rw [U.mem_vertices]
      intro j
      by_cases hj : j = i₀
      · subst hj
        rw [U.liftAt_self]
        omega
      · rw [U.liftAt_of_ne hj]
        exact U.mem_vertices.1 hyv j
  rw [himg, Finset.sum_image, Finset.sum_product]
  rintro ⟨y, t⟩ hp ⟨y', t'⟩ hp' hEq
  have hy0 : y i₀ = U.corner i₀ := (Finset.mem_filter.1 (Finset.mem_product.1 hp).1).2
  have hy0' : y' i₀ = U.corner i₀ := (Finset.mem_filter.1 (Finset.mem_product.1 hp').1).2
  have ht : (t : ℤ) = t' := by
    have h : U.liftAt i₀ y t i₀ = U.liftAt i₀ y' t' i₀ := congrFun hEq i₀
    rw [U.liftAt_self, U.liftAt_self] at h
    omega
  have htt : t = t' := by exact_mod_cast ht
  subst htt
  have : y = y' := by
    funext j
    by_cases hj : j = i₀
    · subst hj; rw [hy0, hy0']
    · have h : U.liftAt i₀ y t j = U.liftAt i₀ y' t j := congrFun hEq j
      rwa [U.liftAt_of_ne hj, U.liftAt_of_ne hj] at h
  rw [this]

theorem liftAt_zero (i₀ : Fin d) {y : Site d} (hy : y i₀ = U.corner i₀) :
    U.liftAt i₀ y 0 = y := by
  funext j
  by_cases hj : j = i₀
  · subst hj
    rw [U.liftAt_self, hy]
    simp
  · rw [U.liftAt_of_ne hj]

theorem liftAt_succ (i₀ : Fin d) (y : Site d) (t : ℕ) :
    U.liftAt i₀ y t + unit i₀ = U.liftAt i₀ y (t + 1) := by
  funext j
  by_cases hj : j = i₀
  · subst hj
    show U.liftAt j y t j + unit j j = U.liftAt j y (t + 1) j
    rw [U.liftAt_self, U.liftAt_self, unit_self]
    push_cast
    ring
  · show U.liftAt i₀ y t j + unit i₀ j = U.liftAt i₀ y (t + 1) j
    rw [U.liftAt_of_ne hj, U.liftAt_of_ne hj, unit_of_ne hj, add_zero]

theorem notMem_interior_of_lowerFace (i₀ : Fin d) {y : Site d} (hy : y ∈ U.lowerFace i₀) :
    y ∉ U.interior := by
  intro hint
  have h1 := (U.mem_interior.1 hint) i₀
  have h0 : y i₀ = U.corner i₀ := (Finset.mem_filter.1 hy).2
  omega

/-- **the zero-boundary Poincaré inequality on a cell**: a potential vanishing outside the
interior is controlled by its gradient in any single direction, with the square of the side
length of the cell in that direction. -/
theorem sum_sq_le_of_zeroBoundary (i₀ : Fin d) {u : Site d → ℝ} (hu : u ∈ U.zeroBoundary) :
    ∑ x ∈ U.vertices, (u x) ^ 2
      ≤ (U.size i₀ : ℝ) * (U.size i₀ + 1)
        * ∑ y ∈ U.lowerFace i₀, ∑ t ∈ Finset.range (U.size i₀),
            (grad u (U.liftAt i₀ y t) i₀) ^ 2 := by
  rw [U.sum_vertices_eq_sum_lowerFace i₀ (fun x => (u x) ^ 2), Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => ?_
  have hy0 : y i₀ = U.corner i₀ := (Finset.mem_filter.1 hy).2
  have hf0 : u (U.liftAt i₀ y 0) = 0 := by
    rw [U.liftAt_zero i₀ hy0]
    exact hu y (U.notMem_interior_of_lowerFace i₀ hy)
  have hstep : ∀ t : ℕ, u (U.liftAt i₀ y (t + 1)) - u (U.liftAt i₀ y t)
      = grad u (U.liftAt i₀ y t) i₀ := by
    intro t
    rw [grad, U.liftAt_succ i₀ y t]
  have h := sum_sq_le_mul_sum_sq (f := fun t => u (U.liftAt i₀ y t)) hf0 (U.size i₀)
  have hrw : (∑ t ∈ Finset.range (U.size i₀),
        (u (U.liftAt i₀ y (t + 1)) - u (U.liftAt i₀ y t)) ^ 2)
      = ∑ t ∈ Finset.range (U.size i₀), (grad u (U.liftAt i₀ y t) i₀) ^ 2 :=
    Finset.sum_congr rfl fun t _ => by rw [hstep t]
  rw [hrw] at h
  exact h

/-- The weighted zero-boundary Poincaré inequality, with the normalized
vertex and edge inner products of the manuscript. -/
theorem inner_self_le_poincare (i : Fin d) {u : Site d → ℝ}
    (hu : u ∈ U.zeroBoundary) :
    U.inner u u ≤ (U.size i : ℝ) * (U.size i + 1) * U.edgeInner (grad u) (grad u) := by
  classical
  let f : Site d × ℕ → Site d × Fin d := fun p => (U.liftAt i p.1 p.2, i)
  let S := (U.lowerFace i) ×ˢ Finset.range (U.size i)
  have hs : S.image f ⊆ U.edges := by
    intro e he
    obtain ⟨⟨y,t⟩,hy,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hy,ht⟩ := Finset.mem_product.mp hy
    have hyv := (Finset.mem_filter.mp hy).1
    have ht' := Finset.mem_range.mp ht
    rw [U.mem_edges]
    change U.liftAt i y t ∈ U.vertices ∧ U.liftAt i y t + unit i ∈ U.vertices
    constructor
    · rw [U.mem_vertices]
      intro j
      by_cases hj : j = i
      · subst hj
        rw [liftAt_self]
        omega
      · rw [U.liftAt_of_ne hj]
        exact U.mem_vertices.mp hyv j
    · rw [U.mem_vertices]
      intro j
      by_cases hj : j = i
      · subst hj
        simp only [Pi.add_apply,liftAt_self,unit_self]
        omega
      · simp only [Pi.add_apply,U.liftAt_of_ne hj,unit_of_ne hj,add_zero]
        exact U.mem_vertices.mp hyv j
  have hinj : Set.InjOn f ↑S := by
    rintro ⟨y,t⟩ hy ⟨y',t'⟩ hy' he
    have h : U.liftAt i y t = U.liftAt i y' t' := congrArg Prod.fst he
    have ht := congrFun h i
    rw [U.liftAt_self,U.liftAt_self] at ht
    have htt : t = t' := by omega
    subst t'
    have hyy : y = y' := by
      funext j
      by_cases hj : j = i
      · subst hj
        exact (Finset.mem_filter.mp (Finset.mem_product.mp hy).1).2.trans
          (Finset.mem_filter.mp (Finset.mem_product.mp hy').1).2.symm
      · have hj' := congrFun h j
        rwa [U.liftAt_of_ne hj,U.liftAt_of_ne hj] at hj'
    subst y'
    rfl
  have hw (x : Site d) (j : Fin d) :
      U.edgeWeight x j * (grad u x j)^2 = (grad u x j)^2 := by
    by_cases hx : x ∈ U.interior
    · rw [U.edgeWeight_interior hx,one_mul]
    by_cases hy : x + unit j ∈ U.interior
    · have h := U.edgeWeight_sub_unit hy j
      rw [add_sub_cancel_right] at h
      rw [h,one_mul]
    · simp [grad,hu x hx,hu (x+unit j) hy]
  have hsum : (∑ y ∈ U.lowerFace i, ∑ t ∈ Finset.range (U.size i),
      (grad u (U.liftAt i y t) i)^2) ≤
      ∑ e ∈ U.edges, U.edgeWeight e.1 e.2 * (grad u e.1 e.2)^2 := by
    calc
      _ = ∑ p ∈ S, (grad u (U.liftAt i p.1 p.2) i)^2 := (Finset.sum_product ..).symm
      _ = ∑ e ∈ S.image f, U.edgeWeight e.1 e.2 * (grad u e.1 e.2)^2 := by
        rw [Finset.sum_image (fun p hp q hq h => hinj hp hq h)]
        exact Finset.sum_congr rfl fun p _ => (hw _ _).symm
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hs
        (fun e _ _ => mul_nonneg (U.edgeWeight_pos _ _).le (sq_nonneg _))
  have hv (x : Site d) : U.vertexWeight x * u x * u x = (u x)^2 := by
    by_cases hx : x ∈ U.interior
    · rw [U.vertexWeight_interior hx,one_mul,pow_two]
    · simp [hu x hx]
  unfold inner edgeInner
  rw [Finset.sum_congr rfl (fun x _ => hv x), ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  refine (U.sum_sq_le_of_zeroBoundary i hu).trans ?_
  rw [show (∑ e ∈ U.edges, U.edgeWeight e.1 e.2 * grad u e.1 e.2 * grad u e.1 e.2) =
      ∑ e ∈ U.edges, U.edgeWeight e.1 e.2 * (grad u e.1 e.2)^2 from
        Finset.sum_congr rfl fun e _ => by ring]
  exact mul_le_mul_of_nonneg_left hsum (by positivity)

theorem inner_self_nonneg (u : Site d → ℝ) : 0 ≤ U.inner u u := by
  unfold inner
  refine div_nonneg (Finset.sum_nonneg fun x _ => ?_) (Nat.cast_nonneg _)
  rw [show U.vertexWeight x * u x * u x = U.vertexWeight x * (u x)^2 by ring]
  exact mul_nonneg (U.vertexWeight_pos x).le (sq_nonneg _)

theorem eq_zero_of_inner_self_zero (hU : 0 < U.volume)
    {u : Site d → ℝ} (hu : u ∈ U.zeroBoundary) (h : U.inner u u = 0) : u = 0 := by
  have hsum : ∑ x ∈ U.vertices, U.vertexWeight x * u x * u x = 0 := by
    unfold inner at h
    exact (div_eq_zero_iff.mp h).resolve_right (by exact_mod_cast hU.ne')
  have hnonneg : ∀ x ∈ U.vertices, 0 ≤ U.vertexWeight x * u x * u x := by
    intro x _
    rw [show U.vertexWeight x * u x * u x = U.vertexWeight x * (u x)^2 by ring]
    exact mul_nonneg (U.vertexWeight_pos x).le (sq_nonneg _)
  funext x
  by_cases hx : x ∈ U.interior
  · have hx' : x ∈ U.vertices := (Finset.mem_filter.mp hx).1
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp hsum x hx'
    rw [U.vertexWeight_interior hx,one_mul] at hzero
    exact (mul_eq_zero.mp hzero).elim id id
  · exact hu x hx

theorem grad_zeroBoundary_injective (i : Fin d) (hU : 0 < U.volume) :
    Function.Injective (gradHom.comp U.zeroBoundary.subtype) := by
  intro u v h
  have hgrad : grad ((u-v : U.zeroBoundary) : Site d → ℝ) = 0 := by
    change (gradHom.comp U.zeroBoundary.subtype) (u-v) = 0
    rw [map_sub,h,sub_self]
  have hP := U.inner_self_le_poincare i (u-v).2
  rw [hgrad] at hP
  have hzero : U.edgeInner (0 : Site d → Fin d → ℝ) 0 = 0 := by simp [edgeInner]
  rw [hzero,mul_zero] at hP
  have he := U.eq_zero_of_inner_self_zero hU (u-v).2
    (le_antisymm hP (U.inner_self_nonneg _))
  apply sub_eq_zero.mp
  exact Subtype.ext he


theorem inner_add_self_le (u v : Site d → ℝ) :
    U.inner (u+v) (u+v) ≤ 2 * U.inner u u + 2 * U.inner v v := by
  unfold inner
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro x _
  simp only [Pi.add_apply]
  have h : (u x + v x)^2 ≤ 2*(u x)^2 + 2*(v x)^2 := by nlinarith [sq_nonneg (u x-v x)]
  have h' := mul_le_mul_of_nonneg_left h (U.vertexWeight_pos x).le
  nlinarith only [h']

theorem inner_self_le_of_abs_le (hsize : ∀ j, 0 < U.size j) {u : Site d → ℝ} {B : ℝ}
    (hB : ∀ x ∈ U.vertices, |u x| ≤ B) : U.inner u u ≤ B^2 := by
  have hU := U.volume_pos_iff.mpr hsize
  unfold inner
  apply (div_le_iff₀ (by exact_mod_cast hU : 0 < (U.volume : ℝ))).mpr
  rw [← U.sum_vertexWeight_vertices hsize,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x hx
  have hs : (u x)^2 ≤ B^2 := by
    have hnn : 0 ≤ B := (abs_nonneg _).trans (hB x hx)
    calc
      (u x)^2 = |u x|^2 := (sq_abs _).symm
      _ ≤ B^2 := pow_le_pow_left₀ (abs_nonneg _) (hB x hx) _
  have h' := mul_le_mul_of_nonneg_left hs (U.vertexWeight_pos x).le
  nlinarith only [h']

end Box

end OrientedLines.Discrete
