module

public import OrientedLines.Analysis.BoxSobolev
public import OrientedLines.Discrete.Box

/-! # Sobolev inequality with the cell weights

The unweighted sums on the integer cube agree with the sums on the rectangular
cell after translation. The vertex and edge weights are uniformly comparable to
one, and normalization by the cell volume gives the estimate of Proposition 5.1.
-/

@[expose] public section

open Finset
namespace OrientedLines.Discrete.Box

variable (U : Box 3)

private def tripleSite (a b c : ℕ) : Site 3 :=
  fun i => U.corner i + (if i = 0 then (a : ℤ) else if i = 1 then (b : ℤ) else (c : ℤ))

private def tripleOfSite (x : Site 3) : (ℕ × ℕ) × ℕ :=
  (((x 0 - U.corner 0).toNat, (x 1 - U.corner 1).toNat), (x 2 - U.corner 2).toNat)

private noncomputable def sitesBelow (n : Fin 3 → ℕ) : Finset (Site 3) :=
  Fintype.piFinset fun i => Finset.Ico (U.corner i) (U.corner i + n i)

private theorem mem_sitesBelow {n : Fin 3 → ℕ} {x : Site 3} :
    x ∈ U.sitesBelow n ↔ ∀ i, U.corner i ≤ x i ∧ x i < U.corner i + n i := by
  simp [sitesBelow, Fintype.mem_piFinset]

private theorem sum_sitesBelow (n : Fin 3 → ℕ) (g : Site 3 → ℝ) :
    ∑ x ∈ U.sitesBelow n, g x =
      ∑ a ∈ range (n 0), ∑ b ∈ range (n 1), ∑ c ∈ range (n 2), g (U.tripleSite a b c) := by
  classical
  rw [← Finset.sum_product', ← Finset.sum_product']
  -- use the bijection between triples of natural numbers and the translated sites
  refine Finset.sum_nbij' U.tripleOfSite (fun t => U.tripleSite t.1.1 t.1.2 t.2) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [U.mem_sitesBelow] at hx
    simp only [Finset.mem_product, Finset.mem_range, tripleOfSite]
    exact ⟨⟨by have h := hx 0; omega, by have h := hx 1; omega⟩, by have h := hx 2; omega⟩
  · rintro ⟨⟨a,b⟩,c⟩ ht
    simp only [Finset.mem_product, Finset.mem_range] at ht
    rw [U.mem_sitesBelow]
    intro i
    fin_cases i <;> simp [tripleSite] <;> omega
  · intro x hx
    rw [U.mem_sitesBelow] at hx
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    funext i
    fin_cases i <;> simp [tripleOfSite,tripleSite] <;> omega
  · rintro ⟨⟨a,b⟩,c⟩ _
    simp [tripleOfSite,tripleSite]
  · intro x hx
    congr 1
    rw [U.mem_sitesBelow] at hx
    have h0 := hx 0; have h1 := hx 1; have h2 := hx 2
    funext i
    fin_cases i <;> simp [tripleOfSite,tripleSite] <;> omega

private theorem vertices_eq_sitesBelow :
    U.vertices = U.sitesBelow (fun i => U.size i + 1) := by
  ext x
  rw [U.mem_vertices, U.mem_sitesBelow]
  constructor <;> intro h i <;> specialize h i <;> push_cast <;> omega

private theorem edgeSet_eq_sitesBelow (i : Fin 3) :
    U.edgeSet i = U.sitesBelow (fun j => if j = i then U.size j else U.size j + 1) := by
  classical
  ext x
  rw [U.mem_edgeSet_iff, U.mem_vertices, U.mem_vertices, U.mem_sitesBelow]
  constructor
  · rintro ⟨h,h'⟩ j
    by_cases hj : j = i
    · subst j
      simp only [if_true]
      have hh := h' i
      simp only [Pi.add_apply,unit_self] at hh
      exact ⟨(h i).1, by omega⟩
    · rw [if_neg hj,Nat.cast_add,Nat.cast_one]
      exact ⟨(h j).1, by have hh := (h j).2; omega⟩
  · intro h
    constructor
    · intro j
      specialize h j
      by_cases hj : j = i
      · subst j; simp only [if_true] at h; omega
      · simp only [if_neg hj, Nat.cast_add, Nat.cast_one] at h; omega
    · intro j
      specialize h j
      by_cases hj : j = i
      · subst j; simp only [if_true] at h
        simp only [Pi.add_apply, unit_self]
        omega
      · simp only [if_neg hj,Nat.cast_add,Nat.cast_one] at h
        simp only [Pi.add_apply,unit_of_ne hj,add_zero]
        omega

private theorem sum_vertices_cube {R : ℕ} (hR : ∀ i, U.size i = R) (g : Site 3 → ℝ) :
    ∑ x ∈ U.vertices, g x =
      ∑ a ∈ range (R+1), ∑ b ∈ range (R+1), ∑ c ∈ range (R+1), g (U.tripleSite a b c) := by
  rw [U.vertices_eq_sitesBelow,U.sum_sitesBelow]
  simp only [hR]

private theorem tripleSite_add_zero (a b c : ℕ) :
    U.tripleSite a b c + unit 0 = U.tripleSite (a+1) b c := by
  funext i; fin_cases i <;> simp [tripleSite, unit_of_ne]; omega

private theorem tripleSite_add_one (a b c : ℕ) :
    U.tripleSite a b c + unit 1 = U.tripleSite a (b+1) c := by
  funext i; fin_cases i <;> simp [tripleSite, unit_of_ne]; omega

private theorem tripleSite_add_two (a b c : ℕ) :
    U.tripleSite a b c + unit 2 = U.tripleSite a b (c+1) := by
  funext i; fin_cases i <;> simp [tripleSite, unit_of_ne]; omega

private theorem sum_edge_grad_cube {R : ℕ} (hR : ∀ i, U.size i = R) (f : Site 3 → ℝ) :
    ∑ e ∈ U.edges, grad f e.1 e.2 ^ 2 =
      cubeGradSq R (fun a b c => f (U.tripleSite a b c)) := by
  rw [U.sum_edges (fun x i => grad f x i ^ 2), Fin.sum_univ_three]
  simp_rw [U.edgeSet_eq_sitesBelow,U.sum_sitesBelow,hR]
  norm_num [cubeGradSq,gradSq₁,gradSq₂,gradSq₃,grad,U.tripleSite_add_zero,
    U.tripleSite_add_one,U.tripleSite_add_two]
  simp only [show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide,
    show (0 : Fin 3) ≠ 2 by decide, show (1 : Fin 3) ≠ 2 by decide, if_false]
  rw [show (∑ a ∈ range R, ∑ b ∈ range (R+1), ∑ c ∈ range (R+1),
        (f (U.tripleSite (a+1) b c) - f (U.tripleSite a b c)) ^ 2) =
      ∑ b ∈ range (R+1), ∑ c ∈ range (R+1), ∑ a ∈ range R,
        (f (U.tripleSite (a+1) b c) - f (U.tripleSite a b c)) ^ 2 by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
  rw [show (∑ a ∈ range (R+1), ∑ b ∈ range R, ∑ c ∈ range (R+1),
        (f (U.tripleSite a (b+1) c) - f (U.tripleSite a b c)) ^ 2) =
      ∑ a ∈ range (R+1), ∑ c ∈ range (R+1), ∑ b ∈ range R,
        (f (U.tripleSite a (b+1) c) - f (U.tripleSite a b c)) ^ 2 from
    Finset.sum_congr rfl fun _ _ => Finset.sum_comm]

theorem vertexWeight_ge_eighth (x : Site 3) : (1/8:ℝ) ≤ U.vertexWeight x := by
  have h (i : Fin 3) : (1/2:ℝ) ≤ U.faceWeight x i := by unfold faceWeight; split <;> norm_num
  have hh := Finset.prod_le_prod (s := (univ : Finset (Fin 3)))
    (f := fun _ => (1/2:ℝ)) (g := fun i => U.faceWeight x i) (fun _ _ => by norm_num) (fun i _ => h i)
  norm_num [vertexWeight] at hh ⊢
  exact hh

theorem vertexWeight_le_one (x : Site 3) : U.vertexWeight x ≤ 1 := by
  unfold vertexWeight
  exact Finset.prod_le_one (fun i _ => (U.faceWeight_pos x i).le)
    (fun i _ => by unfold faceWeight; split <;> norm_num)

theorem edgeWeight_ge_quarter (x : Site 3) (i : Fin 3) : (1/4:ℝ) ≤ U.edgeWeight x i := by
  have h (j : Fin 3) : (1/2:ℝ) ≤ U.faceWeight x j := by unfold faceWeight; split <;> norm_num
  have hh := Finset.prod_le_prod (s := ({i} : Finset (Fin 3))ᶜ)
    (f := fun _ => (1/2:ℝ)) (g := fun j => U.faceWeight x j) (fun _ _ => by norm_num) (fun j _ => h j)
  rw [Finset.prod_const, Finset.card_compl, Fintype.card_fin, Finset.card_singleton] at hh
  norm_num at hh
  exact hh

/-- Weighted discrete Sobolev inequality for every translate of a cube. -/
theorem cube_sobolev (R : ℕ) (hR : 0 < R) (hs : ∀ i, U.size i = R) (f : Site 3 → ℝ) :
    U.inner (fun x => f x ^ 6) (fun _ => 1) ≤
      (16 * U.inner f f + 512 * (R : ℝ)^2 * U.edgeInner (grad f) (grad f)) ^ 3 := by
  let V := (U.volume : ℝ)
  have hV : V = (R : ℝ)^3 := by simp [V,volume,hs]
  have hV0 : 0 < V := by rw [hV]; positivity
  let F (a b c : ℕ) := f (U.tripleSite a b c)
  let L := cubeSq R F
  let Q := cubeGradSq R F
  let T := sixSum (R+1) (R+1) (R+1) F
  let I := U.inner f f
  let E := U.edgeInner (grad f) (grad f)
  have hI : 0 ≤ I := by
    unfold I inner
    apply div_nonneg _ hV0.le
    refine Finset.sum_nonneg fun x _ => ?_
    rw [mul_assoc, ← pow_two]
    exact mul_nonneg (U.vertexWeight_pos x).le (sq_nonneg _)
  have hE : 0 ≤ E := by
    unfold E edgeInner
    apply div_nonneg _ hV0.le
    refine Finset.sum_nonneg fun e _ => ?_
    rw [mul_assoc, ← pow_two]
    exact mul_nonneg (U.edgeWeight_pos e.1 e.2).le (sq_nonneg _)
  have hL : L ≤ 8 * V * I := by
    have hL' : L = ∑ x ∈ U.vertices, f x ^ 2 := by
      rw [U.sum_vertices_cube hs]; rfl
    rw [hL']
    change _ ≤ 8 * V * ((∑ x ∈ U.vertices, U.vertexWeight x * f x * f x) / V)
    rw [show 8 * V * ((∑ x ∈ U.vertices, U.vertexWeight x * f x * f x) / V) =
        8 * ∑ x ∈ U.vertices, U.vertexWeight x * f x * f x by field_simp [hV0.ne']]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun x _ => ?_
    have hh := mul_le_mul_of_nonneg_right (U.vertexWeight_ge_eighth x) (sq_nonneg (f x))
    linarith only [hh]
  have hQ : Q ≤ 4 * V * E := by
    have hQ' : Q = ∑ e ∈ U.edges, grad f e.1 e.2 ^ 2 :=
      (U.sum_edge_grad_cube hs f).symm
    rw [hQ']
    change _ ≤ 4 * V * ((∑ e ∈ U.edges, U.edgeWeight e.1 e.2 * grad f e.1 e.2 * grad f e.1 e.2) / V)
    rw [show 4 * V * ((∑ e ∈ U.edges, U.edgeWeight e.1 e.2 * grad f e.1 e.2 * grad f e.1 e.2) / V) =
      4 * ∑ e ∈ U.edges, U.edgeWeight e.1 e.2 * grad f e.1 e.2 * grad f e.1 e.2 by field_simp [hV0.ne']]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun e _ => ?_
    have hh := mul_le_mul_of_nonneg_right (U.edgeWeight_ge_quarter e.1 e.2) (sq_nonneg (grad f e.1 e.2))
    linarith only [hh]
  have hT : (∑ x ∈ U.vertices, U.vertexWeight x * f x ^ 6) ≤ T := by
    have hT' : T = ∑ x ∈ U.vertices, f x ^ 6 := by
      rw [U.sum_vertices_cube hs]; rfl
    rw [hT']
    refine Finset.sum_le_sum fun x _ => ?_
    exact (mul_le_mul_of_nonneg_right (U.vertexWeight_le_one x) (by positivity : 0 ≤ f x ^ 6)).trans_eq (one_mul _)
  have hR0 : 0 < (R:ℝ) := by exact_mod_cast hR
  have hL2 : 2 * L / ((R:ℝ)+1)^2 ≤ 16 * (R:ℝ) * I := by
    rw [div_le_iff₀ (by positivity : 0 < ((R:ℝ)+1)^2)]
    rw [hV] at hL
    have hh : (R:ℝ)^3 ≤ R * ((R:ℝ)+1)^2 := by
      nlinarith only [hR0, sq_nonneg (R:ℝ)]
    have hm := mul_le_mul_of_nonneg_right hh hI
    nlinarith only [hL,hm]
  have hQ2 : 128 * Q ≤ 512 * (R:ℝ)^3 * E := by rw [hV] at hQ; linarith only [hQ]
  have hB : 2 * L / ((R:ℝ)+1)^2 + 128 * Q ≤ (R:ℝ) * (16 * I + 512 * (R:ℝ)^2 * E) := by
    nlinarith only [hL2,hQ2]
  have hB0 : 0 ≤ 2 * L / ((R:ℝ)+1)^2 + 128 * Q :=
    add_nonneg (div_nonneg (mul_nonneg (by norm_num) (cubeSq_nonneg _ _)) (sq_nonneg _))
      (mul_nonneg (by norm_num) (cubeGradSq_nonneg _ _))
  have h := hT.trans ((sixSum_le_cube R F).trans (pow_le_pow_left₀ hB0 hB 3))
  change U.inner (fun x => f x ^ 6) (fun _ => 1) ≤ (16 * I + 512 * (R:ℝ)^2 * E)^3
  rw [inner]
  simp only [mul_one]
  rw [div_le_iff₀ hV0]
  rw [mul_pow] at h
  rw [hV]
  linarith only [h]

end OrientedLines.Discrete.Box
