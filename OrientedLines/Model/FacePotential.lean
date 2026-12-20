module

public import OrientedLines.Model.DiscreteGradient
public import OrientedLines.Discrete.Subspaces
public import OrientedLines.Discrete.FiniteCellResponse

/-!
# The antisymmetric face potential

Section 4.1 begins with a divergence-free stationary edge field `V_ρ` and builds from it the
antisymmetric face potential

`B_{ij} = ∇_i (∇^*∇)^{-1} (V_ρ)_j - ∇_j (∇^*∇)^{-1} (V_ρ)_i`,

whose divergence recovers the field: `∑_j ∇_j^* B_{ji} = (V_ρ)_i`. The manuscript's proof is
`∇^* V_ρ = 0` together with the commutation of the difference operators, and that is what is
proved here.

The inverse Laplacian is not formed. What the construction uses of it is exactly two
identities — that `W_i := (∇^*∇)^{-1}(V_ρ)_i` solves the Poisson equation, and that
`∑_j ∇_j^* W_j` vanishes, which is where `∇^* V_ρ = 0` enters — so `W` is taken as data
subject to those.

The subsequent finite-cell construction does not require a Fourier representation: we prove the
cutoff product identity, solenoidality for the supported cutoff curl, value and difference bounds,
the boundary-strip weight estimate, and the expected weighted projection estimate.

## Main results

* `OrientedLines.gradient_adjGradient_comm`: the difference operators commute.
* `OrientedLines.facePotential`: the potential `B_{ij}`.
* `OrientedLines.sum_adjGradient_facePotential`: its divergence is the field.
-/

@[expose] public section

open Finset

namespace OrientedLines

variable {dfix : ℕ}

/-- **the difference operators commute**, both being translations of the environment. -/
theorem gradient_adjGradient_comm (i j : Axis) (f : Environment dfix → ℝ)
    (ω : Environment dfix) :
    gradient i (adjGradient j f) ω = adjGradient j (gradient i f) ω := by
  show f (translate (-unitVec j) (translate (unitVec i) ω)) - f (translate (unitVec i) ω)
      - (f (translate (-unitVec j) ω) - f ω)
    = f (translate (unitVec i) (translate (-unitVec j) ω)) - f (translate (-unitVec j) ω)
      - (f (translate (unitVec i) ω) - f ω)
  rw [translate_translate, translate_translate, add_comm (-unitVec j) (unitVec i)]
  ring

theorem gradient_sum {κ : Type*} (s : Finset κ) (i : Axis)
    (g : κ → Environment dfix → ℝ) (ω : Environment dfix) :
    gradient i (fun ω => ∑ k ∈ s, g k ω) ω = ∑ k ∈ s, gradient i (g k) ω := by
  show (∑ k ∈ s, g k (translate (unitVec i) ω)) - ∑ k ∈ s, g k ω
    = ∑ k ∈ s, (g k (translate (unitVec i) ω) - g k ω)
  rw [Finset.sum_sub_distrib]

theorem adjGradient_sub (j : Axis) (f g : Environment dfix → ℝ) (ω : Environment dfix) :
    adjGradient j (fun ω => f ω - g ω) ω = adjGradient j f ω - adjGradient j g ω := by
  show f (translate (-unitVec j) ω) - g (translate (-unitVec j) ω) - (f ω - g ω)
    = f (translate (-unitVec j) ω) - f ω - (g (translate (-unitVec j) ω) - g ω)
  ring

/-- **the antisymmetric face potential** `B_{ij} = ∇_i W_j - ∇_j W_i`. -/
def facePotential (W : Axis → Environment dfix → ℝ) (i j : Axis) :
    Environment dfix → ℝ := fun ω => gradient i (W j) ω - gradient j (W i) ω

theorem facePotential_antisymm (W : Axis → Environment dfix → ℝ) (i j : Axis)
    (ω : Environment dfix) : facePotential W j i ω = -facePotential W i j ω := by
  show gradient j (W i) ω - gradient i (W j) ω = -(gradient i (W j) ω - gradient j (W i) ω)
  ring

/-- **the divergence of the face potential is the field**: the identity
`∑_j ∇_j^* B_{ji} = (V_ρ)_i` of §4.1. The first hypothesis is that `W` solves the Poisson
equation, the second is `∇^* V_ρ = 0` carried through the inverse Laplacian. -/
theorem sum_adjGradient_facePotential (W V : Axis → Environment dfix → ℝ)
    (hW : ∀ i : Axis, ∀ ω, ∑ j : Axis, adjGradient j (gradient j (W i)) ω = V i ω)
    (hdiv : (fun ω => ∑ j : Axis, adjGradient j (W j) ω) = fun _ => 0)
    (i : Axis) (ω : Environment dfix) :
    ∑ j : Axis, adjGradient j (facePotential W j i) ω = V i ω := by
  have hterm : ∀ j : Axis, adjGradient j (facePotential W j i) ω
      = adjGradient j (gradient j (W i)) ω - gradient i (adjGradient j (W j)) ω := by
    intro j
    rw [show facePotential W j i = fun ω => gradient j (W i) ω - gradient i (W j) ω from rfl,
      adjGradient_sub, gradient_adjGradient_comm]
  rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_sub_distrib, hW i ω,
    ← gradient_sum Finset.univ i (fun j => adjGradient j (W j)) ω, hdiv]
  show V i ω - ((0 : ℝ) - 0) = V i ω
  ring

end OrientedLines

namespace OrientedLines.Discrete
open Finset
variable {d : ℕ}

/-- The lattice adjoint curl, before restriction to a cell. -/
def adjCurl {E : Type*} [AddCommGroup E]
    (B : Site d → Fin d → Fin d → E) (x : Site d) (i : Fin d) : E :=
  ∑ j, (B (x - unit j) j i - B x j i)

theorem sum_adjCurl_sub_eq_zero {E : Type*} [AddCommGroup E]
    (B : Site d → Fin d → Fin d → E)
    (hB : ∀ x i j, B x j i = - B x i j)
    (hdiag : ∀ x i, B x i i = 0)
    (x : Site d) :
    ∑ i, (adjCurl B (x - unit i) i - adjCurl B x i) = 0 := by
  simp only [adjCurl, ← Finset.sum_sub_distrib]
  let f := fun i j : Fin d =>
    (B (x - unit i - unit j) j i - B (x - unit i) j i) -
      (B (x - unit j) j i - B x j i)
  change ∑ i, ∑ j, f i j = 0
  have hf (i j : Fin d) : f i j = - f j i := by
    dsimp [f]
    rw [hB (x-unit i-unit j) i j,hB (x-unit i) i j,hB (x-unit j) i j,hB x i j]
    rw [sub_right_comm x (unit i) (unit j)]
    abel
  have hd (i : Fin d) : f i i = 0 := by simp [f,hdiag]
  -- Sum over pairs with i < j, combining the opposite orientations.
  have hpair (i j : Fin d) : f i j =
      (if i < j then f i j else 0) - (if j < i then f j i else 0) := by
    rcases lt_trichotomy i j with h | rfl | h
    · simp [h,not_lt_of_ge h.le]
    · simp [hd]
    · simp [h,not_lt_of_ge h.le,hf i j]
  calc
    _ = ∑ i : Fin d, ∑ j : Fin d, ((if i < j then f i j else 0) -
        (if j < i then f j i else 0)) := Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun j _ => hpair i j
    _ = 0 := by
      simp only [Finset.sum_sub_distrib]
      rw [show (∑ i : Fin d, ∑ j : Fin d, if j < i then f j i else 0) =
          (∑ j : Fin d, ∑ i : Fin d, if j < i then f j i else 0) from Finset.sum_comm]
      exact sub_self _

theorem adjCurl_cutoff_sub {E : Type*} [AddCommGroup E] [Module ℝ E]
    (B : Site d → Fin d → Fin d → E) (η : Site d → ℝ)
    (x : Site d) (i : Fin d) :
    adjCurl (fun y j k => η y • B y j k) x i - adjCurl B x i =
      (η x - 1) • adjCurl B x i +
        ∑ j, (η (x - unit j) - η x) • B (x - unit j) j i := by
  simp only [adjCurl, Finset.smul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp only [sub_smul, one_smul, smul_sub]
  abel

namespace Box
variable (U : Box d)

theorem adjCurl_cutoff_mem_solZero (B : Site d → Fin d → Fin d → ℝ)
    (η : Site d → ℝ) (hB : ∀ x i j, B x j i = - B x i j)
    (hη : ∀ x, η x ≠ 0 → ∀ i, U.corner i + 1 < x i ∧ x i + 2 < U.corner i + U.size i) :
    adjCurl (fun x i j => η x * B x i j) ∈ U.solZero := by
  classical
  let J := adjCurl (fun x i j => η x * B x i j)
  have hzero (x : Site d) (i : Fin d) :
      x ∉ U.interior ∨ x + unit i ∉ U.interior → J x i = 0 := by
    intro hx
    unfold J adjCurl
    apply Finset.sum_eq_zero
    intro j _
    have hin (y : Site d) (hy : ∀ k, U.corner k + 1 < y k ∧ y k + 2 < U.corner k + U.size k) :
        (∀ k, 0 ≤ x k - y k ∧ x k - y k ≤ 1) →
        x ∈ U.interior ∧ x + unit i ∈ U.interior := by
      intro hxy
      constructor <;> rw [U.mem_interior] <;> intro k
      · have h := hy k
        have h' := hxy k
        omega
      · have h := hy k
        have h' := hxy k
        simp only [Pi.add_apply]
        by_cases hki : k = i
        · rw [hki, unit_self]
          have h := hy i
          have h' := hxy i
          omega
        · rw [unit_of_ne hki]; omega
    have hηx : η x = 0 := by
      by_contra hn
      have he := hin x (hη x hn) (fun k => by omega)
      exact hx.elim (fun h => h he.1) (fun h => h he.2)
    have hηj : η (x - unit j) = 0 := by
      by_contra hn
      have he := hin (x-unit j) (hη _ hn) (fun k => by
        simp only [Pi.sub_apply]
        by_cases hkj : k = j
        · rw [hkj,unit_self]; omega
        · rw [unit_of_ne hkj]; omega)
      exact hx.elim (fun h => h he.1) (fun h => h he.2)
    change η (x-unit j) * B (x-unit j) j i - η x * B x j i = 0
    rw [hηx,hηj,zero_mul,zero_mul,sub_zero]
  have hdiv (x : Site d) : ∑ i, (J (x-unit i) i - J x i) = 0 := by
    apply sum_adjCurl_sub_eq_zero
    · intro y i j
      rw [hB y i j, mul_neg]
    · intro y i
      have h := hB y i i
      have hh : B y i i = 0 := by linarith
      rw [hh,mul_zero]
  have hs : J ∈ U.edgeSupported := by
    intro x i hx
    apply hzero
    exact Or.inl (fun h => hx (U.mem_edges_of_mem_interior h i))
  have huv : ∀ i, 0 < U.size i ∨ ∀ x, η x = 0 := by
    intro i
    by_cases hi : 0 < U.size i
    · exact Or.inl hi
    · right
      intro x
      by_contra hn
      have h := hη x hn i
      have hsize : U.size i = 0 := by omega
      simp [hsize] at h
      omega
  by_cases hvol : 0 < U.volume
  · change J ∈ U.solZero
    apply (U.mem_solZero_iff_adjDiv hvol).2
    refine ⟨hs, fun x hx => ?_⟩
    by_cases hi : x ∈ U.interior
    · rw [U.adjDiv_interior hi]
      exact hdiv x
    · unfold adjDiv
      have hback (i : Fin d) : J (x-unit i) i = 0 := by
        apply hzero
        right
        simpa using hi
      have hfore (i : Fin d) : J x i = 0 := hzero x i (Or.inl hi)
      simp [hback,hfore]
  · have hv : U.volume = 0 := by omega
    have ⟨i,hi⟩ := Finset.prod_eq_zero_iff.mp (show ∏ j, U.size j = 0 from hv)
    have hê : ∀ x, η x = 0 := (huv i).resolve_left (by simp [hi])
    have hj : J = 0 := by
      funext x i
      simp [J,adjCurl,hê]
    change J ∈ U.solZero
    rw [hj]
    exact U.solZero.zero_mem

end Box
end OrientedLines.Discrete

namespace OrientedLines.Discrete
open Finset
variable {d : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem adjCurl_cutoff_sub_eq_zero
    (B : Site d → Fin d → Fin d → E) (η : Site d → ℝ)
    (x : Site d) (i : Fin d) (hx : η x = 1)
    (hη : ∀ j, η (x-unit j) = 1) :
    adjCurl (fun y j k => η y • B y j k) x i - adjCurl B x i = 0 := by
  rw [adjCurl_cutoff_sub]
  simp [hx,hη]

theorem norm_adjCurl_cutoff_sub_le_scaled
    (B : Site d → Fin d → Fin d → E) (η : Site d → ℝ)
    (x : Site d) (i : Fin d) (ρ σ C : ℝ) (hρ : 0 < ρ) (_hσ : 0 ≤ σ) (hC : 0 ≤ C)
    (hη : |η x - 1| ≤ 1)
    (hηd : ∀ j, |η (x - unit j) - η x| ≤ C/ρ)
    (hV : ‖adjCurl B x i‖ ≤ σ) (hB : ∀ j, ‖B (x-unit j) j i‖ ≤ ρ*σ) :
    ‖adjCurl (fun y j k => η y • B y j k) x i - adjCurl B x i‖ ≤
      (1 + d*C)*σ := by
  rw [adjCurl_cutoff_sub]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs]
  have h1 : |η x - 1| * ‖adjCurl B x i‖ ≤ σ := by
    exact (mul_le_mul hη hV (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h2 : ‖∑ j, (η (x-unit j) - η x) • B (x-unit j) j i‖ ≤ d*(C*σ) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j : Fin d, C*σ := Finset.sum_le_sum fun j _ => by
        rw [norm_smul,Real.norm_eq_abs]
        refine (mul_le_mul (hηd j) (hB j) (norm_nonneg _) (div_nonneg hC hρ.le)).trans_eq ?_
        field_simp
      _ = _ := by simp
  linarith only [h1, h2, show (1+(d:ℝ)*C)*σ=σ+d*(C*σ) by ring]

theorem norm_smul_sub_smul_le
    (a b : ℝ) (u v : E) :
    ‖a • u - b • v‖ ≤ |a| * ‖u-v‖ + |a-b| * ‖v‖ := by
  rw [show a • u - b • v = a • (u-v) + (a-b) • v by
    rw [smul_sub,sub_smul]; abel]
  simpa only [norm_smul,Real.norm_eq_abs] using norm_add_le (a • (u-v)) ((a-b) • v)

theorem norm_adjCurl_cutoff_diff_le
    (B : Site d → Fin d → Fin d → E) (η : Site d → ℝ)
    (x y : Site d) (i : Fin d) (ρ σ C : ℝ)
    (hρ : 0 < ρ) (_hσ : 0 ≤ σ) (hC : 0 ≤ C)
    (hη : |η y - 1| ≤ 1) (hηxy : |η y - η x| ≤ C/ρ)
    (hηd : ∀ j, |η (y-unit j) - η y| ≤ C/ρ)
    (hηdd : ∀ j, |(η (y-unit j)-η y) - (η (x-unit j)-η x)| ≤ C/ρ^2)
    (hV : ‖adjCurl B x i‖ ≤ σ)
    (hVd : ‖adjCurl B y i-adjCurl B x i‖ ≤ σ/ρ)
    (hB : ∀ j, ‖B (x-unit j) j i‖ ≤ ρ*σ)
    (hBd : ∀ j, ‖B (y-unit j) j i - B (x-unit j) j i‖ ≤ σ) :
    ‖(adjCurl (fun z j k => η z • B z j k) y i - adjCurl B y i) -
      (adjCurl (fun z j k => η z • B z j k) x i - adjCurl B x i)‖ ≤
      (1+C+2*d*C)*(σ/ρ) := by
  rw [adjCurl_cutoff_sub,adjCurl_cutoff_sub]
  rw [show ∀ a b c e : E, (a+b)-(c+e) = (a-c)+(b-e) from fun _ _ _ _ => by abel]
  refine (norm_add_le _ _).trans ?_
  rw [← Finset.sum_sub_distrib]
  have h1 : ‖(η y-1) • adjCurl B y i - (η x-1) • adjCurl B x i‖ ≤
      σ/ρ + C/ρ*σ := by
    refine (norm_smul_sub_smul_le _ _ _ _).trans ?_
    rw [show η y-1-(η x-1)=η y-η x by ring]
    exact add_le_add ((mul_le_mul hη hVd (norm_nonneg _) zero_le_one).trans_eq (one_mul _))
      (mul_le_mul hηxy hV (norm_nonneg _) (div_nonneg hC hρ.le))
  have h2 : ‖∑ j : Fin d, ((η (y-unit j)-η y) • B (y-unit j) j i -
        (η (x-unit j)-η x) • B (x-unit j) j i)‖ ≤ d*(C/ρ*σ+C/ρ*σ) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      _ ≤ ∑ j : Fin d, (C/ρ*σ+C/ρ*σ) := Finset.sum_le_sum fun j _ => by
        refine (norm_smul_sub_smul_le _ _ _ _).trans ?_
        apply add_le_add (mul_le_mul (hηd j) (hBd j) (norm_nonneg _) (div_nonneg hC hρ.le))
        refine (mul_le_mul (hηdd j) (hB j) (norm_nonneg _) (div_nonneg hC (sq_nonneg _))).trans_eq ?_
        field_simp
      _ = _ := by simp; ring
  refine (add_le_add h1 h2).trans_eq ?_
  ring
end OrientedLines.Discrete

namespace OrientedLines.Discrete.Box
open Finset
variable (U : Box 3)

noncomputable def boundaryStripEdges (t : ℕ) : Finset (Site 3 × Fin 3) :=
  U.edges.filter fun e => ∃ k : Fin 3, e.1 k ≤ U.corner k + t ∨
    U.corner k + U.size k ≤ e.1 k + t

theorem card_boundaryStripEdges_le (n t : ℕ) (hn : ∀ k, U.size k = n) :
    (U.boundaryStripEdges t).card ≤ 18*(t+1)*(n+1)^2 := by
  classical
  let lo := fun k : Fin 3 => Fintype.piFinset fun j : Fin 3 =>
    if j=k then Finset.Icc (U.corner j) (U.corner j+t)
    else Finset.Icc (U.corner j) (U.corner j+n)
  let hi := fun k : Fin 3 => Fintype.piFinset fun j : Fin 3 =>
    if j=k then Finset.Icc (U.corner j+n-t) (U.corner j+n)
    else Finset.Icc (U.corner j) (U.corner j+n)
  let A := (univ : Finset (Fin 3)).biUnion (fun k => lo k ∪ hi k)
  have hsub : U.boundaryStripEdges t ⊆ A ×ˢ univ := by
    intro e he
    obtain ⟨he,h⟩ := Finset.mem_filter.1 he
    obtain ⟨k,hk⟩ := h
    have hx := U.mem_vertices.1 (U.mem_edges.1 he).1
    simp only [hn] at hx hk
    refine Finset.mem_product.2 ⟨Finset.mem_biUnion.2 ⟨k,mem_univ k,?_⟩, mem_univ _⟩
    rcases hk with hk | hk
    · apply Finset.mem_union_left
      dsimp [lo]
      rw [Fintype.mem_piFinset]
      intro j
      by_cases hj : j=k
      · subst j
        simp [Finset.mem_Icc, (hx k).1, hk]
      · simpa [hj,Finset.mem_Icc] using hx j
    · apply Finset.mem_union_right
      dsimp [hi]
      rw [Fintype.mem_piFinset]
      intro j
      by_cases hj : j=k
      · subst j
        simp [Finset.mem_Icc]
        exact ⟨by omega,(hx k).2⟩
      · simpa [hj,Finset.mem_Icc] using hx j
  have hprod (k : Fin 3) : (∏ j : Fin 3, if j=k then t+1 else n+1) = (t+1)*(n+1)^2 := by
    fin_cases k <;> simp [Fin.prod_univ_three,pow_two,Nat.mul_left_comm,Nat.mul_comm]
  have hlo (k : Fin 3) : (lo k).card = (t+1)*(n+1)^2 := by
    rw [Fintype.card_piFinset]
    rw [← hprod k]
    apply Finset.prod_congr rfl
    intro j _
    split <;> simp [Int.card_Icc] <;> omega
  have hhi (k : Fin 3) : (hi k).card = (t+1)*(n+1)^2 := by
    rw [Fintype.card_piFinset]
    rw [← hprod k]
    apply Finset.prod_congr rfl
    intro j _
    split <;> simp [Int.card_Icc] <;> omega
  have hA : A.card ≤ 6*(t+1)*(n+1)^2 := by
    refine Finset.card_biUnion_le.trans ?_
    calc
      _ ≤ ∑ k : Fin 3, ((lo k).card + (hi k).card) := Finset.sum_le_sum fun k _ =>
        Finset.card_union_le _ _
      _ = _ := by simp [hlo,hhi]; ring
  refine (Finset.card_le_card hsub).trans ?_
  rw [Finset.card_product, Finset.card_univ, Fintype.card_fin]
  calc
    _ ≤ (6*(t+1)*(n+1)^2)*3 := Nat.mul_le_mul_right _ hA
    _ = _ := by ring

theorem sum_edgeWeight_boundaryStripEdges_le (n t : ℕ) (hn : ∀ k, U.size k = n) :
    ∑ e ∈ U.boundaryStripEdges t, U.edgeWeight e.1 e.2 ≤ (18:ℝ)*(t+1)*(n+1)^2 := by
  have hle (e : Site 3 × Fin 3) : U.edgeWeight e.1 e.2 ≤ 1 := by
    unfold edgeWeight
    exact Finset.prod_le_one (fun j _ => (U.faceWeight_pos e.1 j).le)
      (fun j _ => by unfold faceWeight; split <;> norm_num)
  calc
    _ ≤ ∑ _e ∈ U.boundaryStripEdges t, (1:ℝ) := Finset.sum_le_sum fun e _ => hle e
    _ = ((U.boundaryStripEdges t).card:ℝ) := by simp
    _ ≤ _ := by exact_mod_cast U.card_boundaryStripEdges_le n t hn

end OrientedLines.Discrete.Box

namespace OrientedLines.Discrete.Box
open Finset MeasureTheory
open scoped RealInnerProductSpace

variable {d : ℕ} (U : Box d)

/-- Orthogonal projection onto all gradients in the weighted edge inner product. -/
noncomputable def gradientProjection : U.EdgeSpace →L[ℝ] U.EdgeSpace :=
  (LinearMap.range (U.weightedEdgeRestrict.comp gradHom)).starProjection

theorem gradientProjection_eq_zero_of_solZero (J : Site d → Fin d → ℝ) (hJ : J ∈ U.solZero) :
    U.gradientProjection (U.weightedEdgeRestrict J) = 0 := by
  unfold gradientProjection
  apply (Submodule.starProjection_apply_eq_zero_iff _).mpr
  rw [Submodule.mem_orthogonal]
  intro w hw
  obtain ⟨f,rfl⟩ := hw
  change ⟪U.weightedEdgeRestrict (grad f), U.weightedEdgeRestrict J⟫ = 0
  rw [U.inner_weightedEdgeRestrict,U.edgeInner_comm]
  exact hJ.2 f

theorem norm_gradientProjection_le_of_solZero (V J : Site d → Fin d → ℝ) (hJ : J ∈ U.solZero) :
    ‖U.gradientProjection (U.weightedEdgeRestrict V)‖^2 ≤ U.edgeInner (V-J) (V-J) := by
  have he : U.gradientProjection (U.weightedEdgeRestrict V) =
      U.gradientProjection (U.weightedEdgeRestrict (V-J)) := by
    rw [map_sub,map_sub,U.gradientProjection_eq_zero_of_solZero J hJ,sub_zero]
  rw [he, ← U.norm_sq_weightedEdgeRestrict]
  exact pow_le_pow_left₀ (norm_nonneg _) ((LinearMap.range (U.weightedEdgeRestrict.comp
    gradHom)).norm_starProjection_apply_le _) _

end OrientedLines.Discrete.Box

namespace OrientedLines.Discrete.Box
open Finset MeasureTheory
variable (U : Box 3) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem integral_edgeInner_boundaryStrip_le (n t : ℕ) (hn : ∀ k, U.size k = n) (hn₀ : 0 < n)
    (F : Ω → Site 3 → Fin 3 → ℝ) (σ : ℝ)
    (hI : ∀ e ∈ U.edges, Integrable (fun ω => (F ω e.1 e.2)^2) μ)
    (hzero : ∀ e ∈ U.edges, e ∉ U.boundaryStripEdges t → ∀ᵐ ω ∂μ, F ω e.1 e.2 = 0)
    (hbd : ∀ e ∈ U.boundaryStripEdges t, (∫ ω, (F ω e.1 e.2)^2 ∂μ) ≤ σ^2) :
    Integrable (fun ω => U.edgeInner (F ω) (F ω)) μ ∧
    (∫ ω, U.edgeInner (F ω) (F ω) ∂μ) ≤ 72*(t+1)/(n:ℝ)*σ^2 := by
  classical
  have hvol : (U.volume : ℝ) = (n:ℝ)^3 := by simp [Box.volume,hn]
  have hv : 0 < (U.volume:ℝ) := by rw [hvol]; positivity
  let g := fun (e : Site 3 × Fin 3) ω => U.edgeWeight e.1 e.2 * (F ω e.1 e.2)^2
  have hIg (e : Site 3 × Fin 3) (he : e ∈ U.edges) : Integrable (g e) μ :=
    (hI e he).const_mul _
  have heq : (fun ω => U.edgeInner (F ω) (F ω)) =
      fun ω => (∑ e ∈ U.edges, g e ω) / U.volume := by
    funext ω
    unfold edgeInner
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    dsimp [g]
    ring
  rw [heq]
  refine ⟨(integrable_finsetSum _ hIg).div_const _,?_⟩
  rw [integral_div,integral_finsetSum _ hIg]
  have hsub : U.boundaryStripEdges t ⊆ U.edges := Finset.filter_subset _ _
  have hsum : (∑ e ∈ U.edges, ∫ ω, g e ω ∂μ) =
      ∑ e ∈ U.boundaryStripEdges t, ∫ ω, g e ω ∂μ := by
    symm
    apply Finset.sum_subset hsub
    intro e he hne
    have h := hzero e he hne
    have hae : g e =ᵐ[μ] (fun _ => 0) := by
      filter_upwards [h] with ω hω
      simp [g,hω]
    rw [integral_congr_ae hae,integral_zero]
  rw [hsum]
  have hsumle : (∑ e ∈ U.boundaryStripEdges t, ∫ ω, g e ω ∂μ) ≤
      ((18:ℝ)*(t+1)*(n+1)^2)*σ^2 := by
    calc
      _ ≤ ∑ e ∈ U.boundaryStripEdges t, U.edgeWeight e.1 e.2 * σ^2 := by
        apply Finset.sum_le_sum
        intro e he
        dsimp [g]
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left (hbd e he) (U.edgeWeight_pos _ _).le
      _ = _ * σ^2 := (Finset.sum_mul ..).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right (U.sum_edgeWeight_boundaryStripEdges_le n t hn) (sq_nonneg _)
  refine (div_le_div_of_nonneg_right hsumle hv.le).trans ?_
  rw [hvol]
  have hnr : 1 ≤ (n:ℝ) := by exact_mod_cast hn₀
  have hs : ((n:ℝ)+1)^2 ≤ (2*n)^2 := by
    apply pow_le_pow_left₀ (by positivity)
    linarith
  calc
    _ ≤ ((18:ℝ)*(t+1)*(2*n)^2)*σ^2/(n:ℝ)^3 := by
      gcongr
    _ = _ := by field_simp; ring

end OrientedLines.Discrete.Box

namespace OrientedLines.Discrete.Box
open Finset MeasureTheory Filter
open scoped RealInnerProductSpace

variable (U : Box 3) {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem integral_gradientProjection_boundaryStrip_le (n t : ℕ)
    (hn : ∀ k, U.size k = n) (hn₀ : 0 < n)
    (V J : Ω → Site 3 → Fin 3 → ℝ) (σ : ℝ)
    (hV : AEStronglyMeasurable (fun ω => U.weightedEdgeRestrict (V ω)) μ)
    (hJ : ∀ᵐ ω ∂μ, J ω ∈ U.solZero)
    (hI : ∀ e ∈ U.edges, Integrable (fun ω => (V ω e.1 e.2-J ω e.1 e.2)^2) μ)
    (hzero : ∀ e ∈ U.edges, e ∉ U.boundaryStripEdges t →
      ∀ᵐ ω ∂μ, V ω e.1 e.2-J ω e.1 e.2 = 0)
    (hbd : ∀ e ∈ U.boundaryStripEdges t,
      (∫ ω, (V ω e.1 e.2-J ω e.1 e.2)^2 ∂μ) ≤ σ^2) :
    (∫ ω, ‖U.gradientProjection (U.weightedEdgeRestrict (V ω))‖^2 ∂μ) ≤
      72*(t+1)/(n:ℝ)*σ^2 := by
  let F := fun ω => V ω - J ω
  obtain ⟨hi,hb⟩ := U.integral_edgeInner_boundaryStrip_le n t hn hn₀ F σ hI hzero hbd
  let A := fun ω => ‖U.gradientProjection (U.weightedEdgeRestrict (V ω))‖^2
  have hle : ∀ᵐ ω ∂μ, A ω ≤ U.edgeInner (F ω) (F ω) := by
    filter_upwards [hJ] with ω hω
    exact U.norm_gradientProjection_le_of_solZero (V ω) (J ω) hω
  have hm : AEStronglyMeasurable A μ := by
    apply AEStronglyMeasurable.pow
    exact (U.gradientProjection.continuous.comp_aestronglyMeasurable hV).norm
  have hAi : Integrable A μ := hi.mono' hm (by
    filter_upwards [hle] with ω hω
    rwa [Real.norm_of_nonneg (sq_nonneg _)])
  exact (integral_mono_ae hAi hi hle).trans hb

end OrientedLines.Discrete.Box

namespace OrientedLines.Discrete.Box
open Finset MeasureTheory Filter
variable (U : Box 3)

theorem adjCurl_cutoff_eq_of_notMem_boundaryStripEdges
    (B : Site 3 → Fin 3 → Fin 3 → ℝ) (η : Site 3 → ℝ) (t : ℕ)
    (hη : ∀ x, (∀ j, U.corner j + t ≤ x j ∧ x j + t ≤ U.corner j + U.size j) → η x = 1)
    (e : Site 3 × Fin 3) (he : e ∈ U.edges) (hne : e ∉ U.boundaryStripEdges t) :
    adjCurl (fun x i j => η x*B x i j) e.1 e.2 = adjCurl B e.1 e.2 := by
  have hfar (j : Fin 3) : U.corner j + (t:ℤ) < e.1 j ∧
      e.1 j + (t:ℤ) < U.corner j + U.size j := by
    have h := fun h : e.1 j ≤ U.corner j+t ∨ U.corner j+U.size j ≤ e.1 j+t =>
      hne (Finset.mem_filter.2 ⟨he,⟨j,h⟩⟩)
    refine ⟨lt_of_not_ge (fun hj => h (Or.inl hj)), lt_of_not_ge (fun hj => h (Or.inr hj))⟩
  have hx : η e.1 = 1 := hη _ fun j => ⟨(hfar j).1.le,(hfar j).2.le⟩
  have hy (i : Fin 3) : η (e.1-unit i) = 1 := by
    apply hη
    intro j
    have h := hfar j
    simp only [Pi.sub_apply]
    by_cases hji : j=i
    · subst j
      rw [unit_self]; omega
    · rw [unit_of_ne hji]; omega
  apply sub_eq_zero.mp
  simpa only [smul_eq_mul] using adjCurl_cutoff_sub_eq_zero B η e.1 e.2 hx hy

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
theorem integral_gradientProjection_adjCurl_le (n t : ℕ)
    (hn : ∀ j, U.size j = n) (hn₀ : 0 < n)
    (B : Ω → Site 3 → Fin 3 → Fin 3 → ℝ) (η : Site 3 → ℝ) (σ : ℝ)
    (hB : ∀ ω x i j, B ω x j i = -B ω x i j)
    (hη₀ : ∀ x, η x ≠ 0 → ∀ i, U.corner i+1 < x i ∧ x i+2 < U.corner i+U.size i)
    (hη₁ : ∀ x, (∀ j, U.corner j+t ≤ x j ∧ x j+t ≤ U.corner j+U.size j) → η x=1)
    (hV : AEStronglyMeasurable (fun ω => U.weightedEdgeRestrict (adjCurl (B ω))) μ)
    (hI : ∀ e ∈ U.edges, Integrable (fun ω =>
      (adjCurl (B ω) e.1 e.2 - adjCurl (fun x i j => η x*B ω x i j) e.1 e.2)^2) μ)
    (hbd : ∀ e ∈ U.boundaryStripEdges t,
      (∫ ω, (adjCurl (B ω) e.1 e.2 - adjCurl (fun x i j => η x*B ω x i j) e.1 e.2)^2 ∂μ) ≤ σ^2) :
    (∫ ω, ‖U.gradientProjection (U.weightedEdgeRestrict (adjCurl (B ω)))‖^2 ∂μ) ≤
      72*(t+1)/(n:ℝ)*σ^2 := by
  apply U.integral_gradientProjection_boundaryStrip_le n t hn hn₀
    (fun ω => adjCurl (B ω)) (fun ω => adjCurl (fun x i j => η x*B ω x i j)) σ hV _ hI _ hbd
  · exact Eventually.of_forall (fun ω => U.adjCurl_cutoff_mem_solZero (B ω) η (hB ω) hη₀)
  · intro e he hne
    exact Eventually.of_forall fun ω => sub_eq_zero.mpr
      (U.adjCurl_cutoff_eq_of_notMem_boundaryStripEdges (B ω) η t hη₁ e he hne).symm

end OrientedLines.Discrete.Box
