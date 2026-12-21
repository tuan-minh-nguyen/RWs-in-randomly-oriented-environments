module

public import OrientedLines.Discrete.CellJumpRates
public import OrientedLines.Discrete.PotentialMoments

/-! # Testing the minimizing correctors

The Euler equations for the two potentials combine into equations for their sum and
difference. The signed rate estimates apply to these two functions because they agree
on the boundary.
-/

@[expose] public section

open Finset

namespace OrientedLines.Discrete.Box

variable {d : ℕ} (U : Box d)

/-- The two potentials used in the Moser argument. -/
def correctorCopy (u ψ : Site d → ℝ) (b : Bool) : Site d → ℝ :=
  if b then ψ + u else ψ - u

private theorem paired_corrector_test
    (κ : Site d → Fin d → Fin d → ℝ) (p q : Fin d → ℝ)
    (u ψ : Site d → ℝ) (j : Site d → Fin d → ℝ)
    (hj : j ∈ U.solZero)
    (hψ : ∀ e ∈ U.edges, grad ψ e.1 e.2 =
      (constField q + j - U.streamOp κ (constField p + grad u)) e.1 e.2)
    (heuler : ∀ h ∈ U.zeroBoundary,
      U.edgeInner (grad h) (constField p + grad u + U.streamOp κ (grad ψ)) = 0)
    (h : Bool → Site d → ℝ) (hh : h true - h false ∈ U.zeroBoundary) :
    ∑ b : Bool, (U.edgeInner (grad (h b)) (grad (correctorCopy u ψ b)) +
      (if b then (1 : ℝ) else -1) *
        U.edgeInner (grad (h b)) (U.streamOp κ (grad (correctorCopy u ψ b))))
      = ∑ b : Bool, U.edgeInner (grad (h b)) (constField q - U.streamOp κ (constField p)) := by
  have horth (b : Bool) : U.edgeInner (grad (h b)) j = 0 := by
    rw [U.edgeInner_comm]
    exact hj.2 (h b)
  have hp : U.edgeInner (grad (h true - h false)) (constField p) = 0 := by
    rw [U.edgeInner_comm]
    exact U.edgeInner_grad_eq_zero_of_const_along (fun _ _ _ => rfl) hh
  have hE := heuler (h true - h false) hh
  have hgrad : grad (h true - h false) = grad (h true) - grad (h false) :=
    map_sub gradHom _ _
  have hψ' : ∀ e ∈ U.edges, (grad ψ + U.streamOp κ (grad u)) e.1 e.2 =
      (constField q - U.streamOp κ (constField p) + j) e.1 e.2 := by
    intro e he
    have h0 := hψ e he
    rw [U.streamOp_add] at h0
    simp only [Pi.add_apply, Pi.sub_apply] at h0 ⊢
    linarith only [h0]
  have hs (b : Bool) :
      U.edgeInner (grad (h b)) (grad ψ) + U.edgeInner (grad (h b)) (U.streamOp κ (grad u)) =
        U.edgeInner (grad (h b)) (constField q - U.streamOp κ (constField p)) := by
    rw [← U.edgeInner_add_right, U.edgeInner_congr_right hψ', U.edgeInner_add_right, horth b, add_zero]
  have hsub (F G Q : Site d → Fin d → ℝ) : U.edgeInner (F - G) Q =
      U.edgeInner F Q - U.edgeInner G Q := by
    rw [U.edgeInner_comm, U.edgeInner_sub_right, U.edgeInner_comm Q F, U.edgeInner_comm Q G]
  rw [hgrad] at hE hp
  simp only [hsub, U.edgeInner_add_right] at hE hp
  have h1 : grad (ψ + u) = grad ψ + grad u := map_add gradHom _ _
  have h2 : grad (ψ - u) = grad ψ - grad u := map_sub gradHom _ _
  have h3 : U.streamOp κ (grad ψ - grad u) =
      U.streamOp κ (grad ψ) - U.streamOp κ (grad u) := map_sub (U.streamHom κ) _ _
  simp only [Fintype.sum_bool, correctorCopy, if_true, Bool.false_eq_true, if_false,
    h1, h2, h3, U.streamOp_add, U.edgeInner_sub_right, U.edgeInner_add_right]
  simp only [U.edgeInner_sub_right] at hs
  linarith only [hE,hp,hs true,hs false]

/-- The minimizing pair satisfies the joined equation of Proposition 5.1. -/
theorem minimiser_corrector_test (i : Fin d) (hU : 0 < U.volume)
    (κ : Site d → Fin d → Fin d → ℝ) (p q : Fin d → ℝ) (ψ : Site d → ℝ)
    (hψ : ∀ e ∈ U.edges,
      grad ψ e.1 e.2 = U.residual (fun _ _ => 1) κ
        (U.minimiser hU (fun _ _ => zero_lt_one) κ (p,q)) e.1 e.2)
    (h : Bool → Site d → ℝ) (hh : h true - h false ∈ U.zeroBoundary) :
    let u : Site d → ℝ := U.minimisingPotential hU (fun _ _ => zero_lt_one) κ (p,q)
    ∑ b : Bool, (U.edgeInner (grad (h b)) (grad (correctorCopy u ψ b)) +
      (if b then (1 : ℝ) else -1) *
        U.edgeInner (grad (h b)) (U.streamOp κ (grad (correctorCopy u ψ b))))
      = ∑ b : Bool, U.edgeInner (grad (h b)) (constField q - U.streamOp κ (constField p)) := by
  dsimp only
  let z := U.minimiser hU (fun _ _ => zero_lt_one) κ (p,q)
  let u : Site d → ℝ := U.minimisingPotential hU (fun _ _ => zero_lt_one) κ (p,q)
  have hF : z.1 = constField p + grad u := U.minimiser_fst_eq_potential i hU _ κ (p,q)
  obtain ⟨_, hJ⟩ := U.isAdmissible_minimiser hU (fun _ _ => zero_lt_one) κ (p,q)
  let j := z.2 - constField q
  have hj : j ∈ U.solZero := hJ
  have hG : z.2 = constField q + j := by dsimp [j]; abel
  have hres : U.residual (fun _ _ => 1) κ z = z.2 - U.streamOp κ z.1 := by
    simp only [residual, inv_one]
    funext x k
    simp [mulHom_apply]
  have hψ' : ∀ e ∈ U.edges, grad ψ e.1 e.2 =
      (constField q + j - U.streamOp κ (constField p + grad u)) e.1 e.2 := by
    intro e he
    have ht := hψ e he
    change _ = U.residual (fun _ _ => 1) κ z e.1 e.2 at ht
    rwa [hres,hF,hG] at ht
  refine U.paired_corrector_test κ p q u ψ j hj hψ' ?_ h hh
  intro g hg
  have ht := U.edgeInner_euler (U.energyBil_minimiser hU (fun _ _ => zero_lt_one) κ (p,q)) hg
  change U.edgeInner (grad g) (mulHom (fun _ _ => 1) z.1 +
    U.streamOp κ (U.residual (fun _ _ => 1) κ z)) = 0 at ht
  have hmul : mulHom (fun _ _ => 1) z.1 = z.1 := by funext x k; simp [mulHom_apply]
  rwa [hmul, ← U.streamOp_congr κ hψ, hF] at ht

private theorem sum_cellEdgeRate_endpoints_le (hU : 0 < U.volume) (g : Site d → ℝ)
    (hg : ∀ x ∈ U.vertices, 0 ≤ g x) :
    ∑ x : ↥U.vertices, ∑ y : ↥U.vertices, U.cellEdgeRate x y * (g x.val + g y.val)
      ≤ 8 * (d : ℝ) * ∑ x : ↥U.vertices, U.vertexWeight x.val * g x.val := by
  simp_rw [mul_add, Finset.sum_add_distrib]
  have he : (∑ x : ↥U.vertices, ∑ y : ↥U.vertices, U.cellEdgeRate x y * g y.val) =
      ∑ x : ↥U.vertices, ∑ y : ↥U.vertices, U.cellEdgeRate x y * g x.val := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [U.cellEdgeRate_symm y x]
  rw [he, ← two_mul]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← Finset.sum_mul]
  have hh := mul_le_mul_of_nonneg_right (U.sum_cellEdgeRate_le hU x) (hg x.val x.property)
  linarith only [hh]

/-- Regularized gradient estimate in the Moser iteration for the actual minimizing
potentials. The negative part of each interior rate is bounded by the low-frequency
drift, and the rates between boundary vertices cancel between the two copies. -/
theorem minimiser_corrector_moser_gradient (i : Fin d) (hU : 0 < U.volume)
    (κ : Site d → Fin d → Fin d → ℝ) (hκ : ∀ z i j, κ z i j = -κ z j i)
    (v : Site d → Fin d → ℝ) (hv : ∀ z i, v (z + unit i) i = v z i)
    (hcurl : ∀ z i, (∑ j, (κ z i j - κ (z - unit j) i j)) = -4 * v z i)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ∀ x ∈ U.interior, ∀ i, |v x i| ≤ 1 / 2 + ε)
    {a k : ℝ} (ha : a ≠ 0) (hk : 2 ≤ k) (hsmall : 32768 * k ^ 4 * ε ≤ 1)
    (p q : Fin d → ℝ) (ψ : Site d → ℝ)
    (hψ : ∀ e ∈ U.edges,
      grad ψ e.1 e.2 = U.residual (fun _ _ => 1) κ
        (U.minimiser hU (fun _ _ => zero_lt_one) κ (p,q)) e.1 e.2)
    {S : ℝ} (hS : 0 ≤ S)
    (hQ : ∀ e ∈ U.edges, |(constField q - U.streamOp κ (constField p)) e.1 e.2| ≤ S) :
    let u : Site d → ℝ := U.minimisingPotential hU (fun _ _ => zero_lt_one) κ (p,q)
    let f := correctorCopy u ψ
    ∑ b : Bool, U.edgeInner (grad (fun x => moserW a (f b x) ^ (k / 2)))
      (grad (fun x => moserW a (f b x) ^ (k / 2))) ≤
      2048 ^ 2 * 4 * (d : ℝ) * k ^ 8 * S ^ 2 *
        ∑ b : Bool, U.inner (fun x => moserW a (f b x) ^ (k - 2)) (fun _ => 1) := by
  dsimp only
  let u : Site d → ℝ := U.minimisingPotential hU (fun _ _ => zero_lt_one) κ (p,q)
  let f := correctorCopy u ψ
  let h (b : Bool) (x : Site d) := moserPhi' k a (f b x)
  let Q := constField q - U.streamOp κ (constField p)
  have hu : u ∈ U.zeroBoundary := (U.minimisingPotential hU (fun _ _ => zero_lt_one) κ (p,q)).property
  have hf (x : Site d) (hx : x ∉ U.interior) : f false x = f true x := by
    simp [f,correctorCopy,hu x hx]
  have hh : h true - h false ∈ U.zeroBoundary := by
    intro x hx
    change h true x - h false x = 0
    simp only [h,hf x hx,sub_self]
  have ht := U.minimiser_corrector_test i hU κ p q ψ hψ h hh
  change (∑ b : Bool, (U.edgeInner (grad (h b)) (grad (f b)) +
    (if b then (1 : ℝ) else -1) * U.edgeInner (grad (h b)) (U.streamOp κ (grad (f b))))) =
      ∑ b : Bool, U.edgeInner (grad (h b)) Q at ht
  have htest :
      (∑ b : Bool, (-∑ x : ↥U.vertices,
        h b x.val * jumpGenerator (U.cellRate κ b) (fun y => f b y.val) x)) ≤
      S * ∑ b : Bool, ∑ x : ↥U.vertices, ∑ y : ↥U.vertices,
        U.cellEdgeRate x y * |h b y.val - h b x.val| := by
    simp_rw [U.test_cellRate hU, ← Finset.mul_sum, ht, U.sum_cellEdgeRate_even hU _ _
      (fun t => abs_neg t)]
    have hL (b : Bool) : (U.volume : ℝ) / 2 * U.edgeInner (grad (h b)) Q ≤
        2 * S * ∑ e ∈ U.edges, U.edgeWeight e.1 e.2 * |grad (h b) e.1 e.2| := by
      unfold edgeInner
      have heq : (U.volume : ℝ) / 2 *
          ((∑ e ∈ U.edges, U.edgeWeight e.1 e.2 * grad (h b) e.1 e.2 * Q e.1 e.2) /
            U.volume) = 1 / 2 *
              ∑ e ∈ U.edges, U.edgeWeight e.1 e.2 * grad (h b) e.1 e.2 * Q e.1 e.2 := by
        field_simp [show (U.volume : ℝ) ≠ 0 by exact_mod_cast hU.ne']
      rw [heq, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun e he => ?_
      have hp : grad (h b) e.1 e.2 * Q e.1 e.2 ≤
          |grad (h b) e.1 e.2| * S := by
        calc
          _ ≤ |grad (h b) e.1 e.2 * Q e.1 e.2| := le_abs_self _
          _ = |grad (h b) e.1 e.2| * |Q e.1 e.2| := abs_mul _ _
          _ ≤ _ := mul_le_mul_of_nonneg_left (hQ e he) (abs_nonneg _)
      have hp' := mul_le_mul_of_nonneg_left hp (U.edgeWeight_pos e.1 e.2).le
      have hn : 0 ≤ U.edgeWeight e.1 e.2 * |grad (h b) e.1 e.2| * S :=
        mul_nonneg (mul_nonneg (U.edgeWeight_pos _ _).le (abs_nonneg _)) hS
      nlinarith only [hp',hn]
    rw [Finset.mul_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun b _ => by
      linarith only [hL b]
  have hneg : ∀ b (x y : ↥U.vertices), ¬ (x.val ∉ U.interior ∧ y.val ∉ U.interior) →
      -(ε * U.cellEdgeRate x y) ≤ U.cellRate κ b x y := by
    intro b x y hxy
    apply U.cellRate_lower hU κ hκ v hv hcurl hε b x y
    by_cases hx : x.val ∈ U.interior
    · exact Or.inl hx
    · exact Or.inr (by by_contra hy; exact hxy ⟨hx,hy⟩)
  have hW := joined_moserWpow_le (V := ↥U.vertices) ha hk hε0
    (w := U.cellEdgeRate) (A := U.cellRate κ)
    (f := fun b x => f b x.val)
    (U.cellEdgeRate_nonneg hU) (U.cellRate_pair κ) (U.cellRate_copies κ)
    (U.cellRate_stationary hU κ) (fun x => x.val ∉ U.interior)
    (fun x hx => hf x.val hx) hneg hsmall htest
  have hW' : (∑ b : Bool, 2 * (U.volume : ℝ) *
      U.edgeInner (grad (fun x => moserW a (f b x) ^ (k / 2)))
        (grad (fun x => moserW a (f b x) ^ (k / 2)))) ≤
      2048 ^ 2 * k ^ 8 * S ^ 2 *
        ∑ b : Bool, ∑ x : ↥U.vertices, ∑ y : ↥U.vertices,
          U.cellEdgeRate x y * (moserW a (f b x.val) ^ (k - 2) + moserW a (f b y.val) ^ (k - 2)) := by
    have he (b : Bool) : (∑ x : ↥U.vertices, ∑ y : ↥U.vertices,
        U.cellEdgeRate x y * (moserW a (f b y.val) ^ (k / 2) - moserW a (f b x.val) ^ (k / 2)) ^ 2) =
        2 * (U.volume : ℝ) * U.edgeInner (grad (fun x => moserW a (f b x) ^ (k / 2)))
          (grad (fun x => moserW a (f b x) ^ (k / 2))) :=
      U.sum_cellEdgeRate_sq hU (fun x => moserW a (f b x) ^ (k / 2))
    simpa only [he] using hW
  have hbound := Finset.sum_le_sum (fun b (_ : b ∈ (univ : Finset Bool)) =>
    U.sum_cellEdgeRate_endpoints_le hU (fun x => moserW a (f b x) ^ (k - 2))
      (fun x _ => Real.rpow_nonneg (moserW_nonneg _) _))
  have hW'' := hW'.trans (mul_le_mul_of_nonneg_left hbound
    (show 0 ≤ 2048 ^ 2 * k ^ 8 * S ^ 2 by positivity))
  simp only [← Finset.mul_sum] at hW''
  have hvol : 0 < (U.volume : ℝ) := by exact_mod_cast hU
  change ∑ b : Bool, U.edgeInner (grad (fun x => moserW a (f b x) ^ (k / 2)))
      (grad (fun x => moserW a (f b x) ^ (k / 2))) ≤
      2048 ^ 2 * 4 * (d : ℝ) * k ^ 8 * S ^ 2 *
        ∑ b : Bool, U.inner (fun x => moserW a (f b x) ^ (k - 2)) (fun _ => 1)
  simp only [inner, mul_one, Finset.sum_subtype U.vertices (fun _ => Iff.rfl)]
  rw [← Finset.sum_div, ← mul_div_assoc, le_div_iff₀ hvol]
  nlinarith only [hW'']

end OrientedLines.Discrete.Box
