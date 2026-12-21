module

public import OrientedLines.Discrete.FreeDirection
public import OrientedLines.Discrete.JoinedMoser

/-! # Weighted rates of a rectangular cell

The finite vertex matrix is obtained by testing the edge form against single-vertex
functions. Its skew part annihilates constants, including on the boundary. The interior
generator formula determines its signed rates on every pair touching the interior.
-/

@[expose] public section

open Finset

namespace OrientedLines.Discrete.Box

variable {d : ℕ} (U : Box d)

/-- The function on the lattice supported at a single vertex. -/
noncomputable def vertexDelta (x : ↥U.vertices) (y : Site d) : ℝ :=
  if y = x.val then 1 else 0

@[simp] theorem vertexDelta_self (x : ↥U.vertices) : U.vertexDelta x x.val = 1 := by simp [vertexDelta]

private theorem sum_vertexDelta (f : Site d → ℝ) (x : ↥U.vertices) :
    (∑ y : ↥U.vertices, f y.val • U.vertexDelta y) x.val = f x.val := by
  classical
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vertexDelta, mul_ite, mul_one, mul_zero]
  simp only [← Subtype.ext_iff]
  simp

private theorem grad_sum_vertexDelta (f : Site d → ℝ) {e : Site d × Fin d}
    (he : e ∈ U.edges) :
    grad (∑ y : ↥U.vertices, f y.val • U.vertexDelta y) e.1 e.2 = grad f e.1 e.2 := by
  obtain ⟨hx, hy⟩ := U.mem_edges.mp he
  unfold grad
  rw [U.sum_vertexDelta f ⟨e.1 + unit e.2, hy⟩, U.sum_vertexDelta f ⟨e.1, hx⟩]

/-- Matrix of the unnormalized edge form of a linear edge operator. -/
noncomputable def vertexCoeff (T : (Site d → Fin d → ℝ) →ₗ[ℝ] (Site d → Fin d → ℝ))
    (x y : ↥U.vertices) : ℝ :=
  (U.volume : ℝ) * U.edgeInner (grad (U.vertexDelta x)) (T (grad (U.vertexDelta y)))

private theorem vertexCoeff_apply_adjDiv (hU : 0 < U.volume)
    (T : (Site d → Fin d → ℝ) →ₗ[ℝ] (Site d → Fin d → ℝ)) (x y : ↥U.vertices) :
    U.vertexCoeff T x y = U.vertexWeight x.val * U.adjDiv (T (grad (U.vertexDelta y))) x.val := by
  classical
  rw [vertexCoeff, U.edgeInner_grad, inner]
  simp only [vertexDelta, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq', if_pos x.property]
  field_simp [show (U.volume : ℝ) ≠ 0 by exact_mod_cast hU.ne']

private theorem sum_vertexCoeff_mul (hU : 0 < U.volume)
    (T : (Site d → Fin d → ℝ) →ₗ[ℝ] (Site d → Fin d → ℝ))
    (hT : ∀ F G, (∀ e ∈ U.edges, F e.1 e.2 = G e.1 e.2) →
      ∀ e ∈ U.edges, T F e.1 e.2 = T G e.1 e.2)
    (f : Site d → ℝ) (x : ↥U.vertices) :
    ∑ y : ↥U.vertices, U.vertexCoeff T x y * f y.val =
      U.vertexWeight x.val * U.adjDiv (T (grad f)) x.val := by
  let L := (U.edgeInnerBil (grad (U.vertexDelta x))).comp (T.comp gradHom)
  have hL (g : Site d → ℝ) : L g = U.edgeInner (grad (U.vertexDelta x)) (T (grad g)) := rfl
  calc
    _ = (U.volume : ℝ) * ∑ y : ↥U.vertices, L (f y.val • U.vertexDelta y) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [map_smul, hL]
      simp only [vertexCoeff, smul_eq_mul]; ring
    _ = (U.volume : ℝ) * L (∑ y : ↥U.vertices, f y.val • U.vertexDelta y) := by
      rw [map_sum]
    _ = (U.volume : ℝ) * U.edgeInner (grad (U.vertexDelta x)) (T (grad f)) := by
      rw [hL, U.edgeInner_congr_right (hT _ _ (fun e he => U.grad_sum_vertexDelta f he))]
    _ = _ := by
      rw [U.edgeInner_grad, inner]
      simp only [vertexDelta, mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
      rw [Finset.sum_ite_eq', if_pos x.property]
      field_simp [show (U.volume : ℝ) ≠ 0 by exact_mod_cast hU.ne']

private theorem sum_vertexCoeff (hU : 0 < U.volume)
    (T : (Site d → Fin d → ℝ) →ₗ[ℝ] (Site d → Fin d → ℝ))
    (hT : ∀ F G, (∀ e ∈ U.edges, F e.1 e.2 = G e.1 e.2) →
      ∀ e ∈ U.edges, T F e.1 e.2 = T G e.1 e.2)
    (x : ↥U.vertices) : ∑ y : ↥U.vertices, U.vertexCoeff T x y = 0 := by
  have h := U.sum_vertexCoeff_mul hU T hT (fun _ => 1) x
  rw [show grad (fun _ : Site d => 1) = 0 by funext y i; simp [grad],
    map_zero, adjDiv] at h
  simpa using h

/-- Symmetric edge weights between vertices, with zero diagonal. -/
noncomputable def cellEdgeRate (x y : ↥U.vertices) : ℝ :=
  if x = y then 0 else -U.vertexCoeff LinearMap.id x y

/-- The skew part of the unnormalized vertex matrix. -/
noncomputable def cellSkew (κ : Site d → Fin d → Fin d → ℝ) (x y : ↥U.vertices) : ℝ :=
  U.vertexCoeff (U.streamHom κ) x y

theorem cellEdgeRate_symm (x y : ↥U.vertices) : U.cellEdgeRate x y = U.cellEdgeRate y x := by
  classical
  unfold cellEdgeRate vertexCoeff
  by_cases h : x = y
  · simp [h]
  · simp only [h, Ne.symm h, if_false, LinearMap.id_apply, U.edgeInner_comm (grad (U.vertexDelta x))]

theorem cellEdgeRate_nonneg (hU : 0 < U.volume) (x y : ↥U.vertices) :
    0 ≤ U.cellEdgeRate x y := by
  classical
  by_cases h : x = y
  · simp [cellEdgeRate, h]
  rw [cellEdgeRate, if_neg h, U.vertexCoeff_apply_adjDiv hU]
  change 0 ≤ -(U.vertexWeight x.val * U.adjDiv (grad (U.vertexDelta y)) x.val)
  have hxy : x.val ≠ y.val := fun he => h (Subtype.ext he)
  have hdx : U.vertexDelta y x.val = 0 := by simp [vertexDelta, hxy]
  have hd0 (z : Site d) : 0 ≤ U.vertexDelta y z := by unfold vertexDelta; split <;> norm_num
  rw [adjDiv]
  have hp : ∀ i : Fin d, (if x.val - unit i ∈ U.vertices then
      U.edgeWeight (x.val - unit i) i * grad (U.vertexDelta y) (x.val - unit i) i else 0) ≤ 0 := by
    intro i
    split
    · rw [grad, sub_add_cancel, hdx, zero_sub]
      exact mul_nonpos_of_nonneg_of_nonpos (U.edgeWeight_pos _ _).le (neg_nonpos.mpr (hd0 _))
    · rfl
  have hm : ∀ i : Fin d, 0 ≤ (if x.val + unit i ∈ U.vertices then
      U.edgeWeight x.val i * grad (U.vertexDelta y) x.val i else 0) := by
    intro i
    split
    · rw [grad, hdx, sub_zero]
      exact mul_nonneg (U.edgeWeight_pos _ _).le (hd0 _)
    · rfl
  exact neg_nonneg.mpr (mul_nonpos_of_nonneg_of_nonpos (U.vertexWeight_pos _).le
    (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr (le_trans (Finset.sum_nonpos fun i _ => hp i) (Finset.sum_nonneg fun i _ => hm i)))
      (U.vertexWeight_pos _).le))

theorem cellSkew_skew (κ : Site d → Fin d → Fin d → ℝ) (x y : ↥U.vertices) :
    U.cellSkew κ x y = -U.cellSkew κ y x := by
  unfold cellSkew vertexCoeff
  change (U.volume : ℝ) * U.edgeInner _ (U.streamOp κ _) = -((U.volume : ℝ) * U.edgeInner _ (U.streamOp κ _))
  rw [U.edgeInner_streamOp, U.edgeInner_streamOp, U.streamForm_skew κ (grad (U.vertexDelta x)), mul_neg]

theorem cellSkew_sum (hU : 0 < U.volume) (κ : Site d → Fin d → Fin d → ℝ) (x : ↥U.vertices) :
    ∑ y, U.cellSkew κ x y = 0 :=
  U.sum_vertexCoeff hU (U.streamHom κ) (fun _ _ h e _ => congrFun (congrFun (U.streamOp_congr κ h) e.1) e.2) x

@[simp] theorem cellSkew_self (κ : Site d → Fin d → Fin d → ℝ) (x : ↥U.vertices) :
    U.cellSkew κ x x = 0 := by
  have h := U.cellSkew_skew κ x x
  linarith

/-- The rates of the two equations, with opposite skew parts. -/
noncomputable def cellRate (κ : Site d → Fin d → Fin d → ℝ) (b : Bool) (x y : ↥U.vertices) : ℝ :=
  (U.cellEdgeRate x y - (if b then (1 : ℝ) else -1) * U.cellSkew κ x y) / 2

theorem cellRate_pair (κ : Site d → Fin d → Fin d → ℝ) (b : Bool) (x y : ↥U.vertices) :
    U.cellRate κ b x y + U.cellRate κ b y x = U.cellEdgeRate x y := by
  unfold cellRate
  rw [← U.cellEdgeRate_symm x y, U.cellSkew_skew κ y x]
  ring

theorem cellRate_copies (κ : Site d → Fin d → Fin d → ℝ) (x y : ↥U.vertices) :
    U.cellRate κ false x y + U.cellRate κ true x y = U.cellEdgeRate x y := by
  simp only [cellRate, Bool.false_eq_true, if_false, if_true]
  ring

theorem cellRate_stationary (hU : 0 < U.volume) (κ : Site d → Fin d → Fin d → ℝ) (b : Bool) :
    IsStationaryRate (fun _ : ↥U.vertices => 1) (U.cellRate κ b) := by
  intro y
  simp only [one_mul, cellRate]
  rw [← Finset.sum_div, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum]
  simp_rw [U.cellEdgeRate_symm _ y, U.cellSkew_skew κ _ y]
  rw [Finset.sum_neg_distrib, U.cellSkew_sum hU, neg_zero]

private theorem sum_vertexCoeff_sub (hU : 0 < U.volume)
    (T : (Site d → Fin d → ℝ) →ₗ[ℝ] (Site d → Fin d → ℝ))
    (hT : ∀ F G, (∀ e ∈ U.edges, F e.1 e.2 = G e.1 e.2) →
      ∀ e ∈ U.edges, T F e.1 e.2 = T G e.1 e.2)
    (f : Site d → ℝ) (x : ↥U.vertices) :
    (∑ y : ↥U.vertices, U.vertexCoeff T x y * (f y.val - f x.val)) =
      U.vertexWeight x.val * U.adjDiv (T (grad f)) x.val := by
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]
  rw [U.sum_vertexCoeff_mul hU T hT, U.sum_vertexCoeff hU T hT, zero_mul, sub_zero]

private theorem sum_cellEdgeRate_sub (hU : 0 < U.volume) (f : Site d → ℝ) (x : ↥U.vertices) :
    ∑ y : ↥U.vertices, U.cellEdgeRate x y * (f y.val - f x.val) =
      -(U.vertexWeight x.val * U.adjDiv (grad f) x.val) := by
  have h := U.sum_vertexCoeff_sub hU LinearMap.id (fun _ _ h _ he => h _ he) f x
  simp only [LinearMap.id_apply] at h
  rw [← h, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases h : x = y
  · subst y; simp
  · simp only [cellEdgeRate, h, if_false, neg_mul]

private theorem sum_cellSkew_sub (hU : 0 < U.volume)
    (κ : Site d → Fin d → Fin d → ℝ) (f : Site d → ℝ) (x : ↥U.vertices) :
    ∑ y : ↥U.vertices, U.cellSkew κ x y * (f y.val - f x.val) =
      U.vertexWeight x.val * U.adjDiv (U.streamOp κ (grad f)) x.val :=
  U.sum_vertexCoeff_sub hU (U.streamHom κ)
    (fun _ _ h e _ => congrFun (congrFun (U.streamOp_congr κ h) e.1) e.2) f x

/-- The generator identity for the two signed rate matrices. -/
theorem jumpGenerator_cellRate (hU : 0 < U.volume)
    (κ : Site d → Fin d → Fin d → ℝ) (b : Bool) (f : Site d → ℝ) (x : ↥U.vertices) :
    jumpGenerator (U.cellRate κ b) (fun y => f y.val) x =
      -(U.vertexWeight x.val *
        (U.adjDiv (grad f) x.val +
          (if b then (1 : ℝ) else -1) * U.adjDiv (U.streamOp κ (grad f)) x.val)) / 2 := by
  unfold jumpGenerator
  calc
    _ = ((∑ y : ↥U.vertices, U.cellEdgeRate x y * (f y.val - f x.val)) -
        (if b then (1 : ℝ) else -1) *
          (∑ y : ↥U.vertices, U.cellSkew κ x y * (f y.val - f x.val))) / 2 := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
      exact Finset.sum_congr rfl fun y _ => by unfold cellRate; ring
    _ = _ := by rw [U.sum_cellEdgeRate_sub hU, U.sum_cellSkew_sub hU]; ring

/-- The sum of the vertex tests, expressed as the original edge pairing. -/
theorem test_cellRate (hU : 0 < U.volume)
    (κ : Site d → Fin d → Fin d → ℝ) (b : Bool) (f h : Site d → ℝ) :
    (-∑ x : ↥U.vertices, h x.val * jumpGenerator (U.cellRate κ b) (fun y => f y.val) x) =
      (U.volume : ℝ) / 2 *
        (U.edgeInner (grad h) (grad f) +
          (if b then (1 : ℝ) else -1) * U.edgeInner (grad h) (U.streamOp κ (grad f))) := by
  simp only [U.jumpGenerator_cellRate hU, U.edgeInner_grad, inner]
  rw [Finset.sum_div, Finset.sum_div]
  -- pass from the sum on the subtype to that on the original finite vertex set
  rw [Finset.sum_subtype U.vertices (fun _ => Iff.rfl),
    Finset.sum_subtype U.vertices (fun _ => Iff.rfl)]
  have hsum : (∑ x : ↥U.vertices, h x.val *
      (-(U.vertexWeight x.val * (U.adjDiv (grad f) x.val +
        (if b then (1 : ℝ) else -1) * U.adjDiv (U.streamOp κ (grad f)) x.val)) / 2)) =
      -(∑ x : ↥U.vertices, U.vertexWeight x.val * h x.val * U.adjDiv (grad f) x.val +
        (if b then (1 : ℝ) else -1) *
          ∑ x : ↥U.vertices, U.vertexWeight x.val * h x.val *
            U.adjDiv (U.streamOp κ (grad f)) x.val) / 2 := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib, Finset.sum_div]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [hsum, ← Finset.sum_div, ← Finset.sum_div]
  field_simp [show (U.volume : ℝ) ≠ 0 by exact_mod_cast hU.ne']

private theorem cellEdgeRate_interior_ne (hU : 0 < U.volume)
    (x y : ↥U.vertices) (hx : x.val ∈ U.interior) (hxy : x ≠ y) :
    U.cellEdgeRate x y =
      ∑ i, (U.vertexDelta y (x.val + unit i) + U.vertexDelta y (x.val - unit i)) := by
  have hdx : U.vertexDelta y x.val = 0 := by
    simp [vertexDelta, show x.val ≠ y.val from fun h => hxy (Subtype.ext h)]
  rw [cellEdgeRate, if_neg hxy, U.vertexCoeff_apply_adjDiv hU, U.vertexWeight_interior hx,
    one_mul, LinearMap.id_apply, U.adjDiv_interior hx]
  simp only [grad, sub_add_cancel, hdx, zero_sub, sub_zero, zero_sub]
  rw [← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

private theorem cellSkew_interior_ne (hU : 0 < U.volume)
    (κ : Site d → Fin d → Fin d → ℝ) (hκ : ∀ z i j, κ z i j = -κ z j i)
    (v : Site d → Fin d → ℝ) (hv : ∀ z i, v (z + unit i) i = v z i)
    (hcurl : ∀ z i, (∑ j, (κ z i j - κ (z - unit j) i j)) = -4 * v z i)
    (x y : ↥U.vertices) (hx : x.val ∈ U.interior) (hxy : x ≠ y) :
    U.cellSkew κ x y = ∑ i, (-2 * v x.val i * U.vertexDelta y (x.val + unit i) +
      2 * v x.val i * U.vertexDelta y (x.val - unit i)) := by
  have hdx : U.vertexDelta y x.val = 0 := by
    simp [vertexDelta, show x.val ≠ y.val from fun h => hxy (Subtype.ext h)]
  rw [cellSkew, U.vertexCoeff_apply_adjDiv hU, U.vertexWeight_interior hx, one_mul]
  change U.adjDiv (U.streamOp κ (grad (U.vertexDelta y))) x.val = _
  have hh := U.adjDiv_alpha_interior hx κ hκ v hv hcurl 0 (U.vertexDelta y)
  simp only [zero_smul, zero_add, zero_div, zero_mul, hdx] at hh
  have he : ∀ i : Fin d,
      -2 * (v x.val i * (U.vertexDelta y (x.val + unit i) - U.vertexDelta y (x.val - unit i))) =
        -2 * v x.val i * U.vertexDelta y (x.val + unit i) +
          2 * v x.val i * U.vertexDelta y (x.val - unit i) := fun i => by ring
  rw [← Finset.sum_congr rfl (fun i (_ : i ∈ univ) => he i), ← Finset.mul_sum]
  linarith only [hh]

/-- The lower bound for the signed rates on every pair touching the interior.
The drift coefficient in the divergence representation is half the oriented-line drift. -/
theorem cellRate_lower (hU : 0 < U.volume)
    (κ : Site d → Fin d → Fin d → ℝ) (hκ : ∀ z i j, κ z i j = -κ z j i)
    (v : Site d → Fin d → ℝ) (hv : ∀ z i, v (z + unit i) i = v z i)
    (hcurl : ∀ z i, (∑ j, (κ z i j - κ (z - unit j) i j)) = -4 * v z i)
    {ε : ℝ} (hε : ∀ x ∈ U.interior, ∀ i, |v x i| ≤ 1 / 2 + ε)
    (b : Bool) (x y : ↥U.vertices) (hxy : x.val ∈ U.interior ∨ y.val ∈ U.interior) :
    -(ε * U.cellEdgeRate x y) ≤ U.cellRate κ b x y := by
  classical
  have H (b : Bool) (x y : ↥U.vertices) (hx : x.val ∈ U.interior) :
      -(ε * U.cellEdgeRate x y) ≤ U.cellRate κ b x y := by
    by_cases h : x = y
    · subst y; simp [cellRate, cellEdgeRate]
    rw [cellRate, U.cellEdgeRate_interior_ne hU x y hx h,
      U.cellSkew_interior_ne hU κ hκ v hv hcurl x y hx h]
    have hd (z : Site d) : 0 ≤ U.vertexDelta y z := by unfold vertexDelta; split <;> norm_num
    have hb (i : Fin d) : -(1 / 2 + ε) ≤ v x.val i ∧ v x.val i ≤ 1 / 2 + ε :=
      abs_le.mp (hε x.val hx i)
    have hp : ∀ i : Fin d, -(ε *
        (U.vertexDelta y (x.val + unit i) + U.vertexDelta y (x.val - unit i))) ≤
        ((U.vertexDelta y (x.val + unit i) + U.vertexDelta y (x.val - unit i)) -
          (if b then (1 : ℝ) else -1) *
          (-2 * v x.val i * U.vertexDelta y (x.val + unit i) +
            2 * v x.val i * U.vertexDelta y (x.val - unit i))) / 2 := by
      intro i
      have h1 := mul_le_mul_of_nonneg_right (hb i).1 (hd (x.val + unit i))
      have h2 := mul_le_mul_of_nonneg_right (hb i).2 (hd (x.val + unit i))
      have h3 := mul_le_mul_of_nonneg_right (hb i).1 (hd (x.val - unit i))
      have h4 := mul_le_mul_of_nonneg_right (hb i).2 (hd (x.val - unit i))
      cases b <;> simp only [Bool.false_eq_true, if_false, if_true] <;>
        nlinarith only [h1,h2,h3,h4]
    have hh := Finset.sum_le_sum (fun i (_ : i ∈ univ) => hp i)
    rw [Finset.sum_neg_distrib, ← Finset.mul_sum, ← Finset.sum_div,
      Finset.sum_sub_distrib, ← Finset.mul_sum] at hh
    exact hh
  rcases hxy with hx | hy
  · exact H b x y hx
  · have hh := H (!b) y x hy
    rw [U.cellEdgeRate_symm y x] at hh
    have heq : U.cellRate κ (!b) y x = U.cellRate κ b x y := by
      unfold cellRate
      rw [U.cellEdgeRate_symm y x, U.cellSkew_skew κ y x]
      cases b <;> simp
    rwa [heq] at hh

private theorem vertexWeight_eq_mul_edgeWeight (x : Site d) (i : Fin d) :
    U.vertexWeight x = U.faceWeight x i * U.edgeWeight x i := by
  unfold vertexWeight edgeWeight
  rw [Finset.compl_singleton, Finset.mul_prod_erase _ _ (Finset.mem_univ i)]

private theorem edgeWeight_le_two_vertexWeight (x : Site d) (i : Fin d) :
    U.edgeWeight x i ≤ 2 * U.vertexWeight x := by
  rw [U.vertexWeight_eq_mul_edgeWeight x i]
  have h : 1 / 2 ≤ U.faceWeight x i := by unfold faceWeight; split <;> norm_num
  have hh := mul_le_mul_of_nonneg_right h (U.edgeWeight_pos x i).le
  linarith only [hh]

/-- Row sums of the symmetric weights are bounded by four times the dimension times
the vertex weight. -/
theorem sum_cellEdgeRate_le (hU : 0 < U.volume) (x : ↥U.vertices) :
    ∑ y, U.cellEdgeRate x y ≤ 4 * (d : ℝ) * U.vertexWeight x.val := by
  have hsum := U.sum_vertexCoeff hU LinearMap.id (fun _ _ h _ he => h _ he) x
  have hrow : ∑ y, U.cellEdgeRate x y = U.vertexCoeff LinearMap.id x x := by
    classical
    have hh : ∀ y : ↥U.vertices, U.cellEdgeRate x y =
        (if x = y then U.vertexCoeff LinearMap.id x x else 0) - U.vertexCoeff LinearMap.id x y := by
      intro y
      by_cases h : x = y
      · subst y; simp [cellEdgeRate]
      · simp [cellEdgeRate, h]
    simp_rw [hh, Finset.sum_sub_distrib, hsum, sub_zero]
    simp
  rw [hrow, U.vertexCoeff_apply_adjDiv hU, LinearMap.id_apply, adjDiv]
  rw [show U.vertexWeight x.val *
      (((∑ i, if x.val - unit i ∈ U.vertices then
          U.edgeWeight (x.val - unit i) i * grad (U.vertexDelta x) (x.val - unit i) i else 0) -
        ∑ i, if x.val + unit i ∈ U.vertices then
          U.edgeWeight x.val i * grad (U.vertexDelta x) x.val i else 0) / U.vertexWeight x.val) =
      ((∑ i, if x.val - unit i ∈ U.vertices then
          U.edgeWeight (x.val - unit i) i * grad (U.vertexDelta x) (x.val - unit i) i else 0) -
        ∑ i, if x.val + unit i ∈ U.vertices then
          U.edgeWeight x.val i * grad (U.vertexDelta x) x.val i else 0) by
      field_simp [U.vertexWeight_ne_zero x.val]]
  have hne (i : Fin d) : x.val + unit i ≠ x.val := by
    intro h
    have hh := congrFun h i
    simp at hh
  have hne' (i : Fin d) : x.val - unit i ≠ x.val := by
    intro h
    have hh := congrFun h i
    simp at hh
  have hp (i : Fin d) : grad (U.vertexDelta x) (x.val - unit i) i = 1 := by
    simp [grad, vertexDelta, hne' i]
  have hm (i : Fin d) : grad (U.vertexDelta x) x.val i = -1 := by
    simp [grad, vertexDelta, hne i]
  have hneg (i : Fin d) : (if x.val + unit i ∈ U.vertices then
      -U.edgeWeight x.val i else 0) = -(if x.val + unit i ∈ U.vertices then U.edgeWeight x.val i else 0) := by
    split <;> simp_all
  simp_rw [hp, hm, mul_one, mul_neg_one, hneg, Finset.sum_neg_distrib, sub_neg_eq_add]
  rw [← Finset.sum_add_distrib]
  have H (i : Fin d) : U.edgeWeight (x.val - unit i) i = U.edgeWeight x.val i := by
    simpa [sub_eq_add_neg] using U.edgeWeight_add_zsmul x.val i (-1)
  simp_rw [H]
  have hh : (∑ i : Fin d, ((if x.val - unit i ∈ U.vertices then U.edgeWeight x.val i else 0) +
        (if x.val + unit i ∈ U.vertices then U.edgeWeight x.val i else 0))) ≤
      ∑ _ : Fin d, 4 * U.vertexWeight x.val := by
    refine Finset.sum_le_sum fun i _ => ?_
    have h1 : (if x.val - unit i ∈ U.vertices then U.edgeWeight x.val i else 0) ≤
        2 * U.vertexWeight x.val := by
      split
      · exact U.edgeWeight_le_two_vertexWeight _ _
      · exact mul_nonneg (by norm_num) (U.vertexWeight_pos _).le
    have h2 : (if x.val + unit i ∈ U.vertices then U.edgeWeight x.val i else 0) ≤
        2 * U.vertexWeight x.val := by
      split
      · exact U.edgeWeight_le_two_vertexWeight _ _
      · exact mul_nonneg (by norm_num) (U.vertexWeight_pos _).le
    linarith only [h1,h2]
  simpa [mul_comm, mul_left_comm, mul_assoc] using hh

/-- The squared increments with the symmetric rates equal twice the unnormalized
weighted gradient energy. -/
theorem sum_cellEdgeRate_sq (hU : 0 < U.volume) (f : Site d → ℝ) :
    ∑ x : ↥U.vertices, ∑ y : ↥U.vertices, U.cellEdgeRate x y * (f y.val - f x.val) ^ 2 =
      2 * (U.volume : ℝ) * U.edgeInner (grad f) (grad f) := by
  have hst : IsStationaryRate (fun _ : ↥U.vertices => 1) U.cellEdgeRate := by
    intro y
    simp only [one_mul]
    exact Finset.sum_congr rfl fun x _ => U.cellEdgeRate_symm x y
  have h := neg_sum_mul_jumpGenerator hst (fun z => z ^ 2) (fun z => 2 * z)
    (fun x => f x.val)
  have he (x y : ↥U.vertices) :
      f y.val ^ 2 - f x.val ^ 2 - 2 * f x.val * (f y.val - f x.val) =
        (f y.val - f x.val) ^ 2 := by ring
  simp only [one_mul, he] at h
  rw [← h]
  simp only [jumpGenerator, U.sum_cellEdgeRate_sub hU]
  rw [U.edgeInner_grad, inner, Finset.sum_subtype U.vertices (fun _ => Iff.rfl)]
  have heq : (∑ x : ↥U.vertices, 2 * f x.val *
      -(U.vertexWeight x.val * U.adjDiv (grad f) x.val)) =
      -2 * ∑ x : ↥U.vertices, U.vertexWeight x.val * f x.val * U.adjDiv (grad f) x.val := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ => by ring
  rw [heq]
  field_simp [show (U.volume : ℝ) ≠ 0 by exact_mod_cast hU.ne']

private noncomputable def forwardRate (x y : ↥U.vertices) : ℝ :=
  ∑ i : Fin d, if y.val = x.val + unit i then U.edgeWeight x.val i else 0

private theorem cellEdgeRate_eq_forward (hU : 0 < U.volume) (x y : ↥U.vertices) :
    U.cellEdgeRate x y = U.forwardRate x y + U.forwardRate y x := by
  classical
  by_cases h : x = y
  · subst y
    have hn (i : Fin d) : x.val ≠ x.val + unit i := by
      intro h
      have hh := congrFun h i
      simp at hh
    simp [cellEdgeRate, forwardRate, hn]
  have hxy : x.val ≠ y.val := fun he => h (Subtype.ext he)
  have hdx : U.vertexDelta y x.val = 0 := by simp [vertexDelta, hxy]
  rw [cellEdgeRate, if_neg h, U.vertexCoeff_apply_adjDiv hU, LinearMap.id_apply, adjDiv]
  rw [show U.vertexWeight x.val *
      (((∑ i, if x.val - unit i ∈ U.vertices then
          U.edgeWeight (x.val - unit i) i * grad (U.vertexDelta y) (x.val - unit i) i else 0) -
        ∑ i, if x.val + unit i ∈ U.vertices then
          U.edgeWeight x.val i * grad (U.vertexDelta y) x.val i else 0) / U.vertexWeight x.val) =
      ((∑ i, if x.val - unit i ∈ U.vertices then
          U.edgeWeight (x.val - unit i) i * grad (U.vertexDelta y) (x.val - unit i) i else 0) -
        ∑ i, if x.val + unit i ∈ U.vertices then
          U.edgeWeight x.val i * grad (U.vertexDelta y) x.val i else 0) by
      field_simp [U.vertexWeight_ne_zero x.val]]
  have hp (i : Fin d) : (if x.val + unit i ∈ U.vertices then
      U.edgeWeight x.val i * grad (U.vertexDelta y) x.val i else 0) =
        if y.val = x.val + unit i then U.edgeWeight x.val i else 0 := by
    by_cases he : y.val = x.val + unit i
    · have hm : x.val + unit i ∈ U.vertices := he ▸ y.property
      rw [if_pos hm, if_pos he, grad, hdx, sub_zero, vertexDelta, if_pos he.symm, mul_one]
    · by_cases hm : x.val + unit i ∈ U.vertices
      · rw [if_pos hm, if_neg he, grad, hdx, sub_zero, vertexDelta, if_neg (Ne.symm he), mul_zero]
      · simp [hm, he]
  have hm (i : Fin d) : (if x.val - unit i ∈ U.vertices then
      U.edgeWeight (x.val - unit i) i * grad (U.vertexDelta y) (x.val - unit i) i else 0) =
        -(if x.val = y.val + unit i then U.edgeWeight y.val i else 0) := by
    by_cases he : x.val = y.val + unit i
    · have he' : x.val - unit i = y.val := by rw [he, add_sub_cancel_right]
      have hu : unit i ≠ (0 : Site d) := by
        intro h; have hh := congrFun h i; simp at hh
      simp [he, grad, vertexDelta, hu, y.property]
    · have he' : x.val - unit i ≠ y.val := fun hh => he ((sub_eq_iff_eq_add).mp hh)
      by_cases hz : x.val - unit i ∈ U.vertices
      · simp [hz, he, grad, vertexDelta, he', hxy]
      · simp [hz, he]
  simp_rw [hp, hm, Finset.sum_neg_distrib, forwardRate]
  ring

/-- An even function of the gradient has the same weighted sum over the two orders of the
vertex pairs as twice the sum over the positively oriented edges of the cell. -/
theorem sum_cellEdgeRate_even (hU : 0 < U.volume) (f : Site d → ℝ) (G : ℝ → ℝ)
    (hG : ∀ t, G (-t) = G t) :
    ∑ x : ↥U.vertices, ∑ y : ↥U.vertices, U.cellEdgeRate x y * G (f y.val - f x.val) =
      2 * ∑ e ∈ U.edges, U.edgeWeight e.1 e.2 * G (grad f e.1 e.2) := by
  classical
  simp_rw [U.cellEdgeRate_eq_forward hU, add_mul, Finset.sum_add_distrib]
  have hs : (∑ x : ↥U.vertices, ∑ y : ↥U.vertices, U.forwardRate y x * G (f y.val - f x.val)) =
      ∑ x : ↥U.vertices, ∑ y : ↥U.vertices, U.forwardRate x y * G (f y.val - f x.val) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => ?_
    rw [← hG (f y.val - f x.val), neg_sub]
  rw [hs, ← two_mul]
  congr 1
  rw [U.sum_edges (fun x i => U.edgeWeight x i * G (grad f x i))]
  simp_rw [forwardRate, Finset.sum_mul]
  have hsum (x : ↥U.vertices) : (∑ y : ↥U.vertices, ∑ i : Fin d,
      (if y.val = x.val + unit i then U.edgeWeight x.val i else 0) * G (f y.val - f x.val)) =
        ∑ i : Fin d, if x.val + unit i ∈ U.vertices then
          U.edgeWeight x.val i * G (f (x.val + unit i) - f x.val) else 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : x.val + unit i ∈ U.vertices
    · rw [if_pos h]
      let y₀ : ↥U.vertices := ⟨x.val + unit i,h⟩
      have he (y : ↥U.vertices) : y.val = x.val + unit i ↔ y = y₀ := ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
      simp only [he, ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true, y₀]
    · rw [if_neg h]
      refine Finset.sum_eq_zero fun y _ => ?_
      have hn : y.val ≠ x.val + unit i := fun he => h (he ▸ y.property)
      rw [if_neg hn, zero_mul]
  simp_rw [hsum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [edgeSet, Finset.sum_filter, Finset.sum_subtype U.vertices (fun _ => Iff.rfl)]
  rfl

end OrientedLines.Discrete.Box
