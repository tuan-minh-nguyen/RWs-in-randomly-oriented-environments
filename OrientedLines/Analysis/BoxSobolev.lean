module

public import OrientedLines.Analysis.LoomisWhitney

/-! # The discrete Sobolev inequality without boundary conditions

The line average and the total variation bound the values along a line. Applying
Loomis–Whitney to the fourth power and Cauchy–Schwarz to the increments gives the
(L^6) inequality with the extra (L^2) term appropriate for free boundary values.
-/

@[expose] public section

open Finset
namespace OrientedLines

private theorem sum_four_le {ι : Type*} (s : Finset ι) (n : ℕ) (F : ι → ℕ → ℝ) :
    (∑ i ∈ s, ∑ t ∈ range (n+1), |F i t ^ 4|) ≤
      Real.sqrt (∑ i ∈ s, ∑ t ∈ range (n+1), F i t ^ 6) *
        Real.sqrt (∑ i ∈ s, ∑ t ∈ range (n+1), F i t ^ 2) := by
  have h := sum_mul_le_sqrt_mul_sqrt (s ×ˢ range (n+1))
    (fun p => |F p.1 p.2| ^ 3) (fun p => |F p.1 p.2|)
    (fun _ _ => by positivity) (fun _ _ => abs_nonneg _)
  have h1 (x : ℝ) : |x| ^ 3 * |x| = |x ^ 4| := by
    rw [← pow_succ, ← abs_pow]
  have h2 (x : ℝ) : (|x| ^ 3) ^ 2 = x ^ 6 := by
    rw [show (|x| ^ 3) ^ 2 = (|x| ^ 2) ^ 3 by ring, sq_abs]; ring
  simpa only [h1,h2,sq_abs,Finset.sum_product] using h

private theorem sum_variation_four_le {ι : Type*} (s : Finset ι) (n : ℕ) (F : ι → ℕ → ℝ) :
    (∑ i ∈ s, ∑ t ∈ range n, |F i (t + 1) ^ 4 - F i t ^ 4|) ≤
      8 * Real.sqrt (∑ i ∈ s, ∑ t ∈ range (n+1), F i t ^ 6) *
        Real.sqrt (∑ i ∈ s, ∑ t ∈ range n, (F i (t + 1) - F i t) ^ 2) := by
  let T := ∑ i ∈ s, ∑ t ∈ range (n+1), F i t ^ 6
  let Q := ∑ i ∈ s, ∑ t ∈ range n, (F i (t + 1) - F i t) ^ 2
  let U (p : ι × ℕ) := |F p.1 (p.2 + 1)| ^ 3 + |F p.1 p.2| ^ 3
  let V (p : ι × ℕ) := |F p.1 (p.2 + 1) - F p.1 p.2|
  have hstep : (∑ i ∈ s, ∑ t ∈ range n, |F i (t + 1) ^ 4 - F i t ^ 4|) ≤
      4 * ∑ p ∈ s ×ˢ range n, U p * V p := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ => ?_
    have h := abs_pow_four_sub_le (F i (t + 1)) (F i t)
    dsimp [U,V]
    linarith only [h]
  have hcs := sum_mul_le_sqrt_mul_sqrt (s ×ˢ range n) U V
    (fun p _ => by dsimp [U]; positivity) (fun p _ => abs_nonneg _)
  have hV : ∑ p ∈ s ×ˢ range n, V p ^ 2 = Q := by
    simp only [V,sq_abs,Finset.sum_product,Q]
  have hU : ∑ p ∈ s ×ˢ range n, U p ^ 2 ≤ 4 * T := by
    have hsix (y : ℝ) : (|y| ^ 3) ^ 2 = y ^ 6 := by
      rw [show (|y| ^ 3) ^ 2 = (|y| ^ 2) ^ 3 by ring, sq_abs]; ring
    have hpt (p : ι × ℕ) : U p ^ 2 ≤ 2 * (F p.1 (p.2 + 1) ^ 6 + F p.1 p.2 ^ 6) := by
      dsimp [U]
      rw [← hsix (F p.1 (p.2 + 1)), ← hsix (F p.1 p.2)]
      nlinarith only [sq_nonneg (|F p.1 (p.2 + 1)| ^ 3 - |F p.1 p.2| ^ 3)]
    refine (Finset.sum_le_sum (fun p _ => hpt p)).trans ?_
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have h1 : (∑ t ∈ range n, F i t ^ 6) ≤ ∑ t ∈ range (n+1), F i t ^ 6 := by
      rw [Finset.sum_range_succ]
      linarith only [pow_nonneg (sq_nonneg (F i n)) 3]
    have h2 : (∑ t ∈ range n, F i (t + 1) ^ 6) ≤ ∑ t ∈ range (n+1), F i t ^ 6 := by
      rw [Finset.sum_range_succ']
      linarith only [pow_nonneg (sq_nonneg (F i 0)) 3]
    linarith only [h1,h2]
  have hs : Real.sqrt (∑ p ∈ s ×ˢ range n, U p ^ 2) ≤ 2 * Real.sqrt T := by
    have h := Real.sqrt_le_sqrt hU
    rw [Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show Real.sqrt 4 = 2 by rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]] at h
    exact h
  rw [hV] at hcs
  calc _ ≤ 4 * ∑ p ∈ s ×ˢ range n, U p * V p := hstep
    _ ≤ 4 * (Real.sqrt (∑ p ∈ s ×ˢ range n, U p ^ 2) * Real.sqrt Q) :=
      mul_le_mul_of_nonneg_left hcs (by norm_num)
    _ ≤ 4 * (2 * Real.sqrt T * Real.sqrt Q) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg _)) (by norm_num)
    _ = _ := by dsimp [T,Q]; ring

/-- The sum of the line means and variations of the fourth power. -/
theorem sum_lineBound_pow_four_le {ι : Type*} (s : Finset ι) (n : ℕ) (F : ι → ℕ → ℝ) :
    (∑ i ∈ s, ((∑ t ∈ range (n+1), |F i t ^ 4|) / ((n:ℝ)+1) +
      ∑ t ∈ range n, |F i (t + 1) ^ 4 - F i t ^ 4|)) ≤
      Real.sqrt (∑ i ∈ s, ∑ t ∈ range (n+1), F i t ^ 6) *
        (Real.sqrt (∑ i ∈ s, ∑ t ∈ range (n+1), F i t ^ 2) / ((n:ℝ)+1) +
          8 * Real.sqrt (∑ i ∈ s, ∑ t ∈ range n, (F i (t + 1) - F i t) ^ 2)) := by
  rw [Finset.sum_add_distrib]
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  have h1 := div_le_div_of_nonneg_right (sum_four_le s n F) (by positivity : 0 ≤ (n:ℝ)+1)
  have h2 := sum_variation_four_le s n F
  rw [← div_eq_mul_inv, ← div_eq_mul_inv]
  linarith only [h1,h2,show Real.sqrt (∑ i ∈ s, ∑ t ∈ range (n+1), F i t ^ 6) *
    Real.sqrt (∑ i ∈ s, ∑ t ∈ range (n+1), F i t ^ 2) / ((n:ℝ)+1) =
      Real.sqrt (∑ i ∈ s, ∑ t ∈ range (n+1), F i t ^ 6) *
        (Real.sqrt (∑ i ∈ s, ∑ t ∈ range (n+1), F i t ^ 2) / ((n:ℝ)+1)) by ring]

/-- The sum of squares over the vertices of a cube of side length `n`. -/
noncomputable def cubeSq (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  ∑ x ∈ range (n+1), ∑ y ∈ range (n+1), ∑ z ∈ range (n+1), f x y z ^ 2

/-- The sum of squared differences over all positively oriented cube edges. -/
noncomputable def cubeGradSq (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) : ℝ :=
  gradSq₁ n (n+1) (n+1) f + gradSq₂ (n+1) n (n+1) f + gradSq₃ (n+1) (n+1) n f

theorem cubeSq_nonneg (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) : 0 ≤ cubeSq n f :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem cubeGradSq_nonneg (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) : 0 ≤ cubeGradSq n f :=
  add_nonneg (add_nonneg (gradSq₁_nonneg _ _ _ _) (gradSq₂_nonneg _ _ _ _)) (gradSq₃_nonneg _ _ _ _)

/-- Discrete Sobolev inequality on a cube, without restrictions on the boundary values. -/
theorem sixSum_le_cube (n : ℕ) (f : ℕ → ℕ → ℕ → ℝ) :
    sixSum (n+1) (n+1) (n+1) f ≤
      (2 * cubeSq n f / ((n:ℝ)+1)^2 + 128 * cubeGradSq n f)^3 := by
  let g (x y z : ℕ) := f x y z ^ 4
  let T := sixSum (n+1) (n+1) (n+1) f
  let L := cubeSq n f
  let Q := cubeGradSq n f
  let A := Real.sqrt T
  let B := Real.sqrt L / ((n:ℝ)+1) + 8 * Real.sqrt Q
  have hT : 0 ≤ T := sixSum_nonneg _ _ _ _
  have hL : 0 ≤ L := cubeSq_nonneg _ _
  have hQ : 0 ≤ Q := cubeGradSq_nonneg _ _
  have hA : 0 ≤ A := Real.sqrt_nonneg _
  have hB : 0 ≤ B := by dsimp [B]; positivity
  let S₁ := ∑ y ∈ range (n+1), ∑ z ∈ range (n+1), lineBound₁ n g y z
  let S₂ := ∑ x ∈ range (n+1), ∑ z ∈ range (n+1), lineBound₂ n g x z
  let S₃ := ∑ x ∈ range (n+1), ∑ y ∈ range (n+1), lineBound₃ n g x y
  have hS₁ : 0 ≤ S₁ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => lineBound₁_nonneg _ _ _ _
  have hS₂ : 0 ≤ S₂ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => lineBound₂_nonneg _ _ _ _
  have hS₃ : 0 ≤ S₃ := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => lineBound₃_nonneg _ _ _ _
  have hgn : T ≤ Real.sqrt S₁ * Real.sqrt S₂ * Real.sqrt S₃ := by
    have h : (∑ x ∈ range (n+1), ∑ y ∈ range (n+1), ∑ z ∈ range (n+1),
        Real.sqrt |g x y z| ^ 3) ≤ Real.sqrt S₁ * Real.sqrt S₂ * Real.sqrt S₃ := by
      refine (Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy =>
        Finset.sum_le_sum fun z hz => ?_).trans
        (sum_sqrt_mul_sqrt_mul_sqrt_le _ _ _ _ _ _
          (lineBound₁_nonneg _ _) (lineBound₂_nonneg _ _) (lineBound₃_nonneg _ _))
      have hx' : x ≤ n := by have hh := Finset.mem_range.mp hx; omega
      have hy' : y ≤ n := by have hh := Finset.mem_range.mp hy; omega
      have hz' : z ≤ n := by have hh := Finset.mem_range.mp hz; omega
      have h1 := Real.sqrt_le_sqrt (abs_le_mean_add_variation (n := n) (fun t => g t y z) hx')
      have h2 := Real.sqrt_le_sqrt (abs_le_mean_add_variation (n := n) (fun t => g x t z) hy')
      have h3 := Real.sqrt_le_sqrt (abs_le_mean_add_variation (n := n) (fun t => g x y t) hz')
      calc Real.sqrt |g x y z| ^ 3 = Real.sqrt |g x y z| * Real.sqrt |g x y z| *
            Real.sqrt |g x y z| := by ring
        _ ≤ Real.sqrt (lineBound₁ n g y z) * Real.sqrt (lineBound₂ n g x z) *
            Real.sqrt (lineBound₃ n g x y) := by
          exact mul_le_mul (mul_le_mul h1 h2 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
            h3 (Real.sqrt_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    refine le_trans (le_of_eq ?_) h
    unfold T sixSum
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ =>
      Finset.sum_congr rfl fun z _ => ?_
    dsimp [g]
    rw [abs_of_nonneg (by positivity : (0:ℝ) ≤ f x y z ^ 4),
      show f x y z ^ 4 = (f x y z ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg _)]
    ring
  have hq₁ : gradSq₁ n (n+1) (n+1) f ≤ Q := by
    dsimp [Q,cubeGradSq]
    linarith only [gradSq₂_nonneg (n+1) n (n+1) f,gradSq₃_nonneg (n+1) (n+1) n f]
  have hq₂ : gradSq₂ (n+1) n (n+1) f ≤ Q := by
    dsimp [Q,cubeGradSq]
    linarith only [gradSq₁_nonneg n (n+1) (n+1) f,gradSq₃_nonneg (n+1) (n+1) n f]
  have hq₃ : gradSq₃ (n+1) (n+1) n f ≤ Q := by
    dsimp [Q,cubeGradSq]
    linarith only [gradSq₁_nonneg n (n+1) (n+1) f,gradSq₂_nonneg (n+1) n (n+1) f]
  have hb₁ : S₁ ≤ A * B := by
    have h := sum_lineBound_pow_four_le (range (n+1) ×ˢ range (n+1)) n (fun p t => f t p.1 p.2)
    have he (m : ℕ) : (∑ p ∈ range (n+1) ×ˢ range (n+1),
        ∑ t ∈ range (n+1), f t p.1 p.2 ^ m) =
        ∑ x ∈ range (n+1), ∑ y ∈ range (n+1), ∑ z ∈ range (n+1), f x y z ^ m := by
      rw [Finset.sum_product]
      rw [show (∑ y ∈ range (n+1), ∑ z ∈ range (n+1), ∑ t ∈ range (n+1), f t y z ^ m) =
          ∑ y ∈ range (n+1), ∑ t ∈ range (n+1), ∑ z ∈ range (n+1), f t y z ^ m from
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm]
      exact Finset.sum_comm
    rw [he 6, he 2] at h
    have h' : S₁ ≤ A * (Real.sqrt L / ((n:ℝ)+1) + 8 * Real.sqrt (gradSq₁ n (n+1) (n+1) f)) := by
      simp only [Finset.sum_product] at h
      exact h
    refine h'.trans (mul_le_mul_of_nonneg_left ?_ hA)
    dsimp [B]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq₁) (by norm_num))
  have hb₂ : S₂ ≤ A * B := by
    have h := sum_lineBound_pow_four_le (range (n+1) ×ˢ range (n+1)) n (fun p t => f p.1 t p.2)
    have he (m : ℕ) : (∑ p ∈ range (n+1) ×ˢ range (n+1),
        ∑ t ∈ range (n+1), f p.1 t p.2 ^ m) =
        ∑ x ∈ range (n+1), ∑ y ∈ range (n+1), ∑ z ∈ range (n+1), f x y z ^ m := by
      rw [Finset.sum_product]
      exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [he 6, he 2] at h
    have h' : S₂ ≤ A * (Real.sqrt L / ((n:ℝ)+1) + 8 * Real.sqrt (gradSq₂ (n+1) n (n+1) f)) := by
      simp only [Finset.sum_product] at h
      exact h
    refine h'.trans (mul_le_mul_of_nonneg_left ?_ hA)
    dsimp [B]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq₂) (by norm_num))
  have hb₃ : S₃ ≤ A * B := by
    have h := sum_lineBound_pow_four_le (range (n+1) ×ˢ range (n+1)) n (fun p t => f p.1 p.2 t)
    have he (m : ℕ) : (∑ p ∈ range (n+1) ×ˢ range (n+1),
        ∑ t ∈ range (n+1), f p.1 p.2 t ^ m) =
        ∑ x ∈ range (n+1), ∑ y ∈ range (n+1), ∑ z ∈ range (n+1), f x y z ^ m := by
      rw [Finset.sum_product]
    rw [he 6, he 2] at h
    have h' : S₃ ≤ A * (Real.sqrt L / ((n:ℝ)+1) + 8 * Real.sqrt (gradSq₃ (n+1) (n+1) n f)) := by
      simp only [Finset.sum_product] at h
      exact h
    refine h'.trans (mul_le_mul_of_nonneg_left ?_ hA)
    dsimp [B]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hq₃) (by norm_num))
  have hTsq : T ^ 2 ≤ S₁ * S₂ * S₃ := by
    have h := mul_self_le_mul_self hT hgn
    calc T ^ 2 ≤ (Real.sqrt S₁ * Real.sqrt S₂ * Real.sqrt S₃)^2 := by
          simpa only [pow_two] using h
      _ = S₁ * S₂ * S₃ := by
          rw [mul_pow,mul_pow,Real.sq_sqrt hS₁,Real.sq_sqrt hS₂,Real.sq_sqrt hS₃]
  have hA2 : A ^ 2 = T := Real.sq_sqrt hT
  have hprod : S₁ * S₂ * S₃ ≤ A ^ 3 * B ^ 3 := by
    calc _ ≤ (A * B) * (A * B) * (A * B) := by gcongr
      _ = _ := by ring
  have hA4 : A ^ 4 ≤ A ^ 3 * B ^ 3 := by
    calc A ^ 4 = T ^ 2 := by rw [← hA2]; ring
      _ ≤ _ := hTsq.trans hprod
  have hAle : A ≤ B ^ 3 := by
    rcases eq_or_lt_of_le hA with h0 | hp
    · rw [← h0]; positivity
    · apply le_of_mul_le_mul_left _ (pow_pos hp 3)
      calc A ^ 3 * A = A ^ 4 := by ring
        _ ≤ _ := hA4
  have hB2 : B ^ 2 ≤ 2 * L / ((n:ℝ)+1)^2 + 128 * Q := by
    have he : (Real.sqrt L / ((n:ℝ)+1)) ^ 2 = L / ((n:ℝ)+1)^2 := by rw [div_pow,Real.sq_sqrt hL]
    have hh := sq_nonneg (Real.sqrt L / ((n:ℝ)+1) - 8 * Real.sqrt Q)
    calc B ^ 2 ≤ 2 * (Real.sqrt L / ((n:ℝ)+1)) ^ 2 + 2 * (8 * Real.sqrt Q)^2 := by
          dsimp [B]; nlinarith only [hh]
      _ = _ := by rw [he,mul_pow,Real.sq_sqrt hQ]; ring
  change T ≤ (2 * L / ((n:ℝ)+1)^2 + 128 * Q)^3
  calc T = A ^ 2 := hA2.symm
    _ ≤ (B ^ 3)^2 := by simpa only [pow_two] using mul_self_le_mul_self hA hAle
    _ = (B ^ 2)^3 := by ring
    _ ≤ _ := pow_le_pow_left₀ (sq_nonneg _) hB2 3

end OrientedLines
