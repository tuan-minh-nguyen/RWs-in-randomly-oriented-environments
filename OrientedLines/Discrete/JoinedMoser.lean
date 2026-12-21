module

public import OrientedLines.Discrete.MoserIdentity

/-!
# Moser testing of the two corrector equations

The two functions agree on the boundary. Negative rates there are cancelled between
the two equations, while the small negative parts of the rates on the remaining edges
are absorbed in the convexity estimate.
-/

@[expose] public section

open Finset

namespace OrientedLines

private noncomputable def tay (k a x y : ℝ) : ℝ :=
  moserPhi k a y - moserPhi k a x - moserPhi' k a x * (y - x)

private theorem pair_taylor {a k ε w U V x y : ℝ} (ha : a ≠ 0) (hk : 2 ≤ k)
    (he : 0 ≤ ε) (hw : 0 ≤ w) (hs : U + V = w)
    (hU : -(ε * w) ≤ U) (hV : -(ε * w) ≤ V)
    (hsmall : 32768 * k ^ 4 * ε ≤ 1) :
    w * (moserPsi k a y - moserPsi k a x) ^ 2
      ≤ 2048 * k * (U * tay k a x y + V * tay k a y x) := by
  let d := (moserPsi k a y - moserPsi k a x) ^ 2
  have hd : 0 ≤ d := sq_nonneg _
  have hrev : (moserPsi k a x - moserPsi k a y) ^ 2 = d := by dsimp [d]; ring
  have h1 : d ≤ 1024 * k * tay k a x y := moserTaylor_ge ha hk x y
  have h2 := moserTaylor_ge ha hk y x
  rw [hrev] at h2
  have h3 : tay k a x y ≤ 8 * k ^ 3 * d := moserTaylor_le ha hk x y
  have h4 := moserTaylor_le ha hk y x
  rw [hrev] at h4
  change tay k a y x ≤ 8 * k ^ 3 * d at h4
  change d ≤ 1024 * k * tay k a y x at h2
  have h5 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ U + ε * w by linarith)
  have h6 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ V + ε * w by linarith)
  have h7 := mul_le_mul_of_nonneg_left (add_le_add h3 h4)
    (show 0 ≤ 1024 * k * (ε * w) by positivity)
  have h8 := mul_le_mul_of_nonneg_right hsmall (mul_nonneg hw hd)
  have h9 : 0 ≤ ε * w * d := mul_nonneg (mul_nonneg he hw) hd
  have hs' := congrArg (fun z : ℝ => z * d) hs
  change w * d ≤ _
  nlinarith only [h5, h6, h7, h8, h9, hs']

variable {V : Type*} [Fintype V]

omit [Fintype V] in
private theorem pair_taylor_sum {a k ε : ℝ} (ha : a ≠ 0) (hk : 2 ≤ k) (he : 0 ≤ ε)
    {w : V → V → ℝ} {A : Bool → V → V → ℝ} {f : Bool → V → ℝ}
    (hw : ∀ x y, 0 ≤ w x y)
    (hs : ∀ b x y, A b x y + A b y x = w x y)
    (hc : ∀ x y, A false x y + A true x y = w x y)
    (B : V → Prop)
    (hf : ∀ x, B x → f false x = f true x)
    (hneg : ∀ b x y, ¬ (B x ∧ B y) → -(ε * w x y) ≤ A b x y)
    (hsmall : 32768 * k ^ 4 * ε ≤ 1) (x y : V) :
    ∑ b : Bool, w x y * (moserPsi k a (f b y) - moserPsi k a (f b x)) ^ 2
      ≤ 2048 * k * ∑ b : Bool,
        (A b x y * tay k a (f b x) (f b y) + A b y x * tay k a (f b y) (f b x)) := by
  classical
  by_cases h : B x ∧ B y
  · simp only [Fintype.sum_bool, hf x h.1, hf y h.2]
    have h1 := moserTaylor_ge ha hk (f true x) (f true y)
    have h2 := moserTaylor_ge ha hk (f true y) (f true x)
    change _ ≤ 1024 * k * tay k a (f true x) (f true y) at h1
    change _ ≤ 1024 * k * tay k a (f true y) (f true x) at h2
    have hrev : (moserPsi k a (f true x) - moserPsi k a (f true y)) ^ 2 =
        (moserPsi k a (f true y) - moserPsi k a (f true x)) ^ 2 := by ring
    rw [hrev] at h2
    have hs' : w y x = w x y := by linarith only [hs false x y, hs false y x]
    have hsum : A false x y + A true x y = w x y := hc x y
    have hsum' : A false y x + A true y x = w x y := (hc y x).trans hs'
    have h3 := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (hw x y)
    have heq :
        (A false x y * tay k a (f true x) (f true y) +
            A false y x * tay k a (f true y) (f true x)) +
          (A true x y * tay k a (f true x) (f true y) +
            A true y x * tay k a (f true y) (f true x)) =
          w x y * (tay k a (f true x) (f true y) + tay k a (f true y) (f true x)) := by
      linear_combination tay k a (f true x) (f true y) * hsum +
        tay k a (f true y) (f true x) * hsum'
    rw [add_comm (A true x y * tay k a (f true x) (f true y) +
        A true y x * tay k a (f true y) (f true x)), heq]
    have hnonneg : 0 ≤ w x y * (moserPsi k a (f true y) - moserPsi k a (f true x)) ^ 2 :=
      mul_nonneg (hw x y) (sq_nonneg _)
    nlinarith only [h3, hnonneg]
  · have hs' : w y x = w x y := by linarith only [hs false x y, hs false y x]
    have h' : ¬ (B y ∧ B x) := fun hh => h ⟨hh.2, hh.1⟩
    have ht (b : Bool) := hneg b y x h'
    simp only [hs'] at ht
    have g (b : Bool) := pair_taylor ha hk he (hw x y) (hs b x y)
      (hneg b x y h) (ht b) hsmall (x := f b x) (y := f b y)
    simp only [Fintype.sum_bool]
    linarith only [g false, g true]

/-- The weighted sum of squared increments is controlled by the sum of the two tested equations. -/
theorem joined_moserPsi_le {a k ε : ℝ} (ha : a ≠ 0) (hk : 2 ≤ k) (he : 0 ≤ ε)
    {w : V → V → ℝ} {A : Bool → V → V → ℝ} {f : Bool → V → ℝ}
    (hw : ∀ x y, 0 ≤ w x y)
    (hs : ∀ b x y, A b x y + A b y x = w x y)
    (hc : ∀ x y, A false x y + A true x y = w x y)
    (hst : ∀ b, IsStationaryRate (fun _ : V => 1) (A b))
    (B : V → Prop) (hf : ∀ x, B x → f false x = f true x)
    (hneg : ∀ b x y, ¬ (B x ∧ B y) → -(ε * w x y) ≤ A b x y)
    (hsmall : 32768 * k ^ 4 * ε ≤ 1) :
    ∑ b : Bool, ∑ x, ∑ y, w x y * (moserPsi k a (f b y) - moserPsi k a (f b x)) ^ 2
      ≤ 4096 * k * ∑ b, (-∑ x, moserPhi' k a (f b x) * jumpGenerator (A b) (f b) x) := by
  have ht (b : Bool) :
      ∑ x, ∑ y, (A b x y * tay k a (f b x) (f b y) +
        A b y x * tay k a (f b y) (f b x)) =
          2 * (-∑ x, moserPhi' k a (f b x) * jumpGenerator (A b) (f b) x) := by
    have hh := neg_sum_mul_jumpGenerator (hst b) (moserPhi k a) (moserPhi' k a) (f b)
    simp only [one_mul] at hh
    change -∑ x, moserPhi' k a (f b x) * jumpGenerator (A b) (f b) x =
      ∑ x, ∑ y, A b x y * tay k a (f b x) (f b y) at hh
    rw [hh]
    simp only [Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun x y => A b y x * tay k a (f b y) (f b x))]
    ring
  -- Sum the pointwise bound in the order copy, vertex, vertex.
  have hl : (∑ x, ∑ y, ∑ b : Bool, w x y *
      (moserPsi k a (f b y) - moserPsi k a (f b x)) ^ 2) =
      ∑ b : Bool, ∑ x, ∑ y, w x y *
        (moserPsi k a (f b y) - moserPsi k a (f b x)) ^ 2 := by
    simp only [Fintype.sum_bool, Finset.sum_add_distrib]
  have hr : (∑ x, ∑ y, 2048 * k * ∑ b : Bool,
      (A b x y * tay k a (f b x) (f b y) + A b y x * tay k a (f b y) (f b x))) =
      4096 * k * ∑ b, (-∑ x, moserPhi' k a (f b x) * jumpGenerator (A b) (f b) x) := by
    calc
      _ = 2048 * k * ∑ b : Bool, ∑ x, ∑ y,
          (A b x y * tay k a (f b x) (f b y) + A b y x * tay k a (f b y) (f b x)) := by
        simp only [Fintype.sum_bool, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      _ = _ := by simp only [ht, Fintype.sum_bool]; ring
  have h' := Finset.sum_le_sum (fun x (_ : x ∈ (univ : Finset V)) =>
    Finset.sum_le_sum (fun y (_ : y ∈ (univ : Finset V)) =>
      pair_taylor_sum ha hk he hw hs hc B hf hneg hsmall x y))
  rw [hl, hr] at h'
  exact h'

/-- The regularized Moser gradient estimate for the two copies. The right hand side of the
tested equation is bounded by a constant times the edge sum of the increments of the test
function. -/
theorem joined_moserWpow_le {a k ε S : ℝ} (ha : a ≠ 0) (hk : 2 ≤ k) (he : 0 ≤ ε)
    {w : V → V → ℝ} {A : Bool → V → V → ℝ} {f : Bool → V → ℝ}
    (hw : ∀ x y, 0 ≤ w x y)
    (hs : ∀ b x y, A b x y + A b y x = w x y)
    (hc : ∀ x y, A false x y + A true x y = w x y)
    (hst : ∀ b, IsStationaryRate (fun _ : V => 1) (A b))
    (B : V → Prop) (hf : ∀ x, B x → f false x = f true x)
    (hneg : ∀ b x y, ¬ (B x ∧ B y) → -(ε * w x y) ≤ A b x y)
    (hsmall : 32768 * k ^ 4 * ε ≤ 1)
    (htest : ∑ b, (-∑ x, moserPhi' k a (f b x) * jumpGenerator (A b) (f b) x) ≤
      S * ∑ b : Bool, ∑ x, ∑ y, w x y * |moserPhi' k a (f b y) - moserPhi' k a (f b x)|) :
    ∑ b : Bool, ∑ x, ∑ y, w x y *
      (moserW a (f b y) ^ (k / 2) - moserW a (f b x) ^ (k / 2)) ^ 2
      ≤ 2048 ^ 2 * k ^ 8 * S ^ 2 *
        ∑ b : Bool, ∑ x, ∑ y, w x y * (moserW a (f b x) ^ (k - 2) + moserW a (f b y) ^ (k - 2)) := by
  let E (b : Bool) := ∑ x, ∑ y, w x y * (moserPsi k a (f b y) - moserPsi k a (f b x)) ^ 2
  let Q (b : Bool) := ∑ x, ∑ y, w x y *
    (moserW a (f b x) ^ (k - 2) + moserW a (f b y) ^ (k - 2))
  let H (b : Bool) := ∑ x, ∑ y, w x y * |moserPhi' k a (f b y) - moserPhi' k a (f b x)|
  have hE (b : Bool) : 0 ≤ E b := Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun y _ => mul_nonneg (hw x y) (sq_nonneg _)
  have hQ (b : Bool) : 0 ≤ Q b := Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun y _ => mul_nonneg (hw x y)
      (add_nonneg (Real.rpow_nonneg (moserW_nonneg _) _) (Real.rpow_nonneg (moserW_nonneg _) _))
  have hH (b : Bool) : 0 ≤ H b := Finset.sum_nonneg fun x _ =>
    Finset.sum_nonneg fun y _ => mul_nonneg (hw x y) (abs_nonneg _)
  have h1 := joined_moserPsi_le ha hk he hw hs hc hst B hf hneg hsmall
  have h2 : (∑ b, E b) ≤ 4096 * k * (S * ∑ b, H b) :=
    le_trans h1 (mul_le_mul_of_nonneg_left htest (by positivity))
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul (univ : Finset Bool)
    (r := H) (f := fun b => k ^ 4 * Q b) (g := E)
    (fun b _ => mul_nonneg (by positivity) (hQ b)) (fun b _ => hE b)
    (fun b _ => sq_sum_abs_moserPhi'_sub_le ha hk hw (f b))
  rw [← Finset.mul_sum] at hcs
  have h3 : (∑ b, E b) / (2048 * k) ≤ (2 * S) * ∑ b, H b := by
    rw [div_le_iff₀ (show 0 < 2048 * k by positivity)]
    linarith only [h2]
  have h4 := mul_self_le_mul_self
    (div_nonneg (Finset.sum_nonneg fun b _ => hE b) (by positivity : 0 ≤ 2048 * k)) h3
  have h5 : ((∑ b, E b) / (2048 * k)) ^ 2 ≤
      (2 * S) ^ 2 * (k ^ 4 * (∑ b, Q b) * ∑ b, E b) := by
    calc
      _ ≤ ((2 * S) * ∑ b, H b) ^ 2 := by simpa only [pow_two] using h4
      _ = (2 * S) ^ 2 * (∑ b, H b) ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
  have h6 := le_of_sq_div_le hk (Finset.sum_nonneg fun b _ => hE b)
    (Finset.sum_nonneg fun b _ => hQ b) h5
  calc
    _ ≤ k ^ 2 / 4 * ∑ b, E b := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun b _ => ?_
      have hh := dirichletWpow_le ha hk (m := fun _ : V => 1)
        (c := w) (fun x y => by simpa only [one_mul] using hw x y) (f b)
      simpa only [jumpDirichlet, one_mul, E] using hh
    _ ≤ k ^ 2 / 4 * (2048 ^ 2 * k ^ 6 * (2 * S) ^ 2 * ∑ b, Q b) :=
      mul_le_mul_of_nonneg_left h6 (by positivity)
    _ = _ := by change _ = 2048 ^ 2 * k ^ 8 * S ^ 2 * ∑ b, Q b; ring

end OrientedLines
