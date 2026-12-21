module

public import OrientedLines.Discrete.CorrectorMoser
public import OrientedLines.Discrete.CubeSobolev
public import OrientedLines.Analysis.MoserIteration

/-! # The finite Moser iteration for minimizing potentials

The weighted Sobolev inequality and the gradient estimate for the two copies
give the reverse Hölder inequality. The iteration only needs the smallness
condition up to its final exponent.
-/

@[expose] public section

open Finset
namespace OrientedLines.Discrete.Box

variable (U : Box 3)

private noncomputable def copyWeight (x : Bool × ↥U.vertices) : ℝ :=
  U.vertexWeight x.2.val / U.volume

private theorem copyWeight_nonneg (x : Bool × ↥U.vertices) : 0 ≤ U.copyWeight x :=
  div_nonneg (U.vertexWeight_pos _).le (Nat.cast_nonneg _)

private theorem copy_wLpPow (f : Bool → Site 3 → ℝ) (hf : ∀ b x, 0 ≤ f b x) (k : ℝ) :
    wLpPow U.copyWeight (fun x => f x.1 x.2.val) k =
      ∑ b : Bool, U.inner (fun x => f b x ^ k) (fun _ => 1) := by
  rw [wLpPow,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [inner,Finset.sum_subtype U.vertices (fun _ => Iff.rfl),Finset.sum_div]
  exact Finset.sum_congr rfl fun x _ => by
    simp only [copyWeight, abs_of_nonneg (hf b x.val),mul_one]
    ring

private theorem cube_copy_sobolev (R : ℕ) (hR : 0 < R) (hs : ∀ i, U.size i = R)
    (f : Bool → Site 3 → ℝ) (hf : ∀ b x, 0 ≤ f b x) (k : ℝ) :
    (wLpPow U.copyWeight (fun x => f x.1 x.2.val) (3 * k)) ^ ((1:ℝ)/3) ≤
      16 * wLpPow U.copyWeight (fun x => f x.1 x.2.val) k +
        512 * (R:ℝ)^2 * ∑ b : Bool,
          U.edgeInner (grad (fun x => f b x ^ (k/2))) (grad (fun x => f b x ^ (k/2))) := by
  rw [U.copy_wLpPow f hf, U.copy_wLpPow f hf]
  let G (b : Bool) (x : Site 3) := f b x ^ (k / 2)
  let P (b : Bool) := 16 * U.inner (fun x => f b x ^ k) (fun _ => 1) +
    512 * (R:ℝ)^2 * U.edgeInner (grad (G b)) (grad (G b))
  have h6 (b : Bool) (x : Site 3) : (G b x)^6 = f b x ^ (3*k) := by
    dsimp [G]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (hf b x)]
    congr 1; push_cast; ring
  have h2 (b : Bool) (x : Site 3) : G b x * G b x = f b x ^ k := by
    dsimp [G]
    rw [← pow_two, ← Real.rpow_natCast, ← Real.rpow_mul (hf b x)]
    congr 1; push_cast; ring
  have hI (b : Bool) : U.inner (G b) (G b) = U.inner (fun x => f b x ^ k) (fun _ => 1) := by
    unfold inner
    congr 1
    exact Finset.sum_congr rfl fun x _ => by rw [mul_assoc,h2,mul_one]
  have hL (b : Bool) : U.inner (fun x => f b x ^ (3*k)) (fun _ => 1) ≤ P b ^ 3 := by
    have h := U.cube_sobolev R hR hs (G b)
    simp_rw [h6,hI] at h
    exact h
  have hP (b : Bool) : 0 ≤ P b := by
    dsimp [P]
    rw [← hI b]
    exact add_nonneg (mul_nonneg (by norm_num) (U.inner_self_nonneg _))
      (mul_nonneg (by positivity) (U.edgeInner_self_nonneg _))
  have hsum : ∑ b : Bool, U.inner (fun x => f b x ^ (3*k)) (fun _ => 1) ≤ (∑ b, P b)^3 := by
    refine (Finset.sum_le_sum fun b _ => hL b).trans ?_
    simp only [Fintype.sum_bool]
    have h1 := hP false
    have h2 := hP true
    have h3 := mul_nonneg (sq_nonneg (P false)) h2
    have h4 := mul_nonneg (sq_nonneg (P true)) h1
    nlinarith only [h3,h4]
  have hnn : 0 ≤ ∑ b : Bool, U.inner (fun x => f b x ^ (3*k)) (fun _ => 1) := by
    rw [← U.copy_wLpPow f hf]
    exact wLpPow_nonneg U.copyWeight_nonneg _ _
  have h := Real.rpow_le_rpow hnn hsum (by norm_num : 0 ≤ (1:ℝ)/3)
  rw [← Real.rpow_natCast, ← Real.rpow_mul (Finset.sum_nonneg fun b _ => hP b)] at h
  norm_num at h
  dsimp [P] at h
  simp only [Fintype.sum_bool, G] at h ⊢
  linarith only [h]

/-- The reverse Hölder inequality for the regularized two-copy minimizing potential. -/
private theorem minimiser_corrector_reverse_holder (R : ℕ) (hR : 0 < R) (hs : ∀ i, U.size i = R)
    (hU : 0 < U.volume)
    (κ : Site 3 → Fin 3 → Fin 3 → ℝ) (hκ : ∀ z i j, κ z i j = -κ z j i)
    (v : Site 3 → Fin 3 → ℝ) (hv : ∀ z i, v (z + unit i) i = v z i)
    (hcurl : ∀ z i, (∑ j, (κ z i j - κ (z - unit j) i j)) = -4 * v z i)
    {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ∀ x ∈ U.interior, ∀ i, |v x i| ≤ 1 / 2 + ε)
    {a k : ℝ} (ha : 0 < a) (hk : 2 ≤ k) (hsmall : 32768 * k ^ 4 * ε ≤ 1)
    (p q : Fin 3 → ℝ) (ψ : Site 3 → ℝ)
    (hψ : ∀ e ∈ U.edges,
      grad ψ e.1 e.2 = U.residual (fun _ _ => 1) κ
        (U.minimiser hU (fun _ _ => zero_lt_one) κ (p,q)) e.1 e.2)
    {S : ℝ} (hS : 0 ≤ S) (haS : (R:ℝ) * S ≤ a)
    (hQ : ∀ e ∈ U.edges, |(constField q - U.streamOp κ (constField p)) e.1 e.2| ≤ S) :
    let u : Site 3 → ℝ := U.minimisingPotential hU (fun _ _ => zero_lt_one) κ (p,q)
    let f (x : Bool × ↥U.vertices) := moserW a (correctorCopy u ψ x.1 x.2.val)
    wLpPow U.copyWeight f (3*k) ^ ((1:ℝ)/3) ≤
      (16 + 512 * 2048^2 * 12) * k^8 * wLpPow U.copyWeight f k := by
  dsimp only
  let u : Site 3 → ℝ := U.minimisingPotential hU (fun _ _ => zero_lt_one) κ (p,q)
  let f (b : Bool) (x : Site 3) := moserW a (correctorCopy u ψ b x)
  let F (x : Bool × ↥U.vertices) := f x.1 x.2.val
  have hf (b : Bool) (x : Site 3) : 0 ≤ f b x := moserW_nonneg _
  have hSob := U.cube_copy_sobolev R hR hs f hf k
  have hG := U.minimiser_corrector_moser_gradient 0 hU κ hκ v hv hcurl hε0 hε ha.ne' hk hsmall p q ψ hψ hS hQ
  dsimp only at hG
  change (∑ b : Bool, U.edgeInner (grad (fun x => f b x ^ (k/2))) (grad (fun x => f b x ^ (k/2)))) ≤
    2048 ^ 2 * 4 * (3:ℝ) * k ^ 8 * S ^ 2 *
      ∑ b : Bool, U.inner (fun x => f b x ^ (k - 2)) (fun _ => 1) at hG
  rw [← U.copy_wLpPow f hf] at hG
  have hA := sq_mul_wLpPow_le (m := U.copyWeight) (f := F) (k := k) ha U.copyWeight_nonneg
    (fun x => by rw [abs_of_nonneg (hf x.1 x.2.val)]; exact
      (abs_of_pos ha).symm ▸ abs_coeff_le_moserW _)
  have hB : (R:ℝ)^2 * S^2 * wLpPow U.copyWeight F (k-2) ≤ wLpPow U.copyWeight F k := by
    have hsq := mul_self_le_mul_self (mul_nonneg (Nat.cast_nonneg _) hS) haS
    rw [← pow_two, mul_pow, ← pow_two] at hsq
    exact (mul_le_mul_of_nonneg_right hsq (wLpPow_nonneg U.copyWeight_nonneg _ _)).trans hA
  have hC : 1 ≤ k ^ (8:ℕ) := one_le_pow₀ (by linarith : 1 ≤ k)
  have hD : 16 * wLpPow U.copyWeight F k ≤ 16 * k^8 * wLpPow U.copyWeight F k := by
    have := mul_le_mul_of_nonneg_right hC (wLpPow_nonneg U.copyWeight_nonneg F k)
    linarith only [this]
  change wLpPow U.copyWeight F (3*k) ^ ((1:ℝ)/3) ≤ _ * _ * wLpPow U.copyWeight F k
  calc
    _ ≤ 16 * wLpPow U.copyWeight F k + 512 * (R:ℝ)^2 *
        ∑ b : Bool, U.edgeInner (grad (fun x => f b x ^ (k/2))) (grad (fun x => f b x ^ (k/2))) := hSob
    _ ≤ 16 * wLpPow U.copyWeight F k + 512 * (R:ℝ)^2 *
        (2048 ^ 2 * 4 * (3:ℝ) * k ^ 8 * S ^ 2 * wLpPow U.copyWeight F (k-2)) :=
      add_le_add le_rfl (mul_le_mul_of_nonneg_left hG (by positivity))
    _ = 16 * wLpPow U.copyWeight F k + 512 * 2048^2 * 12 * k^8 *
        ((R:ℝ)^2 * S^2 * wLpPow U.copyWeight F (k-2)) := by ring
    _ ≤ 16 * k^8 * wLpPow U.copyWeight F k + 512 * 2048^2 * 12 * k^8 *
        wLpPow U.copyWeight F k := add_le_add hD (mul_le_mul_of_nonneg_left hB (by positivity))
    _ = _ := by ring

private theorem moserExp_ge_two (j : ℕ) : 2 ≤ moserExp j := by
  unfold moserExp
  have h : (1:ℝ) ≤ 3^j := one_le_pow₀ (by norm_num)
  linarith only [h]

private theorem exists_moserExp_ge (t : ℝ) : ∃ J : ℕ, t ≤ moserExp J := by
  obtain ⟨J,hJ⟩ := exists_nat_gt t
  refine ⟨J,hJ.le.trans ?_⟩
  have H (j : ℕ) : (j:ℝ) ≤ moserExp j := by
    induction j with
    | zero => simpa only [Nat.cast_zero] using (moserExp_pos 0).le
    | succ j ih =>
      rw [moserExp_succ, Nat.cast_succ]
      linarith only [ih,moserExp_ge_two j]
  exact H J

private theorem copy_wLpNorm_two (hU : 0 < U.volume) (hs : ∀ i, 0 < U.size i)
    (a : ℝ) (u ψ : Site 3 → ℝ) :
    wLpNorm U.copyWeight (fun x => moserW a (correctorCopy u ψ x.1 x.2.val)) 2 =
      Real.sqrt (2 * (U.inner u u + U.inner ψ ψ + a^2)) := by
  rw [wLpNorm, U.copy_wLpPow (fun b x => moserW a (correctorCopy u ψ b x))
    (fun _ _ => moserW_nonneg _)]
  have h2 (x : ℝ) : moserW a x ^ (2:ℝ) = x^2 + a^2 := by
    rw [show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast,sq_moserW]
  simp only [h2,Fintype.sum_bool,correctorCopy,if_true,Bool.false_eq_true,if_false]
  rw [← Real.sqrt_eq_rpow]
  congr 1
  unfold inner
  simp only [Pi.add_apply,Pi.sub_apply,mul_one]
  rw [← add_div,← Finset.sum_add_distrib]
  have heq (x : Site 3) :
      U.vertexWeight x * ((ψ x + u x)^2 + a^2) +
        U.vertexWeight x * ((ψ x - u x)^2 + a^2) =
        2 * (U.vertexWeight x * u x * u x + U.vertexWeight x * ψ x * ψ x +
          U.vertexWeight x * a^2) := by ring
  simp_rw [heq,← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul]
  rw [U.sum_vertexWeight_vertices hs]
  field_simp [show (U.volume:ℝ) ≠ 0 by exact_mod_cast hU.ne']

/-- The deterministic maximum estimate for the minimizing potentials on a translate of a cube,
on the event of sufficiently small low-frequency drift. The constant is independent of
the cell, the stream coefficients and the data. -/
theorem exists_minimiser_corrector_maximum_constant :
    ∃ C > 0, ∀ (U : Box 3) (R : ℕ) (_hR : 0 < R) (_hs : ∀ i, U.size i = R)
      (hU : 0 < U.volume)
      (κ : Site 3 → Fin 3 → Fin 3 → ℝ) (_hκ : ∀ z i j, κ z i j = -κ z j i)
      (v : Site 3 → Fin 3 → ℝ) (_hv : ∀ z i, v (z + unit i) i = v z i)
      (_hcurl : ∀ z i, (∑ j, (κ z i j - κ (z - unit j) i j)) = -4 * v z i)
      (ε : ℝ) (_hε0 : 0 ≤ ε) (_hε : ∀ x ∈ U.interior, ∀ i, |v x i| ≤ 1 / 2 + ε)
      (_hsmall : 32768 * (Real.log (8 * (R:ℝ)^3)) ^ 4 * ε ≤ 1)
      (p q : Fin 3 → ℝ) (ψ : Site 3 → ℝ)
      (_hψ : ∀ e ∈ U.edges,
        grad ψ e.1 e.2 = U.residual (fun _ _ => 1) κ
          (U.minimiser hU (fun _ _ => zero_lt_one) κ (p,q)) e.1 e.2)
      (S : ℝ) (_hS : 0 ≤ S)
      (_hQ : ∀ e ∈ U.edges, |(constField q - U.streamOp κ (constField p)) e.1 e.2| ≤ S)
      (x : Site 3) (_hx : x ∈ U.vertices),
      let u : Site 3 → ℝ := U.minimisingPotential hU (fun _ _ => zero_lt_one) κ (p,q)
      |u x| + |ψ x| ≤ C * Real.sqrt (U.inner u u + U.inner ψ ψ + (R:ℝ)^2 * (S+1)^2) := by
  let K : ℝ := 16 + 512 * 2048^2 * 12
  have hK : 1 ≤ K := by norm_num [K]
  refine ⟨2 * Real.exp 1 * (1728 * K ^ ((3:ℝ)/4)) * Real.sqrt 2, by positivity, ?_⟩
  intro U R hR hs hU κ hκ v hv hcurl ε hε0 hε hsmall p q ψ hψ S hS hQ x hx
  dsimp only
  let u : Site 3 → ℝ := U.minimisingPotential hU (fun _ _ => zero_lt_one) κ (p,q)
  let a : ℝ := (R:ℝ) * (S+1)
  have hR0 : 0 < (R:ℝ) := by exact_mod_cast hR
  have ha : 0 < a := by dsimp [a]; positivity
  have haS : (R:ℝ)*S ≤ a := by dsimp [a]; nlinarith only [hR0]
  let F (x : Bool × ↥U.vertices) := moserW a (correctorCopy u ψ x.1 x.2.val)
  let t := Real.log (8 * (R:ℝ)^3)
  let J := Nat.find (exists_moserExp_ge t)
  have hJ : t ≤ moserExp J := Nat.find_spec (exists_moserExp_ge t)
  have hsmall' (j : ℕ) (hj : j < J) : 32768 * moserExp j ^ 4 * ε ≤ 1 := by
    have hlt : moserExp j < t := lt_of_not_ge (Nat.find_min (exists_moserExp_ge t) hj)
    have hle := pow_le_pow_left₀ (moserExp_pos j).le hlt.le 4
    have hh := mul_le_mul_of_nonneg_right hle hε0
    dsimp [t] at hh
    linarith only [hh,hsmall]
  have hstep (j : ℕ) (hj : j < J) :
      wLpPow U.copyWeight F (3 * moserExp j) ^ ((1:ℝ)/3) ≤
        K * moserExp j ^ 8 * wLpPow U.copyWeight F (moserExp j) :=
    U.minimiser_corrector_reverse_holder R hR hs hU κ hκ v hv hcurl hε0 hε
      ha (moserExp_ge_two j) (hsmall' j hj) p q ψ hψ hS haS hQ
  have hiter := wLpNorm_moserExp_le_of_lt U.copyWeight_nonneg hK J hstep
  have hvol : (U.volume:ℝ) = (R:ℝ)^3 := by simp [volume,hs]
  let δ : ℝ := (8 * (R:ℝ)^3)⁻¹
  have hδ : 0 < δ := by dsimp [δ]; positivity
  have hweight (y : Bool × ↥U.vertices) : δ ≤ U.copyWeight y := by
    rw [copyWeight,hvol]
    have hr : 0 < (R:ℝ)^3 := pow_pos hR0 _
    have he : δ = (1/8) / (R:ℝ)^3 := by dsimp [δ]; ring
    rw [he]
    exact div_le_div_of_nonneg_right (U.vertexWeight_ge_eighth _) hr.le
  have hsup : δ⁻¹ ^ (1 / moserExp J) ≤ Real.exp 1 := by
    dsimp [δ]
    rw [inv_inv,Real.rpow_def_of_pos (by positivity : 0 < 8*(R:ℝ)^3)]
    apply Real.exp_le_exp.2
    rw [mul_one_div, div_le_iff₀ (moserExp_pos J), one_mul]
    exact hJ
  have hF (b : Bool) : |correctorCopy u ψ b x| ≤ Real.exp 1 *
      (1728 * K ^ ((3:ℝ)/4) * wLpNorm U.copyWeight F 2) := by
    have hh := abs_le_rpow_mul_wLpNorm hδ hweight (moserExp_pos J) F (b,⟨x,hx⟩)
    have hn : 0 ≤ wLpNorm U.copyWeight F (moserExp J) :=
      Real.rpow_nonneg (wLpPow_nonneg U.copyWeight_nonneg _ _) _
    calc _ ≤ |F (b,⟨x,hx⟩)| := by
          rw [abs_of_nonneg (moserW_nonneg _)]
          exact abs_le_moserW _
      _ ≤ _ := hh
      _ ≤ Real.exp 1 * wLpNorm U.copyWeight F (moserExp J) :=
        mul_le_mul_of_nonneg_right hsup hn
      _ ≤ _ := mul_le_mul_of_nonneg_left hiter (Real.exp_nonneg _)
  have hsum : |u x| + |ψ x| ≤ |correctorCopy u ψ true x| + |correctorCopy u ψ false x| := by
    simp only [correctorCopy,if_true, Bool.false_eq_true,if_false, Pi.add_apply,Pi.sub_apply]
    have hu : |2*u x| ≤ |ψ x + u x| + |ψ x - u x| := by
      rw [show 2*u x = (ψ x+u x)-(ψ x-u x) by ring]
      simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (ψ x + u x) (-(ψ x - u x))
    have hp : |2*ψ x| ≤ |ψ x + u x| + |ψ x - u x| := by
      rw [show 2*ψ x = (ψ x+u x)+(ψ x-u x) by ring]
      exact abs_add_le _ _
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at hu hp
    linarith only [hu,hp]
  have hnorm : wLpNorm U.copyWeight F 2 = Real.sqrt 2 *
      Real.sqrt (U.inner u u + U.inner ψ ψ + (R:ℝ)^2 * (S+1)^2) := by
    rw [U.copy_wLpNorm_two hU (fun i => by rw [hs]; exact hR),Real.sqrt_mul (by norm_num : (0:ℝ)≤2)]
    dsimp [a]
    rw [mul_pow]
  rw [hnorm] at hF
  change |u x| + |ψ x| ≤ _
  exact hsum.trans (by have h := add_le_add (hF true) (hF false); linarith only [h])

end OrientedLines.Discrete.Box
