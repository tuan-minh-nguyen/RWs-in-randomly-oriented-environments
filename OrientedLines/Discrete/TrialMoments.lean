module

public import OrientedLines.Discrete.PotentialMoments
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

/-!
# Uniform moments of the constant trial

The fourth moment of the stream on a constant field is controlled by the
fourth moments of individual plaquette coefficients. The edge weights
sum to the cell volume in each direction, so the resulting second moment
of the minimizing energy is uniform in the cell size.
-/

@[expose] public section

open MeasureTheory
open scoped ENNReal
namespace OrientedLines
/-- For an even positive integer the power of the real Lp norm is its moment. -/
theorem lpNorm_pow_eq_integral_even {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} {n : ℕ} (hn : n ≠ 0) (he : Even n)
    (hf : AEStronglyMeasurable f μ) :
    (lpNorm f (n : ℝ≥0∞) μ) ^ n = ∫ ω, f ω ^ n ∂μ := by
  rw [lpNorm_eq_integral_norm_rpow_toReal (by exact_mod_cast hn) (by finiteness) hf]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast, Real.norm_eq_abs, he.pow_abs]
  rw [← Real.rpow_mul_natCast (integral_nonneg fun ω => he.pow_nonneg _)]
  simp [inv_mul_cancel₀ (by exact_mod_cast hn : (n : ℝ) ≠ 0)]


namespace Discrete.Box
variable (U : Box 3)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem lpNorm_mul_const_left (n : ℝ≥0∞) (c : ℝ) (f : Ω → ℝ) :
    lpNorm (fun ω => c * f ω) n μ = |c| * lpNorm f n μ := by
  change lpNorm (c • f) n μ = |c| * lpNorm f n μ
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_eq_abs]

private theorem edgeWeight_ge_quarter (x : Site 3) (i : Fin 3) :
    (1/4 : ℝ) ≤ U.edgeWeight x i := by
  have hh (j : Fin 3) : (1/2 : ℝ) ≤ U.faceWeight x j := by
    unfold faceWeight; split <;> norm_num
  have h := Finset.prod_le_prod (s := ({i} : Finset (Fin 3))ᶜ)
    (f := fun _ => (1/2 : ℝ)) (g := fun j => U.faceWeight x j)
    (fun _ _ => by norm_num) (fun j _ => hh j)
  rw [Finset.prod_const, Finset.card_compl, Fintype.card_fin, Finset.card_singleton] at h
  norm_num at h
  exact h

private theorem plaquetteWeight_le_one (x : Site 3) (i j : Fin 3) :
    U.plaquetteWeight x i j ≤ 1 := by
  unfold plaquetteWeight
  apply Finset.prod_le_one (fun k _ => (U.faceWeight_pos x k).le)
  intro k _
  unfold faceWeight
  split <;> norm_num

omit [IsProbabilityMeasure μ] in
/-- Uniform L4 estimate for constant-field stream responses. The bound does not grow
with the number of vertices or edges. -/
theorem lpNorm_streamOp_constField_four_le {κ : Ω → Site 3 → Fin 3 → Fin 3 → ℝ}
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) 4 μ)
    {M : ℝ} (hM : 0 ≤ M) (hK : ∀ x i j, lpNorm (fun ω => κ ω x i j) 4 μ ≤ M)
    (p : Fin 3 → ℝ) (x : Site 3) (i : Fin 3) :
    lpNorm (fun ω => U.streamOp (κ ω) (constField p) x i) 4 μ ≤ 8 * (∑ j, |p j|) * M := by
  let A := ∑ j, |p j|
  have hA : 0 ≤ A := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have term (y : Site 3) (k l j : Fin 3) :
      MemLp (fun ω => U.plaquetteWeight y k l * κ ω y k l * p j / 2) 4 μ ∧
      lpNorm (fun ω => U.plaquetteWeight y k l * κ ω y k l * p j / 2) 4 μ ≤ |p j| * M / 2 := by
    have he : (fun ω => U.plaquetteWeight y k l * κ ω y k l * p j / 2) =
        fun ω => (U.plaquetteWeight y k l * p j / 2) * κ ω y k l := by
      funext ω; ring
    rw [he,lpNorm_mul_const_left]
    refine ⟨(hκ y k l).const_mul _,?_⟩
    have hc : |U.plaquetteWeight y k l * p j / 2| ≤ |p j|/2 := by
      have hw : 0 ≤ U.plaquetteWeight y k l := by
        unfold plaquetteWeight
        exact Finset.prod_nonneg fun j _ => (U.faceWeight_pos y j).le
      rw [abs_div,abs_mul,abs_of_nonneg hw,
        abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact div_le_div_of_nonneg_right (by simpa using (mul_le_mul_of_nonneg_right
        (U.plaquetteWeight_le_one y k l) (abs_nonneg (p j)))) (by norm_num)
    exact (mul_le_mul_of_nonneg_left (hK y k l) (abs_nonneg _)).trans
      (by calc
        _ ≤ (|p j|/2) * M := mul_le_mul_of_nonneg_right hc hM
        _ = _ := by ring)
  have sm (s : Finset (Fin 3)) (y : Fin 3 → Site 3) (k l : Fin 3 → Fin 3) :
      MemLp (fun ω => ∑ j ∈ s, U.plaquetteWeight (y j) (k j) (l j) *
        κ ω (y j) (k j) (l j) * p j / 2) 4 μ ∧
      lpNorm (fun ω => ∑ j ∈ s, U.plaquetteWeight (y j) (k j) (l j) *
        κ ω (y j) (k j) (l j) * p j / 2) 4 μ ≤ A * M / 2 := by
    let f := fun j ω => U.plaquetteWeight (y j) (k j) (l j) * κ ω (y j) (k j) (l j) * p j / 2
    have hf (j : Fin 3) := term (y j) (k j) (l j) j
    refine ⟨memLp_finsetSum s (fun j _ => (hf j).1),?_⟩
    change lpNorm (fun ω => ∑ j ∈ s, f j ω) 4 μ ≤ A * M / 2
    rw [show (fun ω => ∑ j ∈ s, f j ω) = ∑ j ∈ s, f j by funext ω; simp]
    refine (lpNorm_sum_le (fun j _ => (hf j).1) (by norm_num : (1:ℝ≥0∞) ≤ 4)).trans ?_
    calc
      _ ≤ ∑ j ∈ s, |p j| * M / 2 := Finset.sum_le_sum fun j _ => (hf j).2
      _ ≤ ∑ j : Fin 3, |p j| * M / 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => by positivity)
      _ = _ := by rw [← Finset.sum_div,← Finset.sum_mul]
  let f₁ := fun ω => ∑ l ∈ Finset.univ.filter (fun l => (x,i,l) ∈ U.plaquettes),
    U.plaquetteWeight x i l * κ ω x i l * p l / 2
  let f₂ := fun ω => ∑ l ∈ Finset.univ.filter (fun l => (x-unit l,i,l) ∈ U.plaquettes),
    U.plaquetteWeight (x-unit l) i l * κ ω (x-unit l) i l * p l / 2
  let f₃ := fun ω => ∑ k ∈ Finset.univ.filter (fun k => (x,k,i) ∈ U.plaquettes),
    U.plaquetteWeight x k i * κ ω x k i * p k / 2
  let f₄ := fun ω => ∑ k ∈ Finset.univ.filter (fun k => (x-unit k,k,i) ∈ U.plaquettes),
    U.plaquetteWeight (x-unit k) k i * κ ω (x-unit k) k i * p k / 2
  have h₁ : MemLp f₁ 4 μ ∧ lpNorm f₁ 4 μ ≤ A*M/2 := sm _ (fun _ => x) (fun _ => i) id
  have h₂ : MemLp f₂ 4 μ ∧ lpNorm f₂ 4 μ ≤ A*M/2 := sm _ (fun l => x-unit l) (fun _ => i) id
  have h₃ : MemLp f₃ 4 μ ∧ lpNorm f₃ 4 μ ≤ A*M/2 := sm _ (fun _ => x) id (fun _ => i)
  have h₄ : MemLp f₄ 4 μ ∧ lpNorm f₄ 4 μ ≤ A*M/2 := sm _ (fun l => x-unit l) id (fun _ => i)
  have he : (fun ω => U.streamOp (κ ω) (constField p) x i) =
      fun ω => (U.edgeWeight x i)⁻¹ * (f₁+f₂-f₃-f₄) ω := by
    funext ω
    rw [streamOp,U.streamNum_constField]
    dsimp only [f₁,f₂,f₃,f₄,Pi.add_apply,Pi.sub_apply]
    ring
  rw [he,lpNorm_mul_const_left,abs_of_nonneg (inv_nonneg.mpr (U.edgeWeight_pos x i).le)]
  have ha := lpNorm_add_le h₁.1 (g := f₂) (by norm_num : (1:ℝ≥0∞) ≤ 4)
  have hb := lpNorm_sub_le (h₁.1.add h₂.1) (g := f₃) (by norm_num : (1:ℝ≥0∞) ≤ 4)
  have hc := lpNorm_sub_le ((h₁.1.add h₂.1).sub h₃.1) (g := f₄) (by norm_num : (1:ℝ≥0∞) ≤ 4)
  have hsum : lpNorm (f₁+f₂-f₃-f₄) 4 μ ≤ 2*A*M := by linarith only [ha,hb,hc,h₁.2,h₂.2,h₃.2,h₄.2]
  have hw : (U.edgeWeight x i)⁻¹ ≤ 4 := by
    rw [inv_eq_one_div,div_le_iff₀ (U.edgeWeight_pos x i)]
    linarith only [U.edgeWeight_ge_quarter x i]
  calc
    _ ≤ 4 * (2*A*M) := mul_le_mul hw hsum lpNorm_nonneg (by norm_num)
    _ = _ := by ring


omit [IsProbabilityMeasure μ] in
/-- L2 norm of the squared weighted stream norm, uniform in the cell size. -/
theorem lpNorm_streamEnergy_two_le (hsize : ∀ j, 0 < U.size j)
    {κ : Ω → Site 3 → Fin 3 → Fin 3 → ℝ}
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) 4 μ)
    {M : ℝ} (hM : 0 ≤ M) (hK : ∀ x i j, lpNorm (fun ω => κ ω x i j) 4 μ ≤ M)
    (p : Fin 3 → ℝ) :
    lpNorm (fun ω => U.edgeInner (U.streamOp (κ ω) (constField p))
      (U.streamOp (κ ω) (constField p))) 2 μ ≤ 3 * (8*(∑ j, |p j|)*M)^2 := by
  let F := fun ω => U.streamOp (κ ω) (constField p)
  let B := 8*(∑ j, |p j|)*M
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hF (e : Site 3 × Fin 3) : MemLp (fun ω => F ω e.1 e.2) 4 μ :=
    U.memLp_streamOp hκ (constField p) e.1 e.2
  have hF2 (e : Site 3 × Fin 3) : MemLp (fun ω => (F ω e.1 e.2)^2) 2 μ := by
    let : ENNReal.HolderTriple 4 4 2 := ⟨by
      rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
        ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num⟩
    simpa only [pow_two] using (hF e).mul' (hF e)
  have hsq (e : Site 3 × Fin 3) :
      lpNorm (fun ω => (F ω e.1 e.2)^2) 2 μ ≤ B^2 := by
    have h1 := lpNorm_pow_eq_integral_even (n := 4) (by decide) (by decide) (hF e).aestronglyMeasurable
    have h2 := lpNorm_pow_eq_integral_even (n := 2) (by decide) (by decide) (hF2 e).aestronglyMeasurable
    norm_num at h1 h2
    have he : (lpNorm (fun ω => (F ω e.1 e.2)^2) 2 μ)^2 =
        (lpNorm (fun ω => F ω e.1 e.2) 4 μ)^4 := by
      rw [h1,h2]
      congr 1; funext ω; ring
    have h4 := U.lpNorm_streamOp_constField_four_le hκ hM hK p e.1 e.2
    have h4' := pow_le_pow_left₀ (lpNorm_nonneg (f := fun ω => F ω e.1 e.2) (p := 4) (μ := μ)) h4 4
    change (lpNorm (fun ω => F ω e.1 e.2) 4 μ)^4 ≤ B^4 at h4'
    rw [← he] at h4'
    exact le_of_sq_le_sq (by simpa only [← pow_mul] using h4') (sq_nonneg B)
  let w := fun e : Site 3 × Fin 3 => U.edgeWeight e.1 e.2 / (U.volume : ℝ)
  let f := fun e ω => w e * (F ω e.1 e.2)^2
  have he : (fun ω => U.edgeInner (F ω) (F ω)) = ∑ e ∈ U.edges, f e := by
    funext ω
    unfold edgeInner
    simp only [Finset.sum_apply,f,w]
    rw [Finset.sum_div]
    apply Finset.sum_congr rfl
    intro e _
    ring
  have hw (e : Site 3 × Fin 3) : 0 ≤ w e :=
    div_nonneg (U.edgeWeight_pos e.1 e.2).le (Nat.cast_nonneg _)
  change lpNorm (fun ω => U.edgeInner (F ω) (F ω)) 2 μ ≤ 3*B^2
  rw [he]
  refine (lpNorm_sum_le (fun e _ => (hF2 e).const_mul (w e)) (by norm_num : (1:ℝ≥0∞) ≤ 2)).trans ?_
  have hsum : ∑ e ∈ U.edges, w e = 3 := by
    dsimp [w]
    rw [← Finset.sum_div,U.sum_edges]
    simp only [U.sum_edgeWeight_edgeSet _ hsize,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    field_simp [Nat.cast_ne_zero.mpr (Nat.ne_of_gt (U.volume_pos_iff.mpr hsize))]; norm_num
  calc
    _ ≤ ∑ e ∈ U.edges, w e * B^2 := by
      apply Finset.sum_le_sum
      intro e _
      change lpNorm (fun ω => w e * (F ω e.1 e.2)^2) 2 μ ≤ _
      rw [lpNorm_mul_const_left,abs_of_nonneg (hw e)]
      exact mul_le_mul_of_nonneg_left (hsq e) (hw e)
    _ = _ := by rw [← Finset.sum_mul,hsum]

/-- The complete constant-trial L2 energy estimate for pure-gradient and pure-flux data. -/
theorem lpNorm_pairEnergy_two_le (hsize : ∀ j, 0 < U.size j)
    {ν : ℝ} (hν : 0 < ν)
    {κ : Ω → Site 3 → Fin 3 → Fin 3 → ℝ}
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) 4 μ)
    {M : ℝ} (hM : 0 ≤ M) (hK : ∀ x i j, lpNorm (fun ω => κ ω x i j) 4 μ ≤ M)
    (p q : Fin 3 → ℝ) :
    lpNorm (fun ω => U.coarseForm (fun _ _ => ν) (κ ω) p 0 +
      U.coarseForm (fun _ _ => ν) (κ ω) 0 q) 2 μ ≤
      ν*(∑ j, p j^2) + ν⁻¹*(∑ j, q j^2) + 6*ν⁻¹*(8*(∑ j, |p j|)*M)^2 := by
  let F := fun ω => U.streamOp (κ ω) (constField p)
  let G := fun ω => U.edgeInner (F ω) (F ω)
  let C := ν*(∑ j, p j^2) + ν⁻¹*(∑ j,q j^2)
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hG : MemLp G 2 μ := by
    have h := U.memLp_constTrial_two (σ := fun _ _ => (1:ℝ)) hκ (p,0)
    have he : (fun ω => U.edgeInner (constField p) (mulHom (fun _ _ => (1:ℝ)) (constField p)) +
      U.edgeInner (constField 0 - F ω) (mulHom (fun _ _ => ((1:ℝ)⁻¹)) (constField 0 - F ω))) =
      (fun _ : Ω => ∑ j, p j^2) + G := by
      funext ω
      simp only [Pi.add_apply, inv_one, U.edgeInner_mulHom_const, one_mul, U.edgeInner_constField_self hsize]
      have hz : constField (0 : Fin 3 → ℝ) = 0 := rfl
      rw [hz,zero_sub,U.edgeInner_neg_right,U.edgeInner_comm (-F ω) (F ω),U.edgeInner_neg_right,neg_neg]
    change MemLp (fun ω => U.edgeInner (constField p) (mulHom (fun _ _ => (1:ℝ)) (constField p)) +
      U.edgeInner (constField 0 - F ω) (mulHom (fun _ _ => ((1:ℝ)⁻¹)) (constField 0 - F ω))) 2 μ at h
    rw [he] at h
    have h' := h.sub (memLp_const (∑ j, p j^2))
    convert h' using 1
    ext ω; simp
  let E := fun ω => U.coarseForm (fun _ _ => ν) (κ ω) p 0 +
      U.coarseForm (fun _ _ => ν) (κ ω) 0 q
  have hle (ω : Ω) : ‖E ω‖ ≤ C + 2*ν⁻¹*G ω := by
    rw [Real.norm_eq_abs,abs_of_nonneg (add_nonneg (U.coarseForm_nonneg (fun _ _ => hν.le) _ _ _)
      (U.coarseForm_nonneg (fun _ _ => hν.le) _ _ _))]
    have hp := U.coarseForm_const_le hsize hν (κ ω) p 0
    have hq := U.coarseForm_zero_le (fun _ _ => hν.le) (κ ω) q
    rw [U.edgeInner_mulHom_const,U.edgeInner_constField_self hsize] at hq
    change E ω ≤ _
    dsimp only [E,C,G,F]
    have hz : ∑ j : Fin 3, (0 : Fin 3 → ℝ) j ^2 = 0 := by simp
    rw [hz,mul_zero,add_zero] at hp
    linarith only [hp,hq]
  have hMem : MemLp (fun ω => C + 2*ν⁻¹*G ω) 2 μ :=
    (memLp_const C).add (hG.const_mul (2*ν⁻¹))
  change lpNorm E 2 μ ≤ _
  refine (lpNorm_mono_real hMem hle).trans ?_
  have hsum := lpNorm_add_le (f := fun _ : Ω => C)
    (g := fun ω => 2*ν⁻¹*G ω) (μ := μ) (memLp_const C) (by norm_num : (1:ℝ≥0∞) ≤ 2)
  change lpNorm (fun ω => C + 2*ν⁻¹*G ω) 2 μ ≤ _ at hsum
  rw [lpNorm_const' (by norm_num) (by norm_num),Real.norm_eq_abs,abs_of_nonneg hC,
    probReal_univ,Real.one_rpow,mul_one, lpNorm_mul_const_left,abs_of_nonneg (by positivity)] at hsum
  exact hsum.trans (by
    have h := mul_le_mul_of_nonneg_left (U.lpNorm_streamEnergy_two_le hsize hκ hM hK p)
      (show 0 ≤ 2*ν⁻¹ by positivity)
    dsimp only [C,G,F] at *
    linarith only [h])

end Discrete.Box
end OrientedLines
