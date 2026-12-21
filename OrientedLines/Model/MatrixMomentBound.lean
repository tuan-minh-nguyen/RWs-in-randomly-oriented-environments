module

public import OrientedLines.Model.TrialErrorMoments

/-! # Polarisation and the moment of the Euclidean operator norm -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal
namespace OrientedLines
open Analysis Discrete

variable {I Ω : Type} [Fintype I] [DecidableEq I] [MeasurableSpace Ω]

private theorem lpNorm_entry_of_quadratic {μ : Measure Ω} {k : ℝ≥0∞} (hk : 1 ≤ k)
    {B : ℝ} (M : Ω → Matrix I I ℝ) (hs : ∀ ω i j, M ω i j = M ω j i)
    (h : ∀ x : I → ℝ, (∑ i, (x i)^2) ≤ 1 →
      let X := fun ω => x ⬝ᵥ (M ω *ᵥ x)
      MemLp X k μ ∧ lpNorm X k μ ≤ B) (i j : I) :
    MemLp (fun ω => M ω i j) k μ ∧ lpNorm (fun ω => M ω i j) k μ ≤ 2*B := by
  let e : I → I → ℝ := fun i => Pi.single i (1:ℝ)
  have he (i : I) : ∑ l, (e i l)^2 = 1 := by simp [e,Pi.single_apply]
  let v := (1/2:ℝ) • (e i + e j)
  let w := (1/2:ℝ) • (e i - e j)
  have he' : ∑ l, ((e i l)^2 + (e j l)^2)/2 = 1 := by
    rw [← Finset.sum_div,sum_add_distrib,he,he]
    norm_num
  have hv : ∑ l, (v l)^2 ≤ 1 := by
    refine le_trans (sum_le_sum ?_) he'.le
    intro l _
    simp only [v,Pi.smul_apply,smul_eq_mul,Pi.add_apply]
    nlinarith [sq_nonneg (e i l - e j l)]
  have hw : ∑ l, (w l)^2 ≤ 1 := by
    refine le_trans (sum_le_sum ?_) he'.le
    intro l _
    simp only [w,Pi.smul_apply,smul_eq_mul,Pi.sub_apply]
    nlinarith [sq_nonneg (e i l + e j l)]
  let X := fun (x : I → ℝ) ω => x ⬝ᵥ (M ω *ᵥ x)
  have hid : (fun ω => M ω i j) = X v - X w := by
    funext ω
    simp only [X,v,w,e,Pi.sub_apply,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      Matrix.mulVec_add,Matrix.mulVec_sub,add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_sub,
      Matrix.mulVec_single_one,single_dotProduct,Matrix.col_apply,one_mul]
    rw [hs ω j i]
    ring
  rw [hid,two_mul]
  exact ⟨(h v hv).1.sub (h w hw).1,(lpNorm_sub_le (h v hv).1 hk).trans
    (add_le_add (h v hv).2 (h w hw).2)⟩

/-- A uniform moment bound for each deterministic datum controls the
operator norm of the random matrix. Only the dimension enters the constant. -/
theorem exists_lpNorm_matrix_of_quadratic (I : Type) [Fintype I] [DecidableEq I] :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} {k : ℝ≥0∞}, 1 ≤ k →
      ∀ {B : ℝ}, 0 ≤ B → ∀ M : Ω → Matrix I I ℝ, (∀ ω i j, M ω i j = M ω j i) →
      (∀ x : I → ℝ, (∑ i, (x i)^2) ≤ 1 →
        let X := fun ω => x ⬝ᵥ (M ω *ᵥ x)
        MemLp X k μ ∧ lpNorm X k μ ≤ B) →
      let Z := fun ω => ‖(M ω).toEuclideanLin.toContinuousLinearMap‖
      MemLp Z k μ ∧ lpNorm Z k μ ≤ C*B := by
  let T : (I → I → ℝ) →ₗ[ℝ] (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  let L := T.toContinuousLinearMap
  let C := 2*‖L‖*(Fintype.card I:ℝ)^2
  refine ⟨C+1,by unfold C; positivity,?_⟩
  intro Ω _ μ k hk B hB M hs h Z
  have he := lpNorm_entry_of_quadratic hk M hs h
  have hm : MemLp (fun ω i j => M ω i j) k μ :=
    memLp_pi_iff.mpr fun i => memLp_pi_iff.mpr fun j => (he i j).1
  have hZ : MemLp Z k μ := (L.comp_memLp' hm).norm
  let G := fun i j ω => ‖M ω i j‖
  have hg (i j : I) : MemLp (G i j) k μ := (he i j).1.norm
  have hg' (i j : I) : lpNorm (G i j) k μ ≤ 2*B := by
    unfold G
    rw [lpNorm_norm (he i j).1.aestronglyMeasurable]
    exact (he i j).2
  have hrow (i : I) : MemLp (∑ j, G i j) k μ := memLp_finsetSum' _ (fun j _ => hg i j)
  have hsum : MemLp (‖L‖ • ∑ i, ∑ j, G i j) k μ :=
    (memLp_finsetSum' _ (fun i _ => hrow i)).const_smul _
  refine lpNorm_le_of_majorant hZ.aestronglyMeasurable hsum ?_ ?_
  · rw [lpNorm_const_smul,coe_nnnorm,Real.norm_of_nonneg (norm_nonneg L)]
    refine le_trans (b:=C*B) ?_ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) hB)
    have hr (i : I) := (lpNorm_sum_le (s:=univ) (fun j _ => hg i j) hk).trans
      (sum_le_sum (fun j _ => hg' i j))
    have hh := (lpNorm_sum_le (s:=univ) (fun i _ => hrow i) hk).trans (sum_le_sum (fun i _ => hr i))
    refine (mul_le_mul_of_nonneg_left hh (norm_nonneg L)).trans_eq ?_
    simp only [C,Finset.sum_const,card_univ,nsmul_eq_mul]
    ring
  · filter_upwards with ω
    change ‖‖L (fun i j => M ω i j)‖‖ ≤ _
    rw [Real.norm_of_nonneg (norm_nonneg _),Pi.smul_apply,smul_eq_mul,Finset.sum_apply]
    refine (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    have hrow₀ (i : I) : 0 ≤ (∑ j, G i j) ω := by
      rw [Finset.sum_apply]
      exact sum_nonneg fun _ _ => norm_nonneg _
    have h₀ := sum_nonneg (s:=univ) fun i _ => hrow₀ i
    apply (pi_norm_le_iff_of_nonneg h₀).mpr
    intro i
    refine le_trans ?_ (single_le_sum (fun i _ => hrow₀ i) (mem_univ i))
    apply (pi_norm_le_iff_of_nonneg (hrow₀ i)).mpr
    intro j
    rw [Finset.sum_apply]
    exact single_le_sum (f:=fun j => G i j ω) (fun _ _ => norm_nonneg _) (mem_univ j)

end OrientedLines
