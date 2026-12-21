module

public import OrientedLines.Model.ContractionScale
public import OrientedLines.Discrete.Proposition41
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

/-! # The two applications of Lemma 4.5 in the short comparison -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

private theorem matrix_norm_le_two {I : Type} [Fintype I] [DecidableEq I] (M : Matrix I I ℝ)
    (h : ‖(M-1).toEuclideanLin.toContinuousLinearMap‖ ≤ 1) :
    ‖M.toEuclideanLin.toContinuousLinearMap‖ ≤ 2 := by
  let T : Matrix I I ℝ →ₗ[ℝ] (EuclideanSpace ℝ I →L[ℝ] EuclideanSpace ℝ I) :=
    (Matrix.toEuclideanLin.trans LinearMap.toContinuousLinearMap).toLinearMap
  have h1 : T 1 = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ I) := by
    apply ContinuousLinearMap.ext
    intro v
    change Matrix.toEuclideanLin (1 : Matrix I I ℝ) v = v
    change WithLp.toLp 2 ((1 : Matrix I I ℝ) *ᵥ v.ofLp) = v
    rw [Matrix.one_mulVec]
  change ‖T M‖ ≤ 2
  rw [← sub_add_cancel M 1,map_add]
  exact (norm_add_le _ _).trans ((add_le_add h (show ‖T 1‖ ≤ 1 by rw [h1]; exact
    ContinuousLinearMap.norm_id_le)).trans_eq (by norm_num))

private theorem measureReal_ge_one_of_lpNorm {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {k B : ℝ} (hk : 0 < k) (Z : Ω → ℝ)
    (h : MemLp Z (ENNReal.ofReal k) μ ∧ lpNorm Z (ENNReal.ofReal k) μ ≤ B) :
    μ.real {ω | 1 < Z ω} ≤ B^k := by
  have h' := mul_meas_ge_le_pow_eLpNorm' μ (ENNReal.ofReal_pos.mpr hk).ne' ENNReal.ofReal_ne_top
    h.1.aestronglyMeasurable 1
  rw [ENNReal.one_rpow,one_mul,ENNReal.toReal_ofReal hk.le] at h'
  have hsub : {ω | 1 < Z ω} ⊆ {ω | 1 ≤ ‖Z ω‖ₑ} := by
    intro ω hω
    change 1 ≤ ‖Z ω‖ₑ
    rw [← ofReal_norm,ENNReal.one_le_ofReal,Real.norm_eq_abs]
    exact (show 1 < Z ω from hω).le.trans (le_abs_self _)
  refine (measureReal_mono hsub).trans ?_
  have hreal := ENNReal.toReal_mono (ENNReal.rpow_ne_top_of_nonneg hk.le h.1.eLpNorm_ne_top) h'
  rw [← ENNReal.toReal_rpow,toReal_eLpNorm h.1.aestronglyMeasurable] at hreal
  exact hreal.trans (Real.rpow_le_rpow lpNorm_nonneg h.2 hk.le)

/-- With threshold 2 the complement of the good event is covered by the
events where the deviation from the identity exceeds 1. -/
theorem measureReal_alignedCubeGoodEvent_compl_le {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] (U : Box 3) {n a : ℕ}
    (hn : 0 < n) (ha : 0 < a) (hsize : ∀ i, U.size i = n*a)
    {ν : ℝ} (hν : 0 < ν) (κ : Ω → Site 3 → Axis → Axis → ℝ) (s : Axis → ℝ)
    {k B : ℝ} (hk : 0 < k)
    (h : ∀ (V : Box 3) (hV : 0 < V.volume), (∀ i, V.size i = a) →
      let Z := fun ω => ‖(V.normalizedCoarseMatrix hV hν (κ ω) s - 1).toEuclideanLin.toContinuousLinearMap‖
      MemLp Z (ENNReal.ofReal k) μ ∧ lpNorm Z (ENNReal.ofReal k) μ ≤ B) :
    μ.real (U.alignedCubeGoodEvent a hν κ s 2)ᶜ ≤ (n:ℝ)^3 * B^k := by
  let P := U.uniformPartition (fun _ => n) (fun _ => a) (fun _ => hn) (fun _ => ha) hsize
  let M := fun (j : P.Index) ω => (P.cell j).normalizedCoarseMatrix (P.cell_volume_pos j) hν (κ ω) s
  let Z := fun j ω => ‖(M j ω - 1).toEuclideanLin.toContinuousLinearMap‖
  let bad := fun j => {ω | 1 < Z j ω}
  have hb (j : P.Index) : μ.real (bad j) ≤ B^k :=
    measureReal_ge_one_of_lpNorm hk (Z j) (h _ (P.cell_volume_pos j)
      (Partition.uniform_cell_size _ _ _ _ hsize j))
  have hc : Fintype.card P.Index = n^3 := by
    change Fintype.card (Fin 3 → Fin n) = n^3
    simp
  rw [U.alignedCubeGoodEvent_eq (fun _ => n) (fun _ => hn) ha hsize]
  have hsub : (U.coarseGoodEvent (fun _ => n) (fun _ => hn) ha hsize ν hν κ s 2)ᶜ ⊆ ⋃ j, bad j := by
    intro ω hω
    by_contra hx
    refine hω fun j => matrix_norm_le_two (M j ω) (le_of_not_gt fun hj => ?_)
    exact hx (Set.mem_iUnion.mpr ⟨j,hj⟩)
  refine (measureReal_mono hsub).trans ((measureReal_iUnion_fintype_le bad).trans
    ((sum_le_sum fun j _ => hb j).trans_eq ?_))
  rw [Finset.sum_const,card_univ,hc,nsmul_eq_mul,Nat.cast_pow]

private theorem second_moment_of_matrix_bound {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (Z : Ω → ℝ) {C δ t b ν : ℝ}
    (h : MemLp Z (ENNReal.ofReal 2) μ ∧
      lpNorm Z (ENNReal.ofReal 2) μ ≤ C*2^2*(δ+Real.sqrt b+Real.sqrt (t+δ/ν^2)))
    (hb : 0 ≤ b) (ht : 0 ≤ t+δ/ν^2) :
    MemLp Z 2 μ ∧ (∫ ω, (Z ω)^2 ∂μ) ≤ 48*C^2*(δ^2+b+t+δ/ν^2) := by
  norm_num at h
  refine ⟨h.1,?_⟩
  have he := lpNorm_pow_eq_integral_even (n:=2) (by decide) even_two h.1.aestronglyMeasurable
  norm_num at he
  rw [← he]
  refine (pow_le_pow_left₀ lpNorm_nonneg h.2 2).trans ?_
  have hs : (δ+Real.sqrt b+Real.sqrt (t+δ/ν^2))^2 ≤ 3*(δ^2+b+t+δ/ν^2) := by
    nlinarith only [Real.sq_sqrt hb,Real.sq_sqrt ht,sq_nonneg (δ-Real.sqrt b),
      sq_nonneg (δ-Real.sqrt (t+δ/ν^2)),sq_nonneg (Real.sqrt b-Real.sqrt (t+δ/ν^2))]
  linarith only [mul_le_mul_of_nonneg_left hs (sq_nonneg C)]

private theorem short_cube_count_le {n N r : ℕ} (hdiv : 2^n = N*r)
    {S : ℝ} (hs : 0 < S) (hr : S^193 ≤ (r:ℝ))
    (hn : (n:ℝ)*Real.log 2 ≤ 198*Real.log S + Real.log 2) : (N:ℝ) ≤ 2*S^5 := by
  have h := Real.exp_le_exp.mpr hn
  rw [Real.exp_nat_mul,Real.exp_log (by norm_num : (0:ℝ) < 2),Real.exp_add,
    Real.exp_log (by norm_num : (0:ℝ) < 2),show (198:ℝ) = (↑(198:ℕ):ℝ) by norm_num,
    Real.exp_nat_mul,Real.exp_log hs] at h
  have h' : (2:ℝ)^n = (N:ℝ)*r := by exact_mod_cast hdiv
  rw [h'] at h
  apply le_of_mul_le_mul_right _ (show 0 < S^193 by positivity)
  refine (mul_le_mul_of_nonneg_left hr (Nat.cast_nonneg N)).trans (h.trans_eq ?_)
  rw [mul_assoc,← pow_add,mul_comm]

local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- The short comparison with M = 193 + 5. For a = rR we control the
second moment on rectangles of sides aβ, aβ, a and the probability that
some aligned a-cube in the large cube has normalized norm greater than two. -/
theorem exists_dyadic_contraction_moments
    (C₀ c₀ : ℝ) (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) :
    ∃ K S₀ : ℝ, 0 < K ∧ 1 ≤ S₀ ∧ ∀
      {dfix : ℕ} (hdim : dfix = 2 ∨ dfix = 3)
      (l n N r β : ℕ) (hdiv : 2^n = N*r) (hβ : 0 < β)
      (S ν : ℝ) (hν : 3 ≤ ν) (hS : ν ≤ S) (hlarge : S₀ ≤ S)
      (hβs : (β:ℝ) ≤ 2*Real.sqrt S) (hr : S^193 ≤ (r:ℝ))
      (hgap : (n:ℝ)*Real.log 2 ≤ 198*Real.log S + Real.log 2),
      let R : ℕ := 2^l
      let a := r*R
      let Q := Box.originCube R
      let U := Box.originCube (2^(l+n))
      let hQ := Q.volume_pos_iff.mpr (fun _ => by change 0 < 2^l; positivity)
      let hν₀ := (by linarith : 0 < ν)
      let s := fun i : Axis => if i.val < dfix then S else ν
      let σ := lineStreamDiagonal dfix S ν
      let hσ := lineStreamDiagonal_pos (dfix:=dfix) (by linarith : 0 < S) hν₀
      let m₀ := dyadicStreamCutoff σ hσ l
      let m₁ := dyadicStreamCutoff σ hσ (l+n)
      let δ := Q.meanGradientDefect hQ hν₀ m₀ s
      let t := meanStepT dfix S ν
      let b := 2*((n:ℝ)*Real.log 2)*ν*t/(Real.pi*S)
      let μ := environmentLaw dfix
      let κ := multiplierPlaquette m₁
      (if dfix=2 then 1+Real.log (R:ℝ) ≤ C₀*Real.sqrt ν*S^(3/2:ℝ)
        else 1+Real.log (R:ℝ) ≤ C₀*S^2) →
      c₀*S^(3/2:ℝ) ≤ 1+Real.log (R:ℝ) →
      Q.CanonicalMean hQ hν₀ m₀ s → δ ≤ S^(-(1:ℝ)/8) →
      μ.real (U.alignedCubeGoodEvent a hν₀ κ s 2)ᶜ ≤ Real.exp (-((Real.log S)^2)/64) ∧
      ∀ (V : Box 3) (hV : 0 < V.volume), (∀ i, V.size i = Box.fineCubeCounts β 1 i * a) →
        let Z := fun ω => ‖(V.normalizedCoarseMatrix hV hν₀ (κ ω) s - 1).toEuclideanLin.toContinuousLinearMap‖
        MemLp Z 2 μ ∧ (∫ ω, (Z ω)^2 ∂μ) ≤ K*(δ^2 + b + t + δ/ν^2) := by
  obtain ⟨C,S₁,hC,hS₁,hmat⟩ := exists_dyadic_rectangle_matrix_moment C₀ c₀ hC₀ hc₀
  obtain ⟨S₂,_,htail⟩ := exists_short_matrix_tail_scale C 198 hC (by norm_num)
  refine ⟨48*C^2,max S₁ S₂,by positivity,hS₁.trans (le_max_left _ _),?_⟩
  intro dfix hdim l n N r β hdiv hβ S ν hν hS hlarge hβs hr hgap R a Q U hQ hν₀ s σ hσ
    m₀ m₁ δ t b μ κ hRange hlo hcan hδ
  have hs := (le_max_left _ _).trans hlarge
  have hS₀ := hν₀.trans_le hS
  have hR : 0 < R := by unfold R; positivity
  have hnr : 0 < N*r := by rw [← hdiv]; positivity
  have hN : 0 < N := Nat.pos_of_mul_pos_right hnr
  have hr₀ : 0 < r := Nat.pos_of_mul_pos_left hnr
  have ha : 0 < a := Nat.mul_pos hr₀ hR
  have hsize (i : Axis) : U.size i = N*a := by
    change 2^(l+n) = N*(r*2^l)
    rw [pow_add,hdiv,mul_comm, mul_assoc]
  have hpos (i : Axis) : 0 < s i := by unfold s; split <;> assumption
  have hd : 0 ≤ δ := (normalized_mean_matrix_bounds Q hQ hν₀ m₀ s hpos hcan.1 hcan.2).1
  obtain ⟨hk,hδ₁,hb,hprob⟩ := htail dfix S ν ((n:ℝ)*Real.log 2) δ
    ((le_max_right _ _).trans hlarge) hν hS (by positivity) hgap hd hδ
  change 2 ≤ Real.log S at hk
  have hQsize (i : Axis) : Q.size i = R := rfl
  have ht₀ : 0 < t := lt_of_lt_of_le (by positivity) (meanStepT_bounds hν hS dfix).1
  have hb₀ : 0 ≤ b := by unfold b; positivity
  constructor
  · let B := C*(Real.log S)^2*(δ+Real.sqrt b+Real.sqrt (t+δ/ν^2))
    refine (measureReal_alignedCubeGoodEvent_compl_le U hN ha hsize hν₀ κ s
      (k:=Real.log S) (B:=B) (by linarith only [hk]) ?_).trans ?_
    · intro V hV hsize'
      have h := hmat hdim V Q l n R rfl hQsize (fun _ => r) (fun _ => hr₀) hsize'
        rfl 1 le_rfl (by simp) S ν hν hS hs (by
          have : 1 ≤ Real.sqrt S := Real.one_le_sqrt.mpr (hS₁.trans hs)
          linarith only [this]) hr hRange hlo hcan hδ₁ hb (Real.log S) hk (by linarith only [hk])
      exact h
    · exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Nat.cast_nonneg N)
        (short_cube_count_le hdiv hS₀ hr hgap) 3) (show 0 ≤ B^Real.log S by unfold B; positivity)).trans hprob
  · intro V hV hVsize
    let J := Box.fineCubeCounts β r
    have hj (i : Axis) : V.size i = J i * R := by
      rw [hVsize]
      simp only [J,Box.fineCubeCounts,a]
      split <;> simp [mul_assoc]
    have h01 : J 1 = J 0 := by simp [J,Box.fineCubeCounts]
    have hrel : (J 2:ℝ)*β = J 0 := by simp [J,Box.fineCubeCounts,mul_comm]
    have hβ₀ : 1 ≤ (β:ℝ) := by exact_mod_cast hβ
    have hlong : S^193 ≤ (J 0:ℝ) := by
      simp only [J,Box.fineCubeCounts,show (0:Axis) ≠ 2 by decide,↓reduceIte,Nat.cast_mul]
      exact hr.trans (le_mul_of_one_le_left (Nat.cast_nonneg r) hβ₀)
    have h := hmat hdim V Q l n R rfl hQsize J (Box.fineCubeCounts_pos hβ hr₀) hj h01
      β hβ₀ hrel S ν hν hS hs hβs hlong hRange hlo hcan hδ₁ hb 2 le_rfl (by linarith only [hk])
    exact second_moment_of_matrix_bound _ h hb₀ (by positivity : 0 ≤ t+δ/ν^2)

end OrientedLines
