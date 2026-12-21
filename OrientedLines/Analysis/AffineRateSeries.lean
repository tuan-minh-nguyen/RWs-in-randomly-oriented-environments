module

public import OrientedLines.Analysis.CountableResponse

/-! # Power series for affine quadratic minima with a varying rate -/

@[expose] public section
open ContinuousLinearMap
open scoped RealInnerProductSpace
namespace OrientedLines.Analysis

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [FiniteDimensional ℝ H]

/-- The quadratic form after dividing out the scalar average of the rates. -/
noncomputable def rateQuadratic (J : H →L[ℝ] H) (q : ℝ) (x : H) : ℝ :=
  ⟪x,x⟫ + q*⟪J x,x⟫

noncomputable def rateSeriesOperator (V : Submodule ℝ H) (J : H →L[ℝ] H) : H →L[ℝ] H :=
  -(V.starProjection.comp J)

noncomputable def rateSeriesCoeff (V : Submodule ℝ H) (J : H →L[ℝ] H) (y : H) : ℕ → ℝ
  | 0 => ‖y‖^2
  | n+1 => ⟪J (((rateSeriesOperator V J)^n) y),y⟫

omit [CompleteSpace H] in
theorem norm_rateSeriesOperator_le (V : Submodule ℝ H) (J : H →L[ℝ] H)
    (hJ : ‖J‖≤1) : ‖rateSeriesOperator V J‖≤1 := by
  rw [rateSeriesOperator,norm_neg]
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (by simpa using mul_le_mul V.starProjection_norm_le hJ (norm_nonneg _) zero_le_one)

omit [CompleteSpace H] in
theorem abs_rateSeriesCoeff_le (V : Submodule ℝ H) (J : H →L[ℝ] H)
    (hJ : ‖J‖≤1) (y : H) (n : ℕ) :
    |rateSeriesCoeff V J y n|≤‖y‖^2 := by
  cases n with
  | zero => rw [rateSeriesCoeff, abs_of_nonneg (sq_nonneg ‖y‖)]
  | succ n =>
    have hpow : ‖(rateSeriesOperator V J)^n‖≤1 := by
      cases n with
      | zero => exact norm_id_le
      | succ n =>
        exact (norm_pow_le' _ (Nat.succ_pos n)).trans
          (pow_le_one₀ (norm_nonneg _) (norm_rateSeriesOperator_le V J hJ))
    have h1 : ‖((rateSeriesOperator V J)^n) y‖≤‖y‖ :=
      (ContinuousLinearMap.le_opNorm _ _).trans (by simpa using mul_le_mul_of_nonneg_right hpow (norm_nonneg y))
    have h2 : ‖J (((rateSeriesOperator V J)^n) y)‖≤‖y‖ :=
      (J.le_opNorm _).trans (by simpa using mul_le_mul hJ h1 (norm_nonneg _) zero_le_one)
    rw [rateSeriesCoeff]
    exact (abs_real_inner_le_norm _ _).trans (by rw [pow_two]; gcongr)

omit [CompleteSpace H] in
theorem summable_rateSeriesCoeff (V : Submodule ℝ H) (J : H →L[ℝ] H)
    (hJ : ‖J‖≤1) (y : H) {q : ℝ} (hq : |q|<1) :
    Summable (fun n => rateSeriesCoeff V J y n*q^n) := by
  apply Summable.of_norm_bounded (g := fun n => ‖y‖^2*|q|^n)
    ((summable_geometric_of_lt_one (abs_nonneg _) hq).mul_left _)
  intro n
  rw [Real.norm_eq_abs,abs_mul,abs_pow]
  exact mul_le_mul_of_nonneg_right (abs_rateSeriesCoeff_le V J hJ y n) (by positivity)

/-- The minimum of the perturbed quadratic form is given by a convergent
power series at the reference rate. All coefficients are bounded by the
unperturbed minimum. -/
theorem exists_rateSeries_minimizer (V : Submodule ℝ H) (J : H →L[ℝ] H)
    (hJ : ‖J‖≤1) (hJs : ∀ x y, ⟪J x,y⟫=⟪x,J y⟫)
    (y : H) (hy : y∈Vᗮ) {q : ℝ} (hq : |q|<1) :
    ∃ z : H, z-y∈V ∧
      (∀ w : H, w-y∈V → rateQuadratic J q z≤rateQuadratic J q w) ∧
      rateQuadratic J q z=∑' n, rateSeriesCoeff V J y n*q^n := by
  let B := rateSeriesOperator V J
  let L : H →L[ℝ] H := q • B
  have hL : ‖L‖<1 := by
    change ‖q • B‖ < 1
    rw [norm_smul,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (norm_rateSeriesOperator_le V J hJ) (abs_nonneg q)).trans_lt
      (by simpa using hq)
  let N : H →L[ℝ] H := ∑' n : ℕ, L^n
  let z := N y
  have hN : (1-L)*N=1 := mul_neg_geom_series L hL
  have hz : z-y=L z := by
    have he := congrArg (fun T : H →L[ℝ] H => T y) hN
    change ((1-L)*N) y=(1 : H →L[ℝ] H) y at he
    change N y-L (N y)=y at he
    change z-L z=y at he
    exact sub_eq_iff_eq_add.mpr (by rw [← he]; abel)
  have hz' : z-y= -q • V.starProjection (J z) := by
    rw [hz]; simp [L,B,rateSeriesOperator,smul_neg,neg_smul]
  have hmem : z-y∈V := hz' ▸ V.smul_mem _ (V.starProjection_apply_mem _)
  have horth (u : H) (hu : u∈V) : ⟪z+q • J z,u⟫=0 := by
    have he : z+q • J z=y+q • (J z-V.starProjection (J z)) := by
      calc
        _ = y+(z-y)+q • J z := by abel
        _ = _ := by rw [hz',smul_sub,neg_smul]; abel
    rw [he,inner_add_left,real_inner_smul_left]
    rw [real_inner_comm u y,Submodule.inner_right_of_mem_orthogonal hu hy,
      real_inner_comm u (J z-V.starProjection (J z)),
      Submodule.inner_right_of_mem_orthogonal hu (V.sub_starProjection_mem_orthogonal _)]
    ring
  have hmin (w : H) (hw : w-y∈V) : rateQuadratic J q z≤rateQuadratic J q w := by
    let u := w-z
    have hu : u∈V := by
      dsimp [u]; rw [show w-z=(w-y)-(z-y) by abel]
      exact V.sub_mem hw hmem
    have he : rateQuadratic J q w=rateQuadratic J q z+rateQuadratic J q u := by
      have hwu : w=z+u := by dsimp [u]; abel
      have ho := horth u hu
      rw [inner_add_left,real_inner_smul_left] at ho
      conv_lhs => rw [hwu]
      unfold rateQuadratic
      simp only [inner_add_left,inner_add_right,map_add]
      rw [real_inner_comm z u, hJs u z,real_inner_comm (J z) u]
      nlinarith only [ho]
    have hpos : 0≤rateQuadratic J q u := by
      have hJu : ‖J u‖≤‖u‖ := (J.le_opNorm u).trans (by simpa using (mul_le_mul_of_nonneg_right hJ (norm_nonneg u)))
      have h := (abs_real_inner_le_norm (J u) u).trans
        (mul_le_mul_of_nonneg_right hJu (norm_nonneg u))
      have hqJ : |q*⟪J u,u⟫|≤‖u‖^2 := by
        rw [abs_mul,pow_two]
        exact (mul_le_mul (le_of_lt hq) h (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
      unfold rateQuadratic
      rw [real_inner_self_eq_norm_sq]
      linarith only [neg_abs_le (q*⟪J u,u⟫),hqJ]
    rw [he]
    linarith only [hpos]
  refine ⟨z,hmem,hmin,?_⟩
  have hquad : rateQuadratic J q z=‖y‖^2+q*⟪J z,y⟫ := by
    have ho := horth (z-y) hmem
    rw [inner_add_left,real_inner_smul_left,inner_sub_right,inner_sub_right] at ho
    have hzy : ⟪z,y⟫=‖y‖^2 := by
      have h := Submodule.inner_right_of_mem_orthogonal hmem hy
      rw [inner_sub_left,real_inner_self_eq_norm_sq] at h
      linarith only [h]
    unfold rateQuadratic
    rw [← hzy]
    linarith only [ho]
  rw [hquad,(summable_rateSeriesCoeff V J hJ y hq).tsum_eq_zero_add]
  simp only [rateSeriesCoeff,pow_zero,mul_one,pow_succ]
  have hsum := summable_geometric_of_norm_lt_one hL
  let f : (H →L[ℝ] H) →L[ℝ] ℝ :=
    (innerSL ℝ y).comp (J.comp (ContinuousLinearMap.apply ℝ H y))
  -- Evaluate the operator series against the second argument of the inner product.
  have hf (T : H →L[ℝ] H) : f T=⟪J (T y),y⟫ := by
    change ⟪y,J (T y)⟫=⟪J (T y),y⟫
    exact real_inner_comm _ _
  have hs := f.hasSum hsum.hasSum
  have he : (∑' n : ℕ, ⟪J ((L^n) y),y⟫)=⟪J z,y⟫ := by
    rw [← hf N,← hs.tsum_eq]
    apply tsum_congr
    intro n
    rw [hf]
  have hpow (n : ℕ) : ⟪J ((L^n) y),y⟫=⟪J ((B^n) y),y⟫*q^n := by
    simp [L,smul_pow,real_inner_smul_left,mul_comm]
  simp_rw [hpow] at he
  rw [← he,← tsum_mul_left]
  congr 1
  apply tsum_congr
  intro n
  change q*(⟪J ((B^n) y),y⟫*q^n)=⟪J ((B^n) y),y⟫*(q^n*q)
  ring

open Filter
open scoped Topology

/-- The orthogonal projections onto the transformed variations depend
continuously on a finite-dimensional nilpotent shear and the input vector. -/
theorem continuous_rateProjection {X : Type*} [MetricSpace X]
    (V : Submodule ℝ H) (A : X → H →L[ℝ] H) (hA : Continuous A)
    (hnil : ∀ x x' z, A x (A x' z)=0) :
    Continuous (fun p : X × H => (transformedVariation V (1+A p.1)).starProjection p.2) := by
  rw [continuous_iff_seqContinuous]
  intro p p₀ hp
  let x := p₀.2-A p₀.1 p₀.2
  let T := fun n => (1 : H →L[ℝ] H)+A (p n).1
  let T₀ := (1 : H →L[ℝ] H)+A p₀.1
  let W := fun n => transformedVariation V (T n)
  let W₀ := transformedVariation V T₀
  have hTx : T₀ x=p₀.2 := by
    simp [T₀,x,map_sub,hnil]
  have hAt : Tendsto (fun n => A (p n).1) atTop (𝓝 (A p₀.1)) :=
    hA.continuousAt.tendsto.comp (continuous_fst.continuousAt.tendsto.comp hp)
  have hT : Tendsto T atTop (𝓝 T₀) := tendsto_const_nhds.add hAt
  have hw : Tendsto (fun n => T n x) atTop (𝓝 p₀.2) := by
    rw [← hTx]
    exact (ContinuousLinearMap.apply ℝ H x).continuous.continuousAt.tendsto.comp hT
  have hY : Tendsto (fun n => transformedMinimizer V x (T n)) atTop
      (𝓝 (transformedMinimizer V x T₀)) := by
    apply tendsto_minimizer_of_nilpotent_series
    · intro n m
      ext z : 1
      exact hnil _ _ _
    · exact hAt
  have hP : Tendsto (fun n => (W n).starProjection (T n x)) atTop
      (𝓝 (W₀.starProjection p₀.2)) := by
    have hh := hw.sub hY
    simpa only [transformedMinimizer,sub_sub_cancel,hTx,W,W₀] using hh
  have hnorm : Tendsto (fun n => ‖(W n).starProjection ((p n).2-T n x)‖) atTop (𝓝 0) := by
    apply squeeze_zero (fun n => norm_nonneg _)
      (fun n => (W n).norm_starProjection_apply_le _)
    simpa only [Function.comp_def,sub_self,norm_zero] using ((continuous_snd.continuousAt.tendsto.comp hp).sub hw).norm
  have hz := tendsto_zero_iff_norm_tendsto_zero.mpr hnorm
  have hf := hz.add hP
  simpa only [Function.comp_def,map_sub,sub_add_cancel,W,W₀,T,T₀,zero_add] using hf

omit [CompleteSpace H] in
/-- Continuity of the coefficients when the minimizing vector and the
orthogonal projections vary continuously. -/
theorem continuous_rateSeriesCoeff {X : Type*} [TopologicalSpace X]
    (W : X → Submodule ℝ H) (y : X → H) (J : H →L[ℝ] H)
    (hy : Continuous y)
    (hP : Continuous (fun p : X × H => (W p.1).starProjection p.2)) (n : ℕ) :
    Continuous (fun t => rateSeriesCoeff (W t) J (y t) n) := by
  have hBn (k : ℕ) : Continuous (fun t => ((rateSeriesOperator (W t) J)^k) (y t)) := by
    induction k with
    | zero => simpa only [pow_zero,one_apply_eq_self] using hy
    | succ k ih =>
      simp only [pow_succ',mul_apply_eq_comp,rateSeriesOperator,neg_apply,comp_apply]
      have h := hP.comp (continuous_id.prodMk (J.continuous.comp ih))
      exact h.neg
  cases n with
  | zero => exact hy.norm.pow 2
  | succ k => exact (J.continuous.comp (hBn k)).inner hy

/-- Continuity of each scalar coefficient in the finite shear parameters. -/
theorem continuous_rateSeriesCoeff_shear {X : Type*} [MetricSpace X]
    (V : Submodule ℝ H) (x : H) (J : H →L[ℝ] H) (A : X → H →L[ℝ] H)
    (hA : Continuous A) (hnil : ∀ x x' z, A x (A x' z)=0) (n : ℕ) :
    Continuous (fun t : X =>
      rateSeriesCoeff (transformedVariation V (1+A t)) J
        (transformedMinimizer V x (1+A t)) n) := by
  let W := fun t => transformedVariation V (1+A t)
  let y := fun t => transformedMinimizer V x (1+A t)
  have hP : Continuous (fun p : X × H => (W p.1).starProjection p.2) :=
    continuous_rateProjection V A hA hnil
  have hy : Continuous y := by
    rw [continuous_iff_seqContinuous]
    intro a b hab
    change Tendsto (fun k => transformedMinimizer V x (1+A (a k))) atTop
      (𝓝 (transformedMinimizer V x (1+A b)))
    apply tendsto_minimizer_of_nilpotent_series
    · intro k j
      ext z : 1
      exact hnil _ _ _
    · exact hA.continuousAt.tendsto.comp hab
  exact continuous_rateSeriesCoeff W y J hy hP n

end OrientedLines.Analysis
