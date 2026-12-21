module
public import OrientedLines.Model.FiniteLineResolventSum
public import OrientedLines.Model.SymmetricTransverseMass
public import OrientedLines.Model.ShiftedAdditiveMaximal

/-! # Resolvent estimate for finite-line observables centered at each shift -/
@[expose] public section
open MeasureTheory Finset Set
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Discrete
variable {dfix R : ℕ} [NeZero R]

theorem inner_shiftedSymmetricTransition_pow_le (D : ℝ) (K : ℕ) (hK : 4*D≤K)
    (f : ShiftedEnvironment dfix R→ℝ)
    (hf : Measurable[finiteLineSigma dfix R D] f)
    (h₂ : MemLp f 2 (shiftedEnvironmentLaw R dfix))
    (hc : ∀ θ,∫ ω,f (ω,θ) ∂environmentLaw dfix=0) (n : ℕ) :
    ⟪h₂.toLp f,(shiftedSymmetricTransition ^ n : ShiftedEnvL2 dfix R →L[ℝ] ShiftedEnvL2 dfix R) (h₂.toLp f)⟫ ≤
      ‖h₂.toLp f‖^2*min 1 ((18:ℝ)*(2*K+1)^2/(n+1)) := by
  classical
  let g := h₂.toLp f
  change ⟪g,(shiftedSymmetricTransition ^ n : ShiftedEnvL2 dfix R →L[ℝ] ShiftedEnvL2 dfix R) g⟫≤_
  rw [mul_min_of_nonneg _ _ (sq_nonneg _)]
  apply le_min
  · rw [mul_one]
    calc
      _ ≤ ‖g‖*‖(shiftedSymmetricTransition^n : ShiftedEnvL2 dfix R →L[ℝ] ShiftedEnvL2 dfix R) g‖ :=
        real_inner_le_norm _ _
      _ ≤ ‖g‖*‖g‖ := by
        gcongr
        induction n with
        | zero => simp
        | succ n ih =>
          rw [pow_succ',mul_apply_eq_comp]
          exact ((shiftedSymmetricTransition (dfix:=dfix) (R:=R)).le_opNorm _).trans
            ((mul_le_of_le_one_left (norm_nonneg _) norm_shiftedSymmetricTransition_le).trans ih)
      _ = _ := by ring
  rw [shiftedSymmetricTransition_pow_apply,real_inner_smul_right,inner_sum]
  have hb (c : Fin n→Choice) :
      ⟪g,shiftedTransLp (∑ k,spatialJump (c k)) g⟫≤ ‖g‖^2*∑ i : OrientedAxis dfix,
        (if ∀ j : Axis,j≠i.1→|(∑ k,spatialJump (c k) j : ℤ)|≤(K:ℤ) then (1:ℝ) else 0) := by
    refine (le_abs_self _).trans ((abs_inner_finiteLine_translate_le D _ f hf h₂ hc).trans ?_)
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply Finset.sum_le_sum
    intro i hi
    split
    · rename_i h
      have he (j : Axis) (hj : j≠i.1) : |(∑ k,spatialJump (c k) j : ℤ)|≤(K:ℤ) := by
        have hh := (h j hj).trans hK
        simp only [Finset.sum_apply] at hh
        exact_mod_cast hh
      rw [if_pos he]
    · split <;> norm_num
  calc
    _ ≤ (1/6:ℝ)^n*∑ c : Fin n→Choice,‖g‖^2*∑ i : OrientedAxis dfix,
        (if ∀ j : Axis,j≠i.1→|(∑ k,spatialJump (c k) j : ℤ)|≤(K:ℤ) then 1 else 0) :=
      mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun c _=>hb c) (by positivity)
    _ = ‖g‖^2*∑ i : OrientedAxis dfix,(1/6:ℝ)^n * ∑ c : Fin n→Choice,
        (if ∀ j : Axis,j≠i.1→|(∑ k,spatialJump (c k) j : ℤ)|≤(K:ℤ) then 1 else 0) := by
      rw [← Finset.mul_sum,Finset.sum_comm,Finset.mul_sum]
      simp_rw [← Finset.mul_sum]
      rw [mul_left_comm,Finset.sum_comm,Finset.mul_sum]
    _ ≤ ‖g‖^2*∑ _i : OrientedAxis dfix,6*((2:ℝ)*K+1)^2/((n:ℝ)+1) := by
      gcongr with i
      exact symmetricTransverseStrip_le i.1 n K
    _ ≤ _ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      have hcard : (Fintype.card (OrientedAxis dfix):ℝ)≤3 := by
        exact_mod_cast (Fintype.card_subtype_le (fun i : Axis=>(i:ℕ)<dfix))
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      calc
        _ ≤ 3*(6*((2:ℝ)*K+1)^2/((n:ℝ)+1)) := by gcongr; simpa using hcard
        _ = _ := by ring

/-- The resolvent bound for the term centered conditionally on the shift.
The radius K may be any integer containing the transverse dependence range. -/
theorem inner_shiftedEnvResolvent_finiteLine_centered_le (D : ℝ) (K : ℕ) (hK : 4*D≤K)
    (f : ShiftedEnvironment dfix R→ℝ)
    (hf : Measurable[finiteLineSigma dfix R D] f)
    (h₂ : MemLp f 2 (shiftedEnvironmentLaw R dfix))
    (hc : ∀ θ,∫ ω,f (ω,θ) ∂environmentLaw dfix=0) {lam : ℝ} (hlam : 0<lam) :
    ⟪h₂.toLp f,shiftedEnvResolvent hlam (h₂.toLp f)⟫ ≤
      (lam+3)⁻¹*‖h₂.toLp f‖^2*((18:ℝ)*(2*K+1)^2)*
        (1+Real.log (1+3/(lam*((18:ℝ)*(2*K+1)^2)))) := by
  let g := h₂.toLp f
  let P : ShiftedEnvL2 dfix R →L[ℝ] ShiftedEnvL2 dfix R := shiftedSymmetricTransition
  let q : ℝ := 3/(lam+3)
  let N : ℕ := 18*(2*K+1)^2
  let : NeZero N := ⟨by dsimp [N]; positivity⟩
  have hNR : (N:ℝ)=18*(2*(K:ℝ)+1)^2 := by dsimp [N]; push_cast; ring
  have hN : 0<(N:ℝ) := by exact_mod_cast NeZero.pos N
  have hq0 : 0<q := by dsimp [q]; positivity
  have hq1 : q<1 := by dsimp [q]; apply (div_lt_one (by positivity)).mpr; linarith
  have hT : ‖q • P‖<1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hq0]
    exact (mul_le_of_le_one_right hq0.le norm_shiftedSymmetricTransition_le).trans_lt hq1
  have hs := (summable_geometric_of_norm_lt_one hT).mapL (ContinuousLinearMap.apply ℝ (ShiftedEnvL2 dfix R) g)
  have hs' : Summable (fun n : ℕ=>q^n • (P^n) g) := by
    simpa [smul_pow] using hs
  have hinner : Summable (fun n : ℕ=>q^n * ⟪g,(P^n) g⟫) := by
    simpa only [innerSL_apply_apply,real_inner_smul_right] using hs'.mapL (innerSL ℝ g)
  have hmaj : Summable (fun n : ℕ=>q^n*min 1 ((N:ℝ)/(n+1))) :=
    (summable_geometric_of_lt_one hq0.le hq1).of_nonneg_of_le
      (fun n=>mul_nonneg (pow_nonneg hq0.le _) (le_min (by norm_num) (by positivity)))
      (fun n=>mul_le_of_le_one_right (pow_nonneg hq0.le _) (min_le_left _ _))
  have hi (n : ℕ) : q^n*⟪g,(P^n) g⟫≤‖g‖^2*(q^n*min 1 ((N:ℝ)/(n+1))) := by
    rw [hNR,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (inner_shiftedSymmetricTransition_pow_le D K hK f hf h₂ hc n)
      (pow_nonneg hq0.le _)
  have htsum := hinner.tsum_le_tsum hi (hmaj.mul_left (‖g‖^2))
  change ⟪g,shiftedEnvResolvent hlam g⟫≤_
  rw [shiftedEnvResolvent_eq_geometric,real_inner_smul_right]
  have he : ⟪g,∑' n : ℕ,q^n • (P^n) g⟫=∑' n : ℕ,q^n * ⟪g,(P^n) g⟫ := by
    simpa only [innerSL_apply_apply,real_inner_smul_right] using (innerSL ℝ g).map_tsum hs'
  change (lam+3)⁻¹*⟪g,∑' n : ℕ,q^n • (P^n) g⟫≤_
  rw [he]
  rw [tsum_mul_left] at htsum
  have hlog := tsum_geometric_min_inv_le N hq0 hq1
  have hq : q⁻¹-1=lam/3 := by dsimp [q]; field_simp; ring
  rw [hq,hNR] at hlog
  have hden : (1:ℝ)/(18*(2*(K:ℝ)+1)^2*(lam/3))=3/(lam*(18*(2*(K:ℝ)+1)^2)) := by
    field_simp
  rw [hden] at hlog
  calc
    _ ≤ (lam+3)⁻¹*(‖g‖^2*∑' n : ℕ,q^n*min 1 ((N:ℝ)/(n+1))) :=
      mul_le_mul_of_nonneg_left htsum (by positivity)
    _ ≤ (lam+3)⁻¹*(‖g‖^2*(18*(2*(K:ℝ)+1)^2*
          (1+Real.log (1+3/(lam*(18*(2*(K:ℝ)+1)^2)))))) := by
      rw [hNR]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog (sq_nonneg _)) (by positivity)
    _ = _ := by ring

/-- The D² logarithmic resolvent estimate of (finav) for its conditionally
centered term, with a uniform constant. -/
theorem inner_shiftedEnvResolvent_centered_le (D : ℝ) (hD : 1≤D)
    (f : ShiftedEnvironment dfix R→ℝ)
    (hf : Measurable[finiteLineSigma dfix R D] f)
    (h₂ : MemLp f 2 (shiftedEnvironmentLaw R dfix))
    (hc : ∀ θ,∫ ω,f (ω,θ) ∂environmentLaw dfix=0) {lam : ℝ} (hlam : 0<lam) :
    ⟪h₂.toLp f,shiftedEnvResolvent hlam (h₂.toLp f)⟫≤
      726*D^2*(1+Real.log (1+1/(lam*D^2)))*‖h₂.toLp f‖^2 := by
  let K := ⌈4*D⌉₊
  have hK : 4*D≤(K:ℝ) := Nat.le_ceil _
  have hK' : (K:ℝ)<4*D+1 := Nat.ceil_lt_add_one (by linarith)
  have hpos : 0<D := by linarith
  have hK0 : 0≤(K:ℝ) := Nat.cast_nonneg _
  let B := (18:ℝ)*(2*K+1)^2
  have hB0 : 0<B := by dsimp [B]; positivity
  have hB1 : 3*D^2≤B := by dsimp [B]; nlinarith [sq_nonneg (2*(K:ℝ)+1-D),mul_nonneg (show 0≤2*(K:ℝ)+1-D by linarith) (show 0≤D by linarith)]
  have hB2 : B≤2178*D^2 := by
    dsimp [B]
    have h : 2*(K:ℝ)+1≤11*D := by linarith
    nlinarith [sq_le_sq₀ (by positivity : 0≤2*(K:ℝ)+1) (by positivity : 0≤11*D) |>.mpr h]
  have hlog : Real.log (1+3/(lam*B))≤Real.log (1+1/(lam*D^2)) := by
    apply Real.log_le_log (by positivity)
    apply add_le_add_right
    apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    nlinarith [mul_le_mul_of_nonneg_right hB1 hlam.le]
  have hcst : (lam+3)⁻¹≤1/3 := by
    rw [one_div]
    exact inv_anti₀ (by norm_num) (by linarith)
  refine (inner_shiftedEnvResolvent_finiteLine_centered_le D K hK f hf h₂ hc hlam).trans ?_
  change (lam+3)⁻¹*‖h₂.toLp f‖^2*B*(1+Real.log (1+3/(lam*B)))≤_
  have hx : 0≤Real.log (1+3/(lam*B)) := Real.log_nonneg (by linarith [show 0≤3/(lam*B) by positivity])
  have hy : 0≤Real.log (1+1/(lam*D^2)) := Real.log_nonneg (by linarith [show 0≤1/(lam*D^2) by positivity])
  calc
    _ ≤ (1/3:ℝ)*‖h₂.toLp f‖^2*(2178*D^2)*(1+Real.log (1+1/(lam*D^2))) := by gcongr
    _ = _ := by ring

/-- Maximal inequality (finav) for its term centered at the initial shift. -/
theorem lintegral_shifted_finiteLine_centered_max_le (D : ℝ) (hD : 1≤D)
    (f : ShiftedEnvironment dfix R→ℝ)
    (hf : Measurable[finiteLineSigma dfix R D] f)
    (h₂ : MemLp f 2 (shiftedEnvironmentLaw R dfix))
    (hc : ∀ θ,∫ ω,f (ω,θ) ∂environmentLaw dfix=0) (S : ℝ≥0) (hS : 0<S) :
    (∫⁻ q : ShiftedWalkSpace dfix R,
      occupationRunningSquare (fun x => f (shiftedTranslate x (q.1.1,q.2))) S q.1.2 ∂shiftedAnnealedLaw dfix R) ≤
      ENNReal.ofReal (52272*(S:ℝ)*D^2*(1+Real.log (1+(S:ℝ)/D^2))*‖h₂.toLp f‖^2) := by
  have hp : (0:ℝ)<S := hS
  rw [← lintegral_congr_ae (ae_shifted_occupationRunningSquare_congr h₂.coeFn_toLp S)]
  refine (lintegral_shifted_occupationRunningSquare_resolvent_le (h₂.toLp f) S hS).trans ?_
  apply ENNReal.ofReal_le_ofReal
  have h := inner_shiftedEnvResolvent_centered_le D hD f hf h₂ hc (inv_pos.2 hp)
  have he : (1:ℝ)/((S:ℝ)⁻¹*D^2)=(S:ℝ)/D^2 := by field_simp
  rw [he] at h
  calc
    _ ≤ 72*(S:ℝ)*(726*D^2*(1+Real.log (1+(S:ℝ)/D^2))*‖h₂.toLp f‖^2) :=
      mul_le_mul_of_nonneg_left h (by positivity)
    _ = _ := by ring

end OrientedLines
