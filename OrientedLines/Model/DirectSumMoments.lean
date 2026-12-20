module

public import OrientedLines.Model.RestrictionStability
public import OrientedLines.Analysis.DirectSumResponse

/-! # Moment bounds for direct sums of actual cell responses -/

@[expose] public section

namespace OrientedLines
open MeasureTheory Finset OrientedLines.Analysis
open scoped ENNReal RealInnerProductSpace
variable {Ω J : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ] [Fintype J]
variable {H : J → Type*} [∀ j, NormedAddCommGroup (H j)] [∀ j, InnerProductSpace ℝ (H j)]

/-- Minkowski applied to the sum of squared component norms. -/
theorem lpNorm_directSum_norm_sq_le (Y : Ω → ResponseDirectSum H) {k : ℕ} (hk : 0<k)
    (hY : ∀ j, MemLp (fun ω => ‖Y ω j‖) (↑(2*k) : ℝ≥0∞) μ) :
    MemLp (fun ω => ‖Y ω‖) (↑(2*k) : ℝ≥0∞) μ ∧
    (lpNorm (fun ω => ‖Y ω‖) (↑(2*k) : ℝ≥0∞) μ)^2 ≤
      ∑ j, (lpNorm (fun ω => ‖Y ω j‖) (↑(2*k) : ℝ≥0∞) μ)^2 := by
  classical
  let E := fun ω => ∑ j, ‖Y ω j‖^2
  have he (ω : Ω) : E ω=‖Y ω‖^2 := (norm_sq_responseDirectSum H (Y ω)).symm
  have h₁ (j : J) := lpNorm_sq_eq_double hk (hY j)
  have hE : MemLp E (↑k : ℝ≥0∞) μ := memLp_finsetSum _ fun j _ => (h₁ j).1
  have h := hE.norm_rpow_div (2:ℝ≥0∞)⁻¹
  have hcast : (k:ℝ≥0∞)/2⁻¹=((2*k:ℕ):ℝ≥0∞) := by rw [div_eq_mul_inv,inv_inv,Nat.cast_mul,Nat.cast_ofNat,mul_comm]
  rw [hcast] at h
  have hY' : MemLp (fun ω => ‖Y ω‖) (↑(2*k) : ℝ≥0∞) μ := by
    convert h using 1
    funext ω
    change ‖Y ω‖=‖E ω‖ ^ ((2:ℝ≥0∞)⁻¹).toReal
    rw [Real.norm_eq_abs,he,abs_of_nonneg (sq_nonneg _),ENNReal.toReal_inv,ENNReal.toReal_ofNat,
      show (2:ℝ)⁻¹=1/2 by norm_num,← Real.sqrt_eq_rpow,Real.sqrt_sq (norm_nonneg _)]
  refine ⟨hY',?_⟩
  rw [← (lpNorm_sq_eq_double hk hY').2,show (fun ω => ‖Y ω‖^2) = E from funext fun ω => (he ω).symm]
  have hbound := lpNorm_sum_le (s := (Finset.univ : Finset J)) (f := fun j ω => ‖Y ω j‖^2)
    (fun j _ => (h₁ j).1) (by exact_mod_cast (show 1≤k by omega))
  have heq : (∑ j, fun ω => ‖Y ω j‖^2) = E := by funext ω; simp [E, Finset.sum_apply]
  rw [heq] at hbound
  simpa only [(h₁ _).2] using hbound

/-- A uniform weighted bound for the direct sum, independent of the number of components. -/
theorem lpNorm_directSum_le_of_component_bounds (Y : Ω → ResponseDirectSum H) {k : ℕ} (hk : 0<k)
    (hY : ∀ j, MemLp (fun ω => ‖Y ω j‖) (↑(2*k) : ℝ≥0∞) μ)
    (c2 : J → ℝ) (hc : ∑ j, c2 j≤1) (B : ℝ) (hB : 0≤B)
    (hb : ∀ j, (lpNorm (fun ω => ‖Y ω j‖) (↑(2*k) : ℝ≥0∞) μ)^2≤B^2*c2 j) :
    MemLp (fun ω => ‖Y ω‖) (↑(2*k) : ℝ≥0∞) μ ∧
    lpNorm (fun ω => ‖Y ω‖) (↑(2*k) : ℝ≥0∞) μ≤B := by
  classical
  obtain ⟨hm,hn⟩ := lpNorm_directSum_norm_sq_le Y hk hY
  refine ⟨hm,(sq_le_sq₀ lpNorm_nonneg hB).mp (hn.trans ?_)⟩
  calc
    _ ≤ ∑ j,B^2*c2 j := Finset.sum_le_sum fun j _ => hb j
    _ = B^2*(∑ j,c2 j) := by rw [Finset.mul_sum]
    _ ≤ B^2 := by simpa using mul_le_mul_of_nonneg_left hc (sq_nonneg B)

end OrientedLines

namespace OrientedLines
open MeasureTheory Finset OrientedLines.Analysis Discrete
open scoped ENNReal RealInnerProductSpace
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
set_option maxHeartbeats 2000000 in
/-- For the actual cutoff stream, both minimizing-field norms and the
restriction error are controlled uniformly over all normalized direct sums. -/
theorem exists_cutoff_directSum_moment_bounds (C₀ : ℝ) (hC₀ : 0<C₀) :
    ∃ A B : ℝ, 0<A ∧ 0<B ∧ ∀ {J : Type*} [Fintype J] {dfix : ℕ} (hd : dfix=2 ∨ dfix=3)
      (U : Box 3) (R : ℕ) (hR : 2≤R) (hsize : ∀ j,U.size j=R) (hn : U.plaquettes.Nonempty)
      (S ν D : ℝ) (hν : 1≤ν) (hS : ν≤S) (hD : 4*R≤D)
      (hRange : if dfix=2 then 1+Real.log (R:ℝ)≤C₀*Real.sqrt ν*S^(3/2:ℝ)
        else 1+Real.log (R:ℝ)≤C₀*S^2)
      (hr : 0<1/(R:ℝ)) (k : ℕ) (hk : 1≤k) (p q : J → Axis→ℝ)
      (hc : ∑ j, ((∑ i,p j i^2)+(∑ i,q j i^2))≤1),
      let a := fun j : Axis => if j.val<dfix then S else ν
      let K := fun i : OrientedAxis dfix => ballComplCutoff (T:=2*Real.pi)
        (σ:=fun j : {j : Axis // j≠i.1} => a j.val)
        (fun j => by change 0 < (if j.val.val<dfix then S else ν); split <;> linarith) hr
      let m : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
      let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m i j)))
      let κ' := fun (ω : Environment dfix) x i j => lineField dfix
        (streamLineCoeffs m x i j-omittedLineCoeffs (retainedLines U D) (streamLineCoeffs m x i j)) ω
      let P : J → Datum 3 := fun j => (fun i => p j i/Real.sqrt (a i),fun i => Real.sqrt (a i)*q j i)
      let Y := fun ω => WithLp.toLp 2 (fun j => transformedMinimizer (U.responseVariations ν) (U.responseBase ν (P j))
        (1+U.responseCoefficient ν (κ ω)))
      let Y' := fun ω => WithLp.toLp 2 (fun j => transformedMinimizer (U.responseVariations ν) (U.responseBase ν (P j))
        (1+U.responseCoefficient ν (κ' ω)))
      MemLp (fun ω => ‖Y ω‖) (↑(2*k) : ℝ≥0∞) (environmentLaw dfix) ∧
      MemLp (fun ω => ‖Y' ω‖) (↑(2*k) : ℝ≥0∞) (environmentLaw dfix) ∧
      MemLp (fun ω => ‖Y' ω-Y ω‖) (↑(2*k) : ℝ≥0∞) (environmentLaw dfix) ∧
      lpNorm (fun ω => ‖Y ω‖) (↑(2*k) : ℝ≥0∞) (environmentLaw dfix)≤B*S*k ∧
      lpNorm (fun ω => ‖Y' ω‖) (↑(2*k) : ℝ≥0∞) (environmentLaw dfix)≤B*S*k ∧
      lpNorm (fun ω => ‖Y' ω-Y ω‖) (↑(2*k) : ℝ≥0∞) (environmentLaw dfix)≤
        A*S^7*(k:ℝ)^3*Real.sqrt ((R:ℝ)/D) := by
  classical
  obtain ⟨A,hA,hstab⟩ := exists_lpNorm_cutoff_minimizer_restriction_scaled_le C₀ hC₀
  let C₂ := 2+2304*(Real.exp 2)^2*(2*Real.pi*(5*C₀))
  let B := Real.sqrt C₂
  have hC₂ : 0<C₂ := by dsimp [C₂]; positivity
  have hB : 0<B := Real.sqrt_pos.2 hC₂
  refine ⟨8*A,B,by positivity,hB,?_⟩
  intro J inst dfix hd U R hR hsize hn S ν D hν hS hD hRange hr k hk p q hc
  dsimp only
  let a := fun j : Axis => if j.val<dfix then S else ν
  let K := fun i : OrientedAxis dfix => ballComplCutoff (T:=2*Real.pi)
    (σ:=fun j : {j : Axis // j≠i.1} => a j.val)
    (fun j => by change 0 < (if j.val.val<dfix then S else ν); split <;> linarith) hr
  let m : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
  let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (m i j)))
  let κ' := fun (ω : Environment dfix) x i j => lineField dfix
    (streamLineCoeffs m x i j-omittedLineCoeffs (retainedLines U D) (streamLineCoeffs m x i j)) ω
  let P : J → Datum 3 := fun j => (fun i => p j i/Real.sqrt (a i),fun i => Real.sqrt (a i)*q j i)
  let Y := fun ω => WithLp.toLp 2 (fun j => transformedMinimizer (U.responseVariations ν) (U.responseBase ν (P j))
        (1+U.responseCoefficient ν (κ ω)))
  let Y' := fun ω => WithLp.toLp 2 (fun j => transformedMinimizer (U.responseVariations ν) (U.responseBase ν (P j))
        (1+U.responseCoefficient ν (κ' ω)))
  let c2 := fun j : J => ((∑ i,p j i^2)+(∑ i,q j i^2))
  have hc2 (j : J) : 0≤c2 j := by dsimp [c2]; positivity
  have hSz j : 0<U.size j := by rw [hsize]; omega
  have hU : 0<U.volume := U.volume_pos_iff.mpr hSz
  have hν0 : 0<ν := by linarith
  have hS1 : 1≤S := hν.trans hS
  have hS0 : 0<S := by linarith
  have hR0 : 0<(R:ℝ) := by exact_mod_cast (show 0<R by omega)
  have hR1 : (1:ℝ)≤R := by exact_mod_cast (show 1≤R by omega)
  have hD0 : 0<D := by linarith
  have hr1 : 1/(R:ℝ)≤1 := (div_le_one hR0).2 hR1
  have hcut := log_cutoff_range hν hS hR1 hC₀.le hRange
  have hE (j : J) := lpNorm_stationary_cutoff_normalized_coarseForm_le U hSz hd hν hS
    (show 0≤5*C₀ by positivity) hr hr1 hcut k hk (p j) (q j)
  have hE' (j : J) := lpNorm_cutoff_normalized_coarseForm_le U hSz hd hν hS
    (show 0≤5*C₀ by positivity) hr hr1 hcut (retainedLines U D) k hk (p j) (q j)
  have hYc (j : J) := U.lpNorm_responseMinimizer_norm_eq hU hν0 (P j) (show 0<k from hk) (hE j).1
  have hYc' (j : J) := U.lpNorm_responseMinimizer_norm_eq hU hν0 (P j) (show 0<k from hk) (hE' j).1

  have h3 (j : J) := hstab hd U R hR hsize hn S ν D hν hS hD hRange hr (2*k) (by omega) (p j) (q j)
  let L := B*S*k
  let L' := 8*A*S^7*(k:ℝ)^3*Real.sqrt ((R:ℝ)/D)
  have hL : 0≤L := by dsimp [L]; positivity
  have hL' : 0≤L' := by dsimp [L']; positivity
  have hsum (j : J) : C₂*(k:ℝ)*S*c2 j≤L^2*c2 j := by
    dsimp [L,B]
    rw [mul_pow,mul_pow,Real.sq_sqrt hC₂.le]
    have hk₁ : (1:ℝ)≤k := by exact_mod_cast hk
    have hk₂ : (k:ℝ)≤(k:ℝ)^2 := by nlinarith only [hk₁]
    have hS₂ : S≤S^2 := by nlinarith only [hS1]
    calc
      _ ≤ C₂*(k:ℝ)^2*S^2*c2 j :=
        mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hk₂ hC₂.le) hS₂ hS0.le (by positivity)) (hc2 j)
      _ = _ := by ring
  have h1 := lpNorm_directSum_le_of_component_bounds Y (show 0<k from hk) (fun j => (hYc j).1)
    c2 hc L hL (fun j => (hYc j).2.le.trans ((hE j).2.trans (hsum j)))
  have h2 := lpNorm_directSum_le_of_component_bounds Y' (show 0<k from hk) (fun j => (hYc' j).1)
    c2 hc L hL (fun j => (hYc' j).2.le.trans ((hE' j).2.trans (hsum j)))
  have hb (j : J) : lpNorm (fun ω => ‖Y' ω j-Y ω j‖) (↑(2*k) : ℝ≥0∞) (environmentLaw dfix)≤L'*Real.sqrt (c2 j) := by
    refine (h3 j).2.trans_eq ?_
    dsimp [L',c2]
    push_cast
    ring
  have h4 := lpNorm_directSum_le_of_component_bounds (fun ω => Y' ω-Y ω) (show 0<k from hk)
    (fun j => (h3 j).1) c2 hc L' hL' (fun j =>
    (pow_le_pow_left₀ lpNorm_nonneg (hb j) 2).trans_eq (by rw [mul_pow,Real.sq_sqrt (hc2 j)]))
  exact ⟨h1.1,h2.1,h4.1,h1.2,h2.2,h4.2⟩

end OrientedLines
