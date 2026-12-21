module

public import OrientedLines.Model.StreamBandVariance
public import OrientedLines.Model.StreamCoefficients
public import OrientedLines.Discrete.CorrectorMaximum

/-! # The low-frequency event for the minimizing potentials -/

@[expose] public section
open MeasureTheory Filter Finset
open scoped ENNReal NNReal Topology
namespace OrientedLines
open Analysis Discrete
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

private theorem card_interior_cube_le (U : Box 3) (R : ℕ) (hR : 0<R)
    (hs : ∀ i, U.size i = R) : U.interior.card ≤ 8*R^3 := by
  have hv : U.vertices.card = ∏ j : Axis, (U.size j+1) := by
    rw [Box.vertices,Fintype.card_piFinset]
    apply Finset.prod_congr rfl
    intro j _
    rw [Int.card_Icc]
    omega
  refine (Finset.card_le_card U.interior_subset_vertices).trans ?_
  rw [hv]
  simp only [hs,Finset.prod_const,Finset.card_univ,Fintype.card_fin,Axis]
  calc (R+1)^3 ≤ (2*R)^3 := Nat.pow_le_pow_left (by omega) _
    _ = _ := by ring

private theorem card_orientedAxis_le (dfix : ℕ) : Fintype.card (OrientedAxis dfix) ≤ 3 := by
  have h := Fintype.card_le_of_injective (fun i : OrientedAxis dfix => i.val) Subtype.val_injective
  simpa [Axis] using h

/-- The drift is uniformly within the small perturbation of the rate-one
interval, except on an event of exponentially small probability. -/
theorem dyadic_corrector_bad_event {dfix : ℕ} (U : Box 3) (l : ℕ) (hs : ∀ i, U.size i = 2^l)
    (S : ℝ) (hS : 0<S) :
    let σ := lineStreamDiagonal dfix S 1
    let K := fun i => ballComplCutoff (T:=2*Real.pi) (lineStreamDiagonal_pos hS (by norm_num) i)
      (show 0<(2:ℝ)⁻¹^l by positivity)
    let A := {ω : Environment dfix | ∃ x ∈ U.interior, ∃ i : Axis,
      1/2+(Real.sqrt ((2:ℝ)^l))⁻¹/2 < |cutoffFineDrift σ K i (translate x ω)|}
    MeasurableSet A ∧ (environmentLaw dfix).real A ≤ 48*((2:ℝ)^l)^3*Real.exp (-2*Real.pi*(2:ℝ)^l) := by
  dsimp only
  let R : ℝ := (2:ℝ)^l
  let σ := lineStreamDiagonal dfix S 1
  have hσ := lineStreamDiagonal_pos (dfix:=dfix) hS (by norm_num : (0:ℝ)<1)
  have hR : 0<R := by dsimp [R]; positivity
  have hR1 : 1≤R := one_le_pow₀ (by norm_num)
  let K := fun i => ballComplCutoff (T:=2*Real.pi) (hσ i) (show 0<(2:ℝ)⁻¹^l by positivity)
  let t := (Real.sqrt R)⁻¹
  have ht : 0≤t := by dsimp [t]; positivity
  constructor
  · have he : {ω : Environment dfix | ∃ x ∈ U.interior, ∃ i : Axis,
        1/2+t/2 < |cutoffFineDrift σ K i (translate x ω)|} =
        ⋃ x ∈ U.interior, ⋃ i : Axis, {ω | 1/2+t/2 < |cutoffFineDrift σ K i (translate x ω)|} := by
      ext ω
      simp only [Set.mem_ofPred_eq,Set.mem_iUnion]
      constructor
      · rintro ⟨x,hx,i,hi⟩; exact ⟨x,hx,i,hi⟩
      · rintro ⟨x,hx,i,hi⟩; exact ⟨x,hx,i,hi⟩
    change MeasurableSet {ω : Environment dfix | ∃ x ∈ U.interior, ∃ i : Axis,
        1/2+t/2 < |cutoffFineDrift σ K i (translate x ω)|}
    rw [he]
    exact MeasurableSet.iUnion fun x => MeasurableSet.iUnion fun _ =>
      MeasurableSet.iUnion fun i => measurableSet_lt measurable_const
        ((measurable_cutoffFineDrift σ K i).comp (measurable_translate x)).abs
  · let a := ((2:ℝ)⁻¹^l)^2
    have ha : 0<a := by dsimp [a]; positivity
    have ha1 : a≤1 := by
      change ((2:ℝ)⁻¹^l)^2 ≤ 1
      exact pow_le_one₀ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
    have h := cutoffFineDrift_bad_event_threshold U σ hσ ha ha1 t ht
    have hsqrt : Real.sqrt a = (2:ℝ)⁻¹^l := Real.sqrt_sq (by positivity)
    have he : -2*Real.pi*t^2/a = -2*Real.pi*R := by
      have haeq : a = (R⁻¹)^2 := by dsimp [a,R]; rw [inv_pow]
      dsimp [t]
      rw [haeq,inv_pow,Real.sq_sqrt hR.le]
      change -2*Real.pi*R⁻¹/(R⁻¹)^2 = _
      field_simp [hR.ne']
    rw [he] at h
    have hc : (U.interior.card:ℝ) ≤ 8*R^3 := by
      dsimp [R]
      exact_mod_cast card_interior_cube_le U (2^l) (by positivity) hs
    have hd : (Fintype.card (OrientedAxis dfix):ℝ)≤3 := by exact_mod_cast card_orientedAxis_le dfix
    have hsK : (fun i => ballComplCutoff (T:=2*Real.pi) (hσ i) (Real.sqrt_pos.2 ha)) = K := by
      funext i
      unfold K
      congr 1
    rw [hsK] at h
    refine h.trans ?_
    have hm := mul_le_mul hc hd (Nat.cast_nonneg _) (by positivity : 0≤8*R^3)
    calc
      _ ≤ (8*R^3*3)*(2*Real.exp (-2*Real.pi*R)) :=
        mul_le_mul_of_nonneg_right hm (by positivity)
      _ = _ := by ring

/-- The smallness required by the finite Moser iteration holds for all large dyadic cubes. -/
theorem eventually_corrector_moser_small :
    ∀ᶠ l : ℕ in atTop, 32768*(Real.log (8*((2:ℝ)^l)^3))^4 *
        (Real.sqrt ((2:ℝ)^l))⁻¹ ≤ 1 := by
  have hlim : Tendsto (fun R : ℝ => 32768*(Real.log (8*R^3))^4*(Real.sqrt R)⁻¹) atTop (𝓝 0) := by
    have hc : Tendsto (fun R : ℝ => (Real.log 8 / R^(1/8:ℝ)) + 3*(Real.log R/R^(1/8:ℝ))) atTop (𝓝 0) := by
      have h1 := (tendsto_const_nhds (x:=Real.log 8)).mul (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<1/8))
      have h2 := (isLittleO_log_rpow_atTop (by norm_num : (0:ℝ)<1/8)).tendsto_div_nhds_zero
      have h3 := (tendsto_const_nhds (x:=(3:ℝ))).mul h2
      have h1' : Tendsto (fun R : ℝ => Real.log 8 / R^(1/8:ℝ)) atTop (𝓝 0) := by
        refine (by simpa only [mul_zero] using h1 : Tendsto _ _ _).congr' ?_
        filter_upwards [eventually_ge_atTop (0:ℝ)] with R hR
        simp only [Real.rpow_neg hR,div_eq_mul_inv]
      simpa only [mul_zero,add_zero] using h1'.add h3
    have hd := (tendsto_const_nhds (x:=(32768:ℝ))).mul (hc.pow 4)
    refine (by simpa only [zero_pow (by decide : 4≠0),mul_zero] using hd : Tendsto _ _ _).congr' ?_
    filter_upwards [eventually_gt_atTop (0:ℝ)] with R hR
    rw [Real.log_mul (by norm_num) (pow_ne_zero _ hR.ne'),Real.log_pow,Real.sqrt_eq_rpow]
    rw [show Real.log 8/R^(1/8:ℝ)+3*(Real.log R/R^(1/8:ℝ)) =
      (Real.log 8+3*Real.log R)/R^(1/8:ℝ) by ring,div_pow,← Real.rpow_natCast (R^(1/8:ℝ)) 4,← Real.rpow_mul hR.le]
    norm_num
    ring
  exact ((tendsto_order.1 (hlim.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)))).2
    1 zero_lt_one).mono fun _ h => h.le

/-- Exponential exceptional probabilities beat any required polynomial moment loss. -/
theorem eventually_corrector_bad_probability (n : ℕ) :
    ∀ᶠ l : ℕ in atTop, 48*((2:ℝ)^l)^3*Real.exp (-2*Real.pi*(2:ℝ)^l) ≤
      (((2:ℝ)^l)⁻¹)^n := by
  have ht := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (3+(n:ℝ)) (2*Real.pi) (by positivity)
  have h := (tendsto_order.1 (ht.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)))).2
    (1/48) (by norm_num)
  filter_upwards [h] with l hl
  let R : ℝ := (2:ℝ)^l
  have hR : 0<R := by dsimp [R]; positivity
  change R^(3+(n:ℝ))*Real.exp (-(2*Real.pi)*R) < 1/48 at hl
  rw [Real.rpow_add hR,Real.rpow_natCast,show (3:ℝ)=(3:ℕ) by norm_num,Real.rpow_natCast] at hl
  change 48*R^3*Real.exp (-2*Real.pi*R) ≤ (R⁻¹)^n
  rw [inv_pow,← one_div,le_div_iff₀ (pow_pos hR n)]
  rw [show -(2*Real.pi) = -2*Real.pi by ring] at hl
  nlinarith only [hl]

end OrientedLines
