module

public import OrientedLines.Model.LowDriftMax
public import OrientedLines.Model.StationaryRestriction
public import OrientedLines.Model.DyadicScaledEnergy

/-! # Low-frequency maximum at the canonical dyadic cutoff -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}


open scoped Topology

/-- A fixed polynomial in the canonical normalization divided by the dyadic
side length is eventually smaller than one. -/
theorem eventually_dyadic_power_div_le_one (hd : 0<dfix) (A : ℝ) (hA : 0≤A) (k : ℕ) :
    ∀ᶠ l : ℕ in atTop,
      A*(dyadicDiffusivity hd zero_lt_one l)^k/(2:ℝ)^l≤1 := by
  let T := fun l : ℕ=>1+Real.log ((2:ℝ)^l)
  let C := 1+6144*Real.pi
  have hC : 0≤C := by dsimp [C]; positivity
  have hT : Tendsto T atTop atTop := tendsto_const_nhds.add_atTop
    (Real.tendsto_log_atTop.comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)))
  have hlim := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (k:ℝ) 1 zero_lt_one).comp hT
  have hlim' := (tendsto_const_nhds (x:=A*C^k*Real.exp 1)).mul hlim
  rw [mul_zero] at hlim'
  filter_upwards [(tendsto_order.1 hlim').2 1 zero_lt_one] with l hl
  let S := dyadicDiffusivity hd zero_lt_one l
  let R := (2:ℝ)^l
  have hR : 0<R := by dsimp [R]; positivity
  have hT' : 1≤T l := by dsimp [T]; linarith [Real.log_nonneg (one_le_pow₀ (by norm_num : (1:ℝ)≤2) (n:=l))]
  have hS : 1≤S := dyadicDiffusivity_ge _ _ _
  have hbound : S≤C*T l := by
    have h := dyadicDiffusivity_initial_bound hd zero_lt_one l
    change S≤1+(6144*Real.pi)*T l/1 at h
    dsimp [C]; linarith only [h,hT']
  change A*C^k*Real.exp 1*((T l)^(k:ℝ)*Real.exp (-1*T l))<1 at hl
  rw [Real.rpow_natCast] at hl
  change A*S^k/R≤1
  refine le_trans ?_ hl.le
  calc
    _ ≤ A*(C*T l)^k/R := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hbound k) hA) hR.le
    _ = A*C^k*Real.exp 1*((T l)^k*Real.exp (-1*T l)) := by
      have he : Real.exp 1*Real.exp (-1*T l)=R⁻¹ := by
        rw [←Real.exp_add,show 1+ -1*T l = -Real.log R by dsimp [T,R]; ring,Real.exp_neg,Real.exp_log hR]
      rw [mul_pow,div_eq_mul_inv,←he]
      ring

/-- The actual low-frequency drift has uniformly bounded moments and its
squared cell maximum has joint expectation at most a constant times
the trace defect plus the reciprocal effective coefficient. -/
theorem eventually_dyadic_low_drift_max (hd : dfix=2∨dfix=3) :
    ∀ᶠ l : ℕ in atTop,
      let U := dyadicBox l
      let R := (2:ℝ)^l
      let S := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let σ := lineStreamDiagonal dfix S 1
      let K := fun i=>ballComplCutoff (T:=2*Real.pi)
        (lineStreamDiagonal_pos (dyadicDiffusivity_pos _ _ _) zero_lt_one i) (inv_pos.mpr (show 0<R by positivity))
      let m := dyadicMultipliers dfix (dyadicDiffusivity_pos (show 0<dfix by omega) zero_lt_one l) zero_lt_one l
      let Δ := fun ω=>U.edgeInner (fun _ _=>1) (U.localDefectDensity (dyadicBox_pos l)
        (multiplierPlaquette m ω) (lineWeights dfix S 1))
      let δ := dyadicDefect (show 0<dfix by omega) zero_lt_one l
      let M := cellScaledLowDriftMax U R σ K
      MemLp Δ 2 (environmentLaw dfix) ∧
      (∀ k : ℝ,1≤k→MemLp M (ENNReal.ofReal k) (environmentLaw dfix) ∧
        lpNorm M (ENNReal.ofReal k) (environmentLaw dfix)≤3*Real.exp 2*Real.sqrt (2*k)*Real.exp 3) ∧
      (∫ ω,Δ ω*M ω^2 ∂environmentLaw dfix)≤9*(Real.exp 3)^2*(δ+S⁻¹) := by
  let hd₀ : 0<dfix := by omega
  let A : ℝ := 6*(100000000*(4:ℝ)^2*4^4)^1200
  obtain ⟨C,hC,hRange⟩ := exists_corrector_scale_range hd
  have hbig := tendsto_atTop.1 (tendsto_dyadicDiffusivity_atTop hd) (Real.pi*(C+Real.log 5)/8)
  filter_upwards [hRange,hbig,eventually_dyadic_power_div_le_one hd₀ A (by dsimp [A]; positivity) 19201]
    with l hr hlarge habs
  dsimp only
  let U := dyadicBox l
  let R := (2:ℝ)^l
  let S := dyadicDiffusivity hd₀ zero_lt_one l
  have hS : 1≤S := dyadicDiffusivity_ge _ _ _
  have hS0 : 0<S := zero_lt_one.trans_le hS
  have hR : 1≤R := one_le_pow₀ (by norm_num)
  let σ := lineStreamDiagonal dfix S 1
  let hσ := lineStreamDiagonal_pos (dfix:=dfix) hS0 zero_lt_one
  let K := fun i=>ballComplCutoff (T:=2*Real.pi) (hσ i) (inv_pos.mpr (zero_lt_one.trans_le hR))
  let m := dyadicMultipliers dfix hS0 zero_lt_one l
  let Δ := fun ω=>U.edgeInner (fun _ _=>1) (U.localDefectDensity (dyadicBox_pos l)
    (multiplierPlaquette m ω) (lineWeights dfix S 1))
  let δ := dyadicDefect hd₀ zero_lt_one l
  let s := lineWeights dfix S 1
  have hs : ∀ i,0<s i := lineWeights_pos _ hS0 zero_lt_one
  have hsize : ∀ i,0<U.size i := fun _=>by dsimp [U,dyadicBox,Box.originCube]; positivity
  have hsR : ∀ i,(U.size i:ℝ)≤R := fun _=>by simp [U,R,dyadicBox,Box.originCube]
  have hmeq : m=lineCutoffMultipliers σ hσ (inv_pos.mpr (zero_lt_one.trans_le hR)) :=
    dyadicMultipliers_eq_cutoff dfix hS0 zero_lt_one l
  have hlog : Real.log R≤C*S^2 := by
    change (if dfix=2 then 1+Real.log R≤C*S^(3/2:ℝ) else 1+Real.log R≤C*S^2) at hr
    split at hr
    · have hh : S^(3/2:ℝ)≤S^2 := by rw [←Real.rpow_two]; exact Real.rpow_le_rpow_of_exponent_le hS (by norm_num)
      linarith only [hr,mul_le_mul_of_nonneg_left hh hC.le]
    · linarith
  have hσ1 : ∀ i j,1≤σ i j := fun i j=>by dsimp [σ,lineStreamDiagonal]; split <;> linarith
  have hσS : ∀ i j,σ i j≤S := fun i j=>by dsimp [σ,lineStreamDiagonal]; split <;> linarith
  have hm : ∀ i j,‖m i j‖^2≤S^4 := by
    rw [hmeq]
    exact cutoff_multipliers_sq_le_power σ hσ1 hσS hS hR hC.le hlog hlarge
  have hp (i : Axis) : (Real.sqrt (s i))⁻¹≤S ∧ Real.sqrt (s i)≤S := by
    have h1 : 1≤s i := by dsimp [s,lineWeights]; split <;> linarith
    have h2 : s i≤S := by dsimp [s,lineWeights]; split <;> linarith
    refine ⟨(inv_le_one_of_one_le₀ (Real.one_le_sqrt.mpr h1)).trans hS,?_⟩
    rw [← Real.sqrt_sq hS0.le]
    exact Real.sqrt_le_sqrt (h2.trans (by nlinarith only [hS,sq_nonneg (S-1)]))
  have hT : 1≤4*S^4 := by nlinarith [one_le_pow₀ hS (n:=4)]
  have hMS : 4*S^2≤4*S^4 := by gcongr <;> norm_num
  have hPS : S≤4*S^4 := by
    nlinarith only [le_self_pow₀ hS (by decide : (4:ℕ)≠0),one_le_pow₀ hS (n:=4)]
  have hcan := dyadic_canonical hd₀ zero_lt_one l hS0
  have hΔ0 (ω : Environment dfix) : 0≤Δ ω := by
    dsimp [Δ,Box.edgeInner]
    exact div_nonneg (sum_nonneg fun p _=>mul_nonneg (mul_nonneg (U.edgeWeight_pos p.1 p.2).le zero_le_one)
      (U.localDefectDensity_nonneg (dyadicBox_pos l) (multiplierPlaquette m ω) s p.1 p.2)) (by positivity)
  have hδ : 0≤δ := dyadicDefect_nonneg hd₀ zero_lt_one l
  have herr : 6*(1/R)*(100000000*(4:ℝ)^2*(4*S^4)^4)^1200≤S⁻¹ := by
    have he : 6*(1/R)*(100000000*(4:ℝ)^2*(4*S^4)^4)^1200=A*S^19200/R := by
      rw [show (4*S^4)^4=4^4*S^16 by rw [mul_pow,←pow_mul]]
      rw [show 100000000*(4:ℝ)^2*(4^4*S^16)=(100000000*4^2*4^4)*S^16 by ring,
        mul_pow,←pow_mul,show (16:ℕ)*1200=19200 by decide]
      dsimp [A]; ring
    rw [he,←one_div,le_div_iff₀ hS0]
    change A*S^19201/R≤1 at habs
    rw [pow_succ] at habs
    calc
      _ = A*(S^19200*S)/R := by ring
      _ ≤ 1 := habs
  have hform (a : lp (fun _ : LineIndex dfix=>ℝ) 2) (ha : ‖a‖^2≤1)
      (hb : ∀ b,|a b|≤1/R) (hc : ∀ x i j,⟪a,streamLineCoeffs m x i j⟫=0) :=
    abs_joint_line_defect_square (lineEnumeration hd₀) m U hsize (dyadicBox_pos l)
      (V:=S^4) (M:=4*S^2) (P₀:=S) (by positivity) hm
      (by nlinarith [one_le_pow₀ hS (n:=2)]) (by ring_nf; exact le_rfl)
      hS0.le s hs hp hcan a ha (by positivity : 0≤1/R) hb hc hT hMS hPS
      (by nlinarith [one_le_pow₀ hS (n:=4)])
  have hΔm : MemLp Δ 2 (environmentLaw dfix) := (hform 0 (by simp)
    (fun _=>by simp; positivity) (fun _ _ _=>by simp)).1
  refine ⟨hΔm,?_⟩
  apply low_drift_max_moments (nonempty_equiv_of_countable.some : ℕ ≃ ℕ×ℕ×ℕ) U hR hsR σ hσ Δ hΔ0 hΔm (B:=δ+S⁻¹) (by positivity)
  intro a ha hb hc
  rw [←hmeq] at hc
  have h := (abs_le.mp ((hform a ha hb hc).2.trans herr)).2
  have hh := mul_le_mul_of_nonneg_left ha hδ
  change _ - δ*‖a‖^2≤S⁻¹ at h
  nlinarith only [h,hh]

end OrientedLines

