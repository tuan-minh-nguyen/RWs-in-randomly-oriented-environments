module

public import OrientedLines.Model.ResponseCorrections
public import OrientedLines.Model.StreamBandVariance
/-! # Normalized dyadic band variances -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped RealInnerProductSpace ENNReal NNReal Topology
namespace OrientedLines
open Analysis Discrete
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

set_option maxHeartbeats 1500000 in
theorem norm_sq_streamLineCoeffs_annulus_two_normalized_le {s ν r R : ℝ} (hs : 0<s) (hν : 0<ν)
    (hr : 0<r) (hR : r≤R) (i j : Axis) :
    let m := lineAnnulusMultipliers (lineStreamDiagonal 2 s ν) (lineStreamDiagonal_pos hs hν) hr R
    let a := fun i : Axis=>if (i:ℕ)<2 then s else ν
    ‖streamLineCoeffs m 0 i j‖^2/(a i*a j)≤2*Real.pi*Real.log (R/r)/(s*Real.sqrt (s*ν)) := by
  dsimp only
  let m := lineAnnulusMultipliers (lineStreamDiagonal 2 s ν) (lineStreamDiagonal_pos hs hν) hr R
  let a := fun i : Axis=>if (i:ℕ)<2 then s else ν
  let V := 2*Real.pi*Real.log (R/r)
  have hV : 0≤V := by dsimp [V]; exact mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div₀ hr).2 hR))
  have he (i j : Axis) : ‖streamLineCoeffs m 0 i j‖^2=∫ ω,(multiplierPlaquette m ω 0 i j)^2 ∂environmentLaw 2 := by
    rw [norm_sq_streamLineCoeffs_eq]
    simp [multiplierPlaquette,stationaryPlaquette,translate_zero]
  have hc (i j : Axis) (ω : Environment 2) : multiplierPlaquette m ω 0 i j=lineAnnulusStream 2 hs hν hr R i j ω := by
    simp [m,multiplierPlaquette,stationaryPlaquette,translate_zero,lineAnnulusStream,lineAnnulusMultipliers]
    rfl
  have hv := varband_two hs hν hr hR
  dsimp only at hv
  have h01 : ‖streamLineCoeffs m 0 0 1‖^2≤V*Real.sqrt (s/ν) := by
    rw [he]; simp_rw [hc]; exact hv.1
  have h02 : ‖streamLineCoeffs m 0 0 2‖^2≤V*Real.sqrt (ν/s) := by
    rw [he]
    have h := hv.2
    simp_rw [←hc] at h
    rw [integral_add (memLp_multiplierPlaquette m 0 0 2).integrable_sq (memLp_multiplierPlaquette m 0 1 2).integrable_sq] at h
    linarith [integral_nonneg (μ:=environmentLaw 2) (f:=fun ω=>(multiplierPlaquette m ω 0 1 2)^2) (fun ω=>sq_nonneg _)]
  have h12 : ‖streamLineCoeffs m 0 1 2‖^2≤V*Real.sqrt (ν/s) := by
    rw [he]
    have h := hv.2
    simp_rw [←hc] at h
    rw [integral_add (memLp_multiplierPlaquette m 0 0 2).integrable_sq (memLp_multiplierPlaquette m 0 1 2).integrable_sq] at h
    linarith [integral_nonneg (μ:=environmentLaw 2) (f:=fun ω=>(multiplierPlaquette m ω 0 0 2)^2) (fun ω=>sq_nonneg _)]
  have hcomm (i j : Axis) : ‖streamLineCoeffs m 0 i j‖^2=‖streamLineCoeffs m 0 j i‖^2 := by
    rw [he,he,integral_multiplierPlaquette_sq_comm]
  have hself (i : Axis) : ‖streamLineCoeffs m 0 i i‖^2=0 := by
    rw [he]; simp [multiplierPlaquette_self]
  have hrat1 : Real.sqrt (s/ν)/(s*s)=1/(s*Real.sqrt (s*ν)) := by
    rw [Real.sqrt_div hs.le,Real.sqrt_mul hs.le]
    have h := Real.sq_sqrt hs.le
    field_simp
    nlinarith
  have hrat2 : Real.sqrt (ν/s)/(s*ν)=1/(s*Real.sqrt (s*ν)) := by
    rw [Real.sqrt_div hν.le,Real.sqrt_mul hs.le]
    have h := Real.sq_sqrt hν.le
    field_simp
    nlinarith
  have hb01 : ‖streamLineCoeffs m 0 0 1‖^2/(s*s)≤V/(s*Real.sqrt (s*ν)) := by
    calc _ ≤ V*Real.sqrt (s/ν)/(s*s) := div_le_div_of_nonneg_right h01 (by positivity)
         _ = _ := by rw [mul_div_assoc,hrat1,mul_one_div]
  have hb02 : ‖streamLineCoeffs m 0 0 2‖^2/(s*ν)≤V/(s*Real.sqrt (s*ν)) := by
    calc _ ≤ V*Real.sqrt (ν/s)/(s*ν) := div_le_div_of_nonneg_right h02 (by positivity)
         _ = _ := by rw [mul_div_assoc,hrat2,mul_one_div]
  have hb12 : ‖streamLineCoeffs m 0 1 2‖^2/(s*ν)≤V/(s*Real.sqrt (s*ν)) := by
    calc _ ≤ V*Real.sqrt (ν/s)/(s*ν) := div_le_div_of_nonneg_right h12 (by positivity)
         _ = _ := by rw [mul_div_assoc,hrat2,mul_one_div]
  change ‖streamLineCoeffs m 0 i j‖^2/(a i*a j)≤V/(s*Real.sqrt (s*ν))
  fin_cases i <;> fin_cases j <;> norm_num [a] <;> first
    | exact hb01 | exact hb02 | exact hb12
    | rw [hself,zero_div]; positivity
    | rw [hcomm 1 0]; exact hb01
    | change ‖streamLineCoeffs m 0 (2:Axis) 0‖^2/(ν*s)≤_; rw [hcomm 2 0,mul_comm ν s]; exact hb02
    | change ‖streamLineCoeffs m 0 (2:Axis) 1‖^2/(ν*s)≤_; rw [hcomm 2 1,mul_comm ν s]; exact hb12

theorem norm_sq_streamLineCoeffs_annulus_three_normalized_le {s ν r R : ℝ} (hs : 0<s) (hν : 0<ν)
    (hr : 0<r) (hR : r≤R) (i j : Axis) :
    let m := lineAnnulusMultipliers (lineStreamDiagonal 3 s ν) (lineStreamDiagonal_pos hs hν) hr R
    ‖streamLineCoeffs m 0 i j‖^2/(s*s)≤2*Real.pi*Real.log (R/r)/(s*s) := by
  dsimp only
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [norm_sq_streamLineCoeffs_eq]
  exact varband_three hs hν hr hR i j

theorem norm_sq_streamLineCoeffs_dyadic_two_normalized_le {s ν : ℝ} (hs : 0<s) (hν : 0<ν)
    (b : ℕ) (i j : Axis) :
    let m := dyadicStreamBand (lineStreamDiagonal 2 s ν) (lineStreamDiagonal_pos hs hν) (b+1)
    let a := fun i : Axis=>if (i:ℕ)<2 then s else ν
    ‖streamLineCoeffs m 0 i j‖^2/(a i*a j)≤2*Real.pi*Real.log 2/(s*Real.sqrt (s*ν)) := by
  dsimp only [dyadicStreamBand]
  have hr : 0<(2:ℝ)⁻¹^(b+1) := by positivity
  have hR : (2:ℝ)⁻¹^(b+1)≤2⁻¹^b := by rw [pow_succ]; nlinarith [pow_nonneg (show (0:ℝ)≤2⁻¹ by norm_num) b]
  have hratio : ((2:ℝ)⁻¹^b)/((2:ℝ)⁻¹^(b+1))=2 := by rw [pow_succ]; field_simp
  have h := norm_sq_streamLineCoeffs_annulus_two_normalized_le hs hν hr hR i j
  dsimp only at h
  rwa [hratio] at h

theorem norm_sq_streamLineCoeffs_dyadic_three_normalized_le {s ν : ℝ} (hs : 0<s) (hν : 0<ν)
    (b : ℕ) (i j : Axis) :
    let m := dyadicStreamBand (lineStreamDiagonal 3 s ν) (lineStreamDiagonal_pos hs hν) (b+1)
    let a := fun i : Axis=>if (i:ℕ)<3 then s else ν
    ‖streamLineCoeffs m 0 i j‖^2/(a i*a j)≤2*Real.pi*Real.log 2/(s*s) := by
  dsimp only [dyadicStreamBand]
  have hr : 0<(2:ℝ)⁻¹^(b+1) := by positivity
  have hR : (2:ℝ)⁻¹^(b+1)≤2⁻¹^b := by rw [pow_succ]; nlinarith [pow_nonneg (show (0:ℝ)≤2⁻¹ by norm_num) b]
  have hratio : ((2:ℝ)⁻¹^b)/((2:ℝ)⁻¹^(b+1))=2 := by rw [pow_succ]; field_simp
  have h := norm_sq_streamLineCoeffs_annulus_three_normalized_le hs hν hr hR i j
  dsimp only at h
  rw [hratio] at h
  simpa only [Fin.isLt,if_true] using h

end OrientedLines
