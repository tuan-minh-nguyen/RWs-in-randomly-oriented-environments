module

public import OrientedLines.Model.DyadicProjection

/-! # Weighted dyadic band variances for the two-oriented-direction environment -/

@[expose] public section

namespace OrientedLines
open MeasureTheory Filter Finset Discrete Analysis
open scoped ENNReal NNReal
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

/-- The diagonal coefficients used on each transverse Fourier torus. -/
def lineStreamDiagonal (dfix : ℕ) (s ν : ℝ) (i : OrientedAxis dfix) (j : {j : Axis // j≠i.1}) : ℝ :=
  if (j.1:ℕ)<dfix then s else ν

theorem lineStreamDiagonal_pos {dfix : ℕ} {s ν : ℝ} (hs : 0<s) (hν : 0<ν) :
    ∀ i j,0<lineStreamDiagonal dfix s ν i j := by
  intro i j
  unfold lineStreamDiagonal
  split <;> assumption

theorem multiplierPlaquette_self {dfix : ℕ} (m : StreamMultipliers dfix (2*Real.pi))
    (ω : Environment dfix) (x : Site 3) (i : Axis) :
    multiplierPlaquette m ω x i i=0 := by
  linarith [multiplierPlaquette_antisymm m ω x i i]

theorem integral_multiplierPlaquette_sq_comm {dfix : ℕ} (m : StreamMultipliers dfix (2*Real.pi))
    (x : Site 3) (i j : Axis) :
    (∫ ω,(multiplierPlaquette m ω x i j)^2 ∂environmentLaw dfix)=
      ∫ ω,(multiplierPlaquette m ω x j i)^2 ∂environmentLaw dfix := by
  apply integral_congr_ae
  exact Eventually.of_forall fun ω=>by dsimp only; rw [multiplierPlaquette_antisymm m ω x i j,neg_sq]

theorem streamBandVariance_eq_three {dfix : ℕ} (m : StreamMultipliers dfix (2*Real.pi)) (p : Axis → ℝ) :
    streamBandVariance m p =
      (p 0^2+p 1^2)*(∫ ω,(multiplierPlaquette m ω 0 0 1)^2 ∂environmentLaw dfix)+
      (p 0^2+p 2^2)*(∫ ω,(multiplierPlaquette m ω 0 0 2)^2 ∂environmentLaw dfix)+
      (p 1^2+p 2^2)*(∫ ω,(multiplierPlaquette m ω 0 1 2)^2 ∂environmentLaw dfix) := by
  unfold streamBandVariance
  simp only [Fin.sum_univ_three, multiplierPlaquette_self, zero_pow (by decide : 2≠0),integral_zero,mul_zero,
    integral_multiplierPlaquette_sq_comm m 0 1 0,integral_multiplierPlaquette_sq_comm m 0 2 0,
    integral_multiplierPlaquette_sq_comm m 0 2 1]
  ring

theorem streamBandVariance_two_le {s ν r R : ℝ} (hs : 0<s) (hν : 0<ν) (hνs : ν≤s)
    (hr : 0<r) (hR : r≤R) (p : Axis → ℝ) :
    streamBandVariance
      (lineAnnulusMultipliers (lineStreamDiagonal 2 s ν) (lineStreamDiagonal_pos hs hν) hr R)
      (fun i=>p i/(Real.sqrt (if (i:ℕ)<2 then s else ν))) ≤
      4*Real.pi*Real.log (R/r)*(Real.sqrt (s*ν))⁻¹*(∑ i,p i^2) := by
  let m := lineAnnulusMultipliers (lineStreamDiagonal 2 s ν) (lineStreamDiagonal_pos hs hν) hr R
  let A := ∫ ω,(multiplierPlaquette m ω 0 0 1)^2 ∂environmentLaw 2
  let B := ∫ ω,(multiplierPlaquette m ω 0 0 2)^2 ∂environmentLaw 2
  let D := ∫ ω,(multiplierPlaquette m ω 0 1 2)^2 ∂environmentLaw 2
  have hA : 0≤A := integral_nonneg fun _=>sq_nonneg _
  have hB : 0≤B := integral_nonneg fun _=>sq_nonneg _
  have hD : 0≤D := integral_nonneg fun _=>sq_nonneg _
  have hvar := varband_two hs hν hr hR
  dsimp only at hvar
  have h_eq (i j : Axis) (ω : Environment 2) :
      multiplierPlaquette m ω 0 i j=lineAnnulusStream 2 hs hν hr R i j ω := by
    simp [m,multiplierPlaquette,stationaryPlaquette,translate_zero,lineAnnulusStream,lineAnnulusMultipliers]
    rfl
  have hA' : A≤2*Real.pi*Real.log (R/r)*Real.sqrt (s/ν) := by
    simpa only [A,h_eq] using hvar.1
  have hBD' : B+D≤2*Real.pi*Real.log (R/r)*Real.sqrt (ν/s) := by
    dsimp only [B,D]
    rw [← integral_add ((memLp_multiplierPlaquette m 0 0 2).integrable_sq)
      ((memLp_multiplierPlaquette m 0 1 2).integrable_sq)]
    simpa only [h_eq] using hvar.2
  let c := 2*Real.pi*Real.log (R/r)
  have hc : 0≤c := by
    apply mul_nonneg (by positivity)
    exact Real.log_nonneg (by rwa [le_div_iff₀ hr,one_mul])
  have hrat (a b : ℝ) (ha : 0<a) (hb : 0<b) :
      Real.sqrt (a/b)/a = (Real.sqrt (a*b))⁻¹ := by
    rw [Real.sqrt_div ha.le,Real.sqrt_mul ha.le]
    have h := Real.sq_sqrt ha.le
    field_simp
    nlinarith
  have hAs : A/s≤c/Real.sqrt (s*ν) := by
    calc A/s≤c*Real.sqrt (s/ν)/s := div_le_div_of_nonneg_right hA' hs.le
         _=c/Real.sqrt (s*ν) := by rw [mul_div_assoc,hrat s ν hs hν,div_eq_mul_inv]
  have hBDν : (B+D)/ν≤c/Real.sqrt (s*ν) := by
    calc (B+D)/ν≤c*Real.sqrt (ν/s)/ν := div_le_div_of_nonneg_right hBD' hν.le
         _=c/Real.sqrt (s*ν) := by rw [mul_div_assoc,hrat ν s hν hs,mul_comm ν s,div_eq_mul_inv]
  have hBDs : (B+D)/s≤c/Real.sqrt (s*ν) :=
    (div_le_div_of_nonneg_left (add_nonneg hB hD) hν hνs).trans hBDν
  have hB_s : B/s≤c/Real.sqrt (s*ν) := (div_le_div_of_nonneg_right (by linarith : B≤B+D) hs.le).trans hBDs
  have hD_s : D/s≤c/Real.sqrt (s*ν) := (div_le_div_of_nonneg_right (by linarith : D≤B+D) hs.le).trans hBDs
  change streamBandVariance m _ ≤ _
  rw [streamBandVariance_eq_three]
  change ((p 0/Real.sqrt s)^2+(p 1/Real.sqrt s)^2)*A+
    ((p 0/Real.sqrt s)^2+(p 2/Real.sqrt ν)^2)*B+
    ((p 1/Real.sqrt s)^2+(p 2/Real.sqrt ν)^2)*D≤_
  simp only [div_pow,Real.sq_sqrt hs.le,Real.sq_sqrt hν.le,Fin.sum_univ_three]
  calc
    _ = p 0^2*(A/s+B/s)+p 1^2*(A/s+D/s)+p 2^2*((B+D)/ν) := by ring
    _ ≤ p 0^2*(2*(c/Real.sqrt (s*ν)))+p 1^2*(2*(c/Real.sqrt (s*ν)))+
      p 2^2*(2*(c/Real.sqrt (s*ν))) := by
      gcongr
      · linarith
      · linarith
      · linarith [div_nonneg hc (Real.sqrt_nonneg (s*ν))]
    _ = _ := by dsimp [c]; ring

end OrientedLines

namespace OrientedLines
open MeasureTheory Filter Finset Discrete Analysis
open scoped ENNReal NNReal
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem streamBandVariance_dyadic_two_le {s ν : ℝ} (hs : 0<s) (hν : 0<ν) (hνs : ν≤s)
    (b : ℕ) (p : Axis → ℝ) :
    streamBandVariance
      (dyadicStreamBand (lineStreamDiagonal 2 s ν) (lineStreamDiagonal_pos hs hν) b)
      (fun i=>p i/(Real.sqrt (if (i:ℕ)<2 then s else ν))) ≤
      4*Real.pi*Real.log 5*(Real.sqrt (s*ν))⁻¹*(∑ i,p i^2) := by
  cases b with
  | zero =>
    rw [dyadicStreamBand,lineCutoffMultipliers_one_eq_annulus]
    simpa only [div_one] using streamBandVariance_two_le hs hν hνs
      (show 0<(1:ℝ) by norm_num) (show (1:ℝ)≤5 by norm_num) p
  | succ b =>
    have hr : 0<(2:ℝ)⁻¹^(b+1) := by positivity
    have hR : (2:ℝ)⁻¹^(b+1)≤2⁻¹^b := by
      rw [pow_succ]
      nlinarith [pow_nonneg (show (0:ℝ)≤2⁻¹ by norm_num) b]
    have hratio : ((2:ℝ)⁻¹^b)/((2:ℝ)⁻¹^(b+1))=2 := by rw [pow_succ]; field_simp
    have h := streamBandVariance_two_le hs hν hνs hr hR p
    rw [hratio] at h
    refine h.trans ?_
    have hlog : Real.log 2≤Real.log 5 := Real.log_le_log (by norm_num) (by norm_num)
    gcongr

end OrientedLines
