module

public import OrientedLines.Analysis.AffineRateSeries
public import OrientedLines.Discrete.PlaquetteOperator

/-! # Rate expansion of the finite-cell variational energy -/

@[expose] public section
open ContinuousLinearMap
open scoped RealInnerProductSpace
namespace OrientedLines.Analysis

noncomputable def rateRatio (ρ v : ℝ) : ℝ := (v/ρ-ρ/v)/(v/ρ+ρ/v)

noncomputable def rateAverage (ρ v : ℝ) : ℝ := (v/ρ+ρ/v)/2

theorem rateAverage_pos {ρ v : ℝ} (hρ : 0<ρ) (hv : 0<v) :
    0<rateAverage ρ v := by unfold rateAverage; positivity

theorem abs_rateRatio_lt_one {ρ v : ℝ} (hρ : 0<ρ) (hv : 0<v) :
    |rateRatio ρ v|<1 := by
  have h₁ : 0<v/ρ := div_pos hv hρ
  have h₂ : 0<ρ/v := div_pos hρ hv
  rw [rateRatio,abs_div,abs_of_pos (add_pos h₁ h₂),div_lt_one (add_pos h₁ h₂),abs_lt]
  constructor <;> linarith

theorem rateAverage_add {ρ v : ℝ} (hρ : 0<ρ) (hv : 0<v) :
    rateAverage ρ v*(1+rateRatio ρ v)=v/ρ := by
  unfold rateAverage rateRatio
  field_simp [ne_of_gt (add_pos (div_pos hv hρ) (div_pos hρ hv))]
  ring

theorem rateAverage_sub {ρ v : ℝ} (hρ : 0<ρ) (hv : 0<v) :
    rateAverage ρ v*(1-rateRatio ρ v)=ρ/v := by
  unfold rateAverage rateRatio
  field_simp [ne_of_gt (add_pos (div_pos hv hρ) (div_pos hρ hv))]
  ring

end OrientedLines.Analysis

namespace OrientedLines.Discrete.Box
open Analysis
variable {d : ℕ} (U : Box d)

/-- Change the sign of the second weighted field. -/
noncomputable def rateSign : U.ResponseSpace →L[ℝ] U.ResponseSpace :=
  LinearMap.toContinuousLinearMap
    { toFun := fun x => WithLp.toLp 2 (x.ofLp.1,-x.ofLp.2)
      map_add' := by intro x y; apply WithLp.ofLp_injective 2; simp [add_comm]
      map_smul' := by intro c x; apply WithLp.ofLp_injective 2; simp }

theorem rateSign_apply (x : U.ResponseSpace) :
    U.rateSign x = WithLp.toLp 2 (x.ofLp.1,-x.ofLp.2) := rfl

theorem norm_rateSign_le : ‖U.rateSign‖≤1 := by
  apply opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul,rateSign]
  change ‖WithLp.toLp 2 (x.ofLp.1,-x.ofLp.2)‖≤‖x‖
  rw [WithLp.prod_norm_eq_of_L2,WithLp.prod_norm_eq_of_L2]
  change Real.sqrt (‖x.ofLp.1‖^2+‖-x.ofLp.2‖^2)≤Real.sqrt (‖x.ofLp.1‖^2+‖x.ofLp.2‖^2)
  rw [norm_neg]

theorem rateSign_symm (x y : U.ResponseSpace) :
    ⟪U.rateSign x,y⟫=⟪x,U.rateSign y⟫ := by
  simp [U.rateSign_apply,WithLp.prod_inner_apply]

theorem rateQuadratic_response (hU : 0<U.volume) {ρ v : ℝ}
    (hρ : 0<ρ) (hv : 0<v) (κ : Site d → Fin d → Fin d → ℝ) (z : EdgePair d) :
    U.energy (fun _ _ => v) κ z =
      rateAverage ρ v*rateQuadratic U.rateSign (rateRatio ρ v)
        ((1+U.responseCoefficient ρ κ) (U.responseRestrict ρ z)) := by
  rw [U.responseTransform_apply hU hρ,rateQuadratic,U.rateSign_apply,WithLp.prod_inner_apply,
    WithLp.prod_inner_apply]
  simp only [real_inner_smul_left,real_inner_smul_right,inner_neg_left]
  rw [U.inner_weightedEdgeRestrict,U.inner_weightedEdgeRestrict,energy_eq,
    U.edgeInner_mulHom_const,U.edgeInner_mulHom_const]
  have hs : Real.sqrt ρ*Real.sqrt ρ=ρ := Real.mul_self_sqrt hρ.le
  have hs' : (Real.sqrt ρ)⁻¹*(Real.sqrt ρ)⁻¹=ρ⁻¹ := by rw [← mul_inv,hs]
  have he₁ : rateAverage ρ v*(1+rateRatio ρ v)*ρ=v := by
    rw [rateAverage_add hρ hv]; field_simp
  have he₂ : rateAverage ρ v*(1-rateRatio ρ v)*ρ⁻¹=v⁻¹ := by
    rw [rateAverage_sub hρ hv]; field_simp
  -- The two terms have coefficients ν and ν⁻¹ after rescaling.
  simp only [← mul_assoc,hs,hs']
  calc
    _ = (rateAverage ρ v*(1+rateRatio ρ v)*ρ) * U.edgeInner z.1 z.1 +
        (rateAverage ρ v*(1-rateRatio ρ v)*ρ⁻¹) *
          U.edgeInner (z.2-U.streamOp κ z.1) (z.2-U.streamOp κ z.1) := by rw [he₁,he₂]
    _ = _ := by ring

/-- Coefficients of the power series of the normalized cell minimum. -/
noncomputable def cellRateCoeff (ρ : ℝ) (κ : Site d → Fin d → Fin d → ℝ)
    (P : Datum d) (n : ℕ) : ℝ :=
  let T := (1 : U.ResponseSpace →L[ℝ] U.ResponseSpace)+U.responseCoefficient ρ κ
  let V := U.responseVariations ρ
  rateSeriesCoeff (transformedVariation V T) U.rateSign
    (transformedMinimizer V (U.responseBase ρ P) T) n

theorem abs_cellRateCoeff_le (hU : 0<U.volume) {ρ : ℝ} (hρ : 0<ρ)
    (κ : Site d → Fin d → Fin d → ℝ) (P : Datum d) (n : ℕ) :
    |U.cellRateCoeff ρ κ P n|≤U.coarseForm (fun _ _ => ρ) κ P.1 P.2 := by
  rw [U.coarseForm_eq_response_norm_sq hU hρ]
  exact abs_rateSeriesCoeff_le _ _ U.norm_rateSign_le _ _

theorem coarseForm_eq_rateSeries (hU : 0<U.volume) {ρ v : ℝ} (hρ : 0<ρ) (hv : 0<v)
    (κ : Site d → Fin d → Fin d → ℝ) (P : Datum d) :
    U.coarseForm (fun _ _ => v) κ P.1 P.2 =
      rateAverage ρ v*∑' n, U.cellRateCoeff ρ κ P n*(rateRatio ρ v)^n := by
  let T := (1 : U.ResponseSpace →L[ℝ] U.ResponseSpace)+U.responseCoefficient ρ κ
  let V := U.responseVariations ρ
  let W := transformedVariation V T
  let x := U.responseBase ρ P
  let y := transformedMinimizer V x T
  have hy : y∈Wᗮ := by
    apply (W.mem_orthogonal' y).2
    intro u hu
    exact transformedMinimizer_orthogonal V x T ⟨u,hu⟩
  obtain ⟨z,hz,hmin,he⟩ := exists_rateSeries_minimizer W U.rateSign U.norm_rateSign_le
    U.rateSign_symm y hy (abs_rateRatio_lt_one hρ hv)
  obtain ⟨a,ha⟩ := transformedMinimizer_mem_affine V x T
  change y=T (x+a) at ha
  have hmem (w : EdgePair d) (hw : U.IsAdmissible P.1 P.2 w) :
      T (U.responseRestrict ρ w)-y∈W := by
    obtain ⟨b,hb⟩ := U.response_admissible ρ P hw
    have h : T (U.responseRestrict ρ w)-y=T ((b:U.ResponseSpace)-a) := by
      rw [hb,ha,map_add,map_add,map_sub]; abel
    rw [h]
    exact ⟨_,V.sub_mem b.property a.property,rfl⟩
  obtain ⟨b,hb,hb'⟩ := hz
  change T b=z-y at hb'
  obtain ⟨c,hc⟩ := a.property
  obtain ⟨e,he'⟩ := hb
  let w : EdgePair d := (constField P.1,constField P.2)+U.varIncl (c+e)
  have hw : U.IsAdmissible P.1 P.2 w := U.isAdmissible_iff.2 ⟨_,rfl⟩
  have hwz : T (U.responseRestrict ρ w)=z := by
    dsimp only [w]
    simp only [map_add]
    change T x+(T (U.responseRestrict ρ (U.varIncl c))+T (U.responseRestrict ρ (U.varIncl e)))=z
    change U.responseRestrict ρ (U.varIncl c)=a at hc
    change U.responseRestrict ρ (U.varIncl e)=b at he'
    rw [hc,he',hb',ha,map_add]
    abel
  rw [U.coarseForm_eq_coarseBil hU (fun _ _=>hv) κ P,U.coarseBil_apply]
  change U.energy (fun _ _=>v) κ (U.minimiser hU (fun _ _=>hv) κ P)=_
  have hm := U.energy_minimiser_le hU (fun _ _=>hv) κ P hw
  rw [U.rateQuadratic_response hU hρ hv κ w,hwz,he] at hm
  have hm' := hmin _ (hmem _ (U.isAdmissible_minimiser hU (fun _ _=>hv) κ P))
  rw [he] at hm'
  have hm'' := mul_le_mul_of_nonneg_left hm' (rateAverage_pos hρ hv).le
  rw [← U.rateQuadratic_response hU hρ hv] at hm''
  exact le_antisymm hm hm''

theorem continuous_cellRateCoeff (ρ : ℝ) (P : Datum d) (n : ℕ) :
    Continuous (fun κ : U.PlaquetteSpace => U.cellRateCoeff ρ (U.plaquetteExtend κ) P n) := by
  apply continuous_rateSeriesCoeff_shear
  · exact (U.responseCoefficientCLM ρ).continuous
  · intro κ κ' z
    exact U.responseCoefficient_mul_zero ρ (U.plaquetteExtend κ) (U.plaquetteExtend κ') z

end OrientedLines.Discrete.Box
