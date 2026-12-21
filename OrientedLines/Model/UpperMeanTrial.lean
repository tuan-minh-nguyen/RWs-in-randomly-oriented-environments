module

public import OrientedLines.Model.ShiftedDatum
public import OrientedLines.Model.FreeEnergy

/-! # Exact corrected trial and its mean-energy bound -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped RealInnerProductSpace ENNReal NNReal Topology
namespace OrientedLines.Discrete.Box
open Analysis
variable {d : ℕ} (U : Box d)

theorem responseRestrict_Ypair (hU : 0<U.volume) {ν : ℝ} (hν : 0<ν)
    (κ : Site d→Fin d→Fin d→ℝ) (z : EdgePair d) :
    U.responseRestrict ν (U.Ypair κ z)=(1+U.responseCoefficient ν κ) (U.responseRestrict ν z) := by
  rw [U.responseTransform_apply hU hν,U.responseRestrict_apply,Ypair]

/-- The exact single-cell trial in (trial), with the actual orthogonal
gradient projection and the uniquely determined fine-cell potential. -/
theorem coarseForm_le_corrected_response (hU : 0<U.volume) {ν : ℝ} (hν : 0<ν)
    (κ₀ κ₁ : Site d→Fin d→Fin d→ℝ) (p q : Fin d→ℝ) :
    let F := U.streamOp κ₁ (constField p)
    let q₀ := q-U.edgeMean F
    let P : Datum d := (p,q₀)
    let Y := transformedMinimizer (U.responseVariations ν) (U.responseBase ν P) (1+U.responseCoefficient ν κ₀)
    let u := (U.minimisingPotential hU (fun _ _=>hν) κ₀ P : Site d→ℝ)
    let E : U.ResponseSpace := WithLp.toLp 2 (0,-(Real.sqrt ν)⁻¹ • U.weightedEdgeRestrict (F-constField (U.edgeMean F)))
    let D : U.ResponseSpace := WithLp.toLp 2 (0,(Real.sqrt ν)⁻¹ • U.gradientProjection (U.weightedEdgeRestrict (U.streamOp κ₁ (grad u))))
    U.coarseForm (fun _ _=>ν) (κ₀+κ₁) p q≤‖Y+E-D‖^2 := by
  dsimp only
  let F := U.streamOp κ₁ (constField p)
  let q₀ := q-U.edgeMean F
  let P : Datum d := (p,q₀)
  let Y := transformedMinimizer (U.responseVariations ν) (U.responseBase ν P) (1+U.responseCoefficient ν κ₀)
  let Z := U.minimiser hU (fun _ _=>hν) κ₀ P
  let u := (U.minimisingPotential hU (fun _ _=>hν) κ₀ P : Site d→ℝ)
  let V := U.streamOp κ₁ (grad u)
  let v := U.weightedEdgeRestrict V
  let D₀ := U.weightedEdgeExtend (U.gradientProjection v)
  let g := U.weightedEdgeExtend (v-U.gradientProjection v)
  have hg : g∈U.solZero := U.weightedEdgeExtend_mem_solZero_of_orthogonal hU _
    (Submodule.sub_starProjection_mem_orthogonal _)
  have hZ := U.isAdmissible_minimiser hU (fun _ _=>hν) κ₀ P
  let j := Z.2-constField q₀
  have hj : j∈U.solZero := hZ.2
  let w : EdgePair d := (Z.1,constField q+(j+g))
  have hw : U.IsAdmissible p q w := by
    refine ⟨hZ.1,?_⟩
    change constField q+(j+g)-constField q∈U.solZero
    rw [add_sub_cancel_left]
    exact U.solZero.add_mem hj hg
  refine (U.minEnergy_le (fun _ _=>hν.le) (κ₀+κ₁) hw).trans_eq ?_
  rw [←U.norm_sq_responseTransform hU hν,←U.responseRestrict_Ypair hU hν]
  -- compare the transformed fine minimizer and the admissible coarse trial
  apply congrArg (fun z : U.ResponseSpace=>‖z‖^2)
  rw [U.transformedMinimizer_eq_response hU hν,←U.responseRestrict_Ypair hU hν]
  have hZfst : Z.1=constField p+grad u := by
    cases d with
    | zero => funext x i; exact Fin.elim0 i
    | succ d => exact U.minimiser_fst_eq_potential 0 hU (fun _ _=>hν) κ₀ P
  have hG : U.weightedEdgeRestrict g=v-U.gradientProjection v :=
    U.weightedEdgeRestrict_weightedEdgeExtend hU _
  have hD : U.weightedEdgeRestrict D₀=U.gradientProjection v :=
    U.weightedEdgeRestrict_weightedEdgeExtend hU _
  have hq : constField q-constField q₀=constField (U.edgeMean F) := by
    funext x i
    change q i-(q i-U.edgeMean F i)=_
    simp [constField]
  apply WithLp.ofLp_injective 2
  refine Prod.ext ?_ ?_
  · change Real.sqrt ν • U.weightedEdgeRestrict Z.1=Real.sqrt ν • U.weightedEdgeRestrict Z.1+0-0
    simp
  · change (Real.sqrt ν)⁻¹ • U.weightedEdgeRestrict (constField q+(j+g)-U.streamOp (κ₀+κ₁) Z.1)=
      (Real.sqrt ν)⁻¹ • U.weightedEdgeRestrict (Z.2-U.streamOp κ₀ Z.1)+
        -(Real.sqrt ν)⁻¹ • U.weightedEdgeRestrict (F-constField (U.edgeMean F))-
        (Real.sqrt ν)⁻¹ • U.gradientProjection v
    rw [U.streamOp_add_coeff]
    have h : U.streamOp κ₁ Z.1=F+V := by rw [hZfst,U.streamOp_add]
    rw [h]
    have hJ : constField q+(j+g)=Z.2+constField (U.edgeMean F)+g := by
      dsimp [j]
      rw [show constField q=constField q₀+constField (U.edgeMean F) by rw [←hq]; abel]
      abel
    rw [hJ]
    simp only [map_add,map_sub,smul_add,smul_sub,neg_smul]
    rw [hG,smul_sub]
    change _=_
    dsimp [v,V,F]
    abel

end OrientedLines.Discrete.Box

namespace OrientedLines.Analysis
variable {Ω H : Type*} [MeasurableSpace Ω] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable {μ : Measure Ω}

theorem integrable_inner_sq_bound {X Y : Ω→H} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    Integrable (fun ω=>⟪X ω,Y ω⟫) μ ∧
      |∫ ω,⟪X ω,Y ω⟫ ∂μ|≤Real.sqrt (∫ ω,‖X ω‖^2 ∂μ)*Real.sqrt (∫ ω,‖Y ω‖^2 ∂μ) := by
  have hX₂ := (memLp_two_iff_integrable_sq_norm hX.1).1 hX
  have hY₂ := (memLp_two_iff_integrable_sq_norm hY.1).1 hY
  have hprod : Integrable (fun ω=>‖X ω‖*‖Y ω‖) μ :=
    hX.norm.integrable_mul hY.norm
  have hI : Integrable (fun ω=>⟪X ω,Y ω⟫) μ :=
    hprod.mono' (hX.1.inner hY.1) (Eventually.of_forall fun ω=>by
      rw [Real.norm_eq_abs]
      exact abs_real_inner_le_norm _ _)
  refine ⟨hI,abs_integral_le_integral_abs.trans ((integral_mono hI.abs hprod (fun ω=>abs_real_inner_le_norm _ _)).trans ?_)⟩
  have hc : (2:ℝ).HolderConjugate 2 := by
    rw [Real.holderConjugate_iff]
    norm_num
  have hh := integral_mul_norm_le_Lp_mul_Lq hc
    (show MemLp X (ENNReal.ofReal 2) μ by simpa using hX)
    (show MemLp Y (ENNReal.ofReal 2) μ by simpa using hY)
  rw [Real.sqrt_eq_rpow,Real.sqrt_eq_rpow]
  simpa only [Real.rpow_two,show (1:ℝ)/2=(2:ℝ)⁻¹ by norm_num] using hh

theorem norm_sq_add_sub_bound (X W E D F : H) :
    ‖X+W+E-(D+F)‖^2 ≤ ‖X+W‖^2+‖W‖^2+4*(‖E‖^2+‖D+F‖^2)+
      2*⟪X,E⟫-2*⟪X,D⟫-2*⟪X,F⟫ := by
  let G := E-(D+F)
  have he : X+W+E-(D+F)=X+W+G := by dsimp [G]; abel
  rw [he,norm_add_sq_real,inner_add_left]
  have hW := sq_nonneg (‖W-G‖)
  rw [norm_sub_sq_real] at hW
  have hG := norm_sub_le E (D+F)
  have hg : ‖G‖^2≤2*(‖E‖^2+‖D+F‖^2) := by
    have h := pow_le_pow_left₀ (norm_nonneg _) hG 2
    change ‖G‖^2≤(‖E‖+‖D+F‖)^2 at h
    nlinarith [sq_nonneg (‖E‖-‖D+F‖)]
  have hX : ⟪X,G⟫=⟪X,E⟫-⟪X,D⟫-⟪X,F⟫ := by
    dsimp [G]
    rw [inner_sub_right,inner_add_right]
    ring
  rw [hX]
  linarith

/-- The signed cross terms are retained in the mean-energy estimate; only
the terms involving the fluctuating datum use a quadratic inequality. -/
theorem integral_corrected_response_bound (X W E D F : Ω→H)
    (hX : MemLp X 2 μ) (hW : MemLp W 2 μ) (hE : MemLp E 2 μ)
    (hD : MemLp D 2 μ) (hF : MemLp F 2 μ)
    {K₀ B T P₀ P₁ : ℝ} (hK₀ : (∫ ω,‖X ω‖^2 ∂μ)≤2)
    (hWb : (∫ ω,‖W ω‖^2 ∂μ)≤B)
    (hEb : (∫ ω,‖E ω‖^2 ∂μ)≤T)
    (hDb : (∫ ω,‖D ω+F ω‖^2 ∂μ)≤T)
    (hFb : (∫ ω,‖F ω‖^2 ∂μ)≤P₀)
    (hY : (∫ ω,‖X ω+W ω‖^2 ∂μ)≤K₀)
    (hXE : |∫ ω,⟪X ω,E ω⟫ ∂μ|≤P₁)
    (hXD : |∫ ω,⟪X ω,D ω⟫ ∂μ|≤P₁) :
    (∫ ω,‖X ω+W ω+E ω-(D ω+F ω)‖^2 ∂μ)≤
      K₀+B+8*T+4*P₁+2*Real.sqrt 2*Real.sqrt P₀ := by
  have hXY := integrable_inner_sq_bound hX hE
  have hXD' := integrable_inner_sq_bound hX hD
  have hXF := integrable_inner_sq_bound hX hF
  have hW₂ := (memLp_two_iff_integrable_sq_norm hW.1).mp hW
  have hE₂ := (memLp_two_iff_integrable_sq_norm hE.1).mp hE
  have hY₂ := (memLp_two_iff_integrable_sq_norm (hX.add hW).1).mp (hX.add hW)
  have hDF₂ := (memLp_two_iff_integrable_sq_norm (hD.add hF).1).mp (hD.add hF)
  have hL := (memLp_two_iff_integrable_sq_norm (((hX.add hW).add hE).sub (hD.add hF)).1).mp (((hX.add hW).add hE).sub (hD.add hF))
  simp only [Pi.add_apply,Pi.sub_apply] at hY₂ hDF₂ hL
  have hR₁ := hY₂.add hW₂
  have hR₂ := (hE₂.add hDF₂).const_mul 4
  have hR₃ := hR₁.add hR₂
  have hR₄ := hR₃.add (hXY.1.const_mul 2)
  have hR₅ := hR₄.sub (hXD'.1.const_mul 2)
  have hR := hR₅.sub (hXF.1.const_mul 2)
  have h := integral_mono hL hR (fun ω=>norm_sq_add_sub_bound (X ω) (W ω) (E ω) (D ω) (F ω))
  simp only [Pi.add_apply,Pi.sub_apply] at h
  have hr₅ := integral_sub hR₅ (hXF.1.const_mul 2)
  have hr₄ := integral_sub hR₄ (hXD'.1.const_mul 2)
  have hr₃ := integral_add hR₃ (hXY.1.const_mul 2)
  have hr₂ := integral_add hR₁ hR₂
  have hr₁ := integral_add hY₂ hW₂
  have hr₀ := integral_add hE₂ hDF₂
  simp only [Pi.add_apply,Pi.sub_apply] at hr₅ hr₄ hr₃ hr₂ hr₁ hr₀
  rw [hr₅,hr₄,hr₃,hr₂,hr₁,integral_const_mul,hr₀,integral_const_mul,integral_const_mul,integral_const_mul] at h
  have hXF' := hXF.2.trans (mul_le_mul (Real.sqrt_le_sqrt hK₀) (Real.sqrt_le_sqrt hFb) (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _))
  have h₁ := (abs_le.mp hXE).2
  have h₂ := (abs_le.mp hXD).1
  have h₃ := (abs_le.mp hXF').1
  linarith

end OrientedLines.Analysis
