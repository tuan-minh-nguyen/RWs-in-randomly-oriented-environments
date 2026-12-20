module

public import OrientedLines.Analysis.GaussianQuadratic
public import OrientedLines.Analysis.Contraction
/-! # The Cauchy--Schwarz expectation bound and final scalar contraction. -/

@[expose] public section

open MeasureTheory
open scoped ENNReal
namespace OrientedLines
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
private theorem integral_cauchy_nonneg {F G : Ω→ℝ}
    (hF : MemLp F 2 μ) (hG : MemLp G 2 μ)
    (hFn : ∀ ω,0≤F ω) (hGn : ∀ ω,0≤G ω) :
    (∫ ω,F ω*G ω ∂μ)≤Real.sqrt (∫ ω,(F ω)^2 ∂μ)*Real.sqrt (∫ ω,(G ω)^2 ∂μ) := by
  have h := integral_mul_le_Lp_mul_Lq_of_nonneg (μ:=μ) Real.HolderConjugate.two_two
    (Filter.Eventually.of_forall hFn) (Filter.Eventually.of_forall hGn)
    (by simpa using hF) (by simpa using hG)
  simpa only [Real.rpow_two,←Real.sqrt_eq_rpow] using h

omit [IsProbabilityMeasure μ] in
private theorem memLp_sqrt_of_integrable_nonneg {F : Ω→ℝ} (hF : Integrable F μ)
    (hFn : ∀ ω,0≤F ω) : MemLp (fun ω=>Real.sqrt (F ω)) 2 μ := by
  apply (memLp_two_iff_integrable_sq (Real.continuous_sqrt.comp_aestronglyMeasurable hF.aestronglyMeasurable)).mpr
  simpa only [Real.sq_sqrt (hFn _)] using hF

/-- The expected local flux estimate in Step 5. The first interaction uses
Cauchy--Schwarz on the good event; the two remainder terms use the second
moment of the adjoint energy. -/
theorem integral_local_flux_bound
    {E F H K : Ω→ℝ} (hE : MemLp E 2 μ) (hF : Integrable F μ)
    (hH : Integrable H μ) (hK : MemLp K 2 μ)
    (hEn : ∀ ω,0≤E ω) (hHn : ∀ ω,0≤H ω) (hKn : ∀ ω,0≤K ω)
    (G : Set Ω) (hG : MeasurableSet G)
    {C t ν : ℝ} (hC : 0≤C) (ht : 0≤t) (hν : 0<ν)
    (hbound : ∀ ω∈G,F ω≤C*Real.sqrt (E ω)*Real.sqrt (H ω)+
      t*(1+K ω/ν)*E ω)
    (hbad : ∀ ω∉G,F ω≤E ω) :
    (∫ ω,F ω ∂μ)≤C*Real.sqrt (∫ ω,E ω ∂μ)*Real.sqrt (∫ ω,H ω ∂μ)+
      Real.sqrt (∫ ω,(E ω)^2 ∂μ)*(t*(1+(Real.sqrt (∫ ω,(K ω)^2 ∂μ))/ν)+Real.sqrt ((μ Gᶜ).toReal)) := by
  let I := Gᶜ.indicator (fun _ : Ω=>(1:ℝ))
  let X := fun ω=>Real.sqrt (E ω)
  let Y := fun ω=>Real.sqrt (H ω)
  have hEi := hE.integrable (by norm_num)
  have hX := memLp_sqrt_of_integrable_nonneg hEi hEn
  have hY := memLp_sqrt_of_integrable_nonneg hH hHn
  have hI : MemLp I 2 μ := (memLp_const (1:ℝ)).indicator hG.compl
  have hIn (ω : Ω) : 0≤I ω := Set.indicator_nonneg (fun _ _=>by norm_num) _
  have hXI : Integrable (fun ω=>X ω*Y ω) μ := hX.integrable_mul hY
  have hKI : Integrable (fun ω=>K ω*E ω) μ := hK.integrable_mul hE
  have hIE : Integrable (fun ω=>I ω*E ω) μ := hI.integrable_mul hE
  have hp (ω : Ω) : F ω≤C*(X ω*Y ω)+t*E ω+(t/ν)*(K ω*E ω)+I ω*E ω := by
    by_cases hω : ω∈G
    · have hi : I ω=0 := Set.indicator_of_notMem (by simpa using hω) _
      rw [hi,zero_mul,add_zero]
      have hh := hbound ω hω
      dsimp [X,Y]
      calc
        _ ≤ _ := hh
        _ = _ := by ring
    · have hi : I ω=1 := Set.indicator_of_mem hω _
      rw [hi,one_mul]
      have h₁ : 0≤C*(X ω*Y ω) := by dsimp [X,Y]; positivity
      have h₂ : 0≤t*E ω := mul_nonneg ht (hEn ω)
      have h₃ : 0≤(t/ν)*(K ω*E ω) := mul_nonneg (div_nonneg ht hν.le) (mul_nonneg (hKn ω) (hEn ω))
      linarith [hbad ω hω]
  have hInt := integral_mono hF ((((hXI.const_mul C).add (hEi.const_mul t)).add
    (hKI.const_mul (t/ν))).add hIE) hp
  change _≤∫ ω,C*(X ω*Y ω)+t*E ω+(t/ν)*(K ω*E ω)+I ω*E ω ∂μ at hInt
  have h_int (A B : Ω→ℝ) (hA : Integrable A μ) (hB : Integrable B μ) :
      (∫ ω,A ω+B ω ∂μ)=(∫ ω,A ω ∂μ)+(∫ ω,B ω ∂μ) := integral_add hA hB
  rw [h_int (fun ω=>C*(X ω*Y ω)+t*E ω+(t/ν)*(K ω*E ω)) (fun ω=>I ω*E ω)
      (((hXI.const_mul C).add (hEi.const_mul t)).add (hKI.const_mul (t/ν))) hIE,
    h_int (fun ω=>C*(X ω*Y ω)+t*E ω) (fun ω=>(t/ν)*(K ω*E ω))
      ((hXI.const_mul C).add (hEi.const_mul t)) (hKI.const_mul (t/ν)),
    h_int (fun ω=>C*(X ω*Y ω)) (fun ω=>t*E ω) (hXI.const_mul C) (hEi.const_mul t),
    integral_const_mul C (fun ω=>X ω*Y ω),integral_const_mul t E,
    integral_const_mul (t/ν) (fun ω=>K ω*E ω)] at hInt
  have hxy := integral_cauchy_nonneg hX hY (fun _=>Real.sqrt_nonneg _) (fun _=>Real.sqrt_nonneg _)
  change _≤Real.sqrt (∫ ω,(Real.sqrt (E ω))^2 ∂μ)*Real.sqrt (∫ ω,(Real.sqrt (H ω))^2 ∂μ) at hxy
  simp_rw [Real.sq_sqrt (hEn _),Real.sq_sqrt (hHn _)] at hxy
  have hke := integral_cauchy_nonneg hK hE hKn hEn
  have hie := integral_cauchy_nonneg hI hE hIn hEn
  have hIeq : (∫ ω,(I ω)^2 ∂μ)=(μ Gᶜ).toReal := by
    have he : (fun ω=>(I ω)^2)=I := by
      funext ω
      by_cases hω : ω∈Gᶜ <;> simp [I,Set.indicator_of_mem,Set.indicator_of_notMem,hω]
    rw [he]
    unfold I
    rw [integral_indicator_const _ hG.compl]
    simp [Measure.real]
  rw [hIeq] at hie
  have he := integral_cauchy_nonneg (memLp_const (1:ℝ)) hE (fun _=>by norm_num) hEn
  simp only [one_mul,one_pow,integral_const,probReal_univ,one_smul,Real.sqrt_one] at he
  have ha := mul_le_mul_of_nonneg_left hxy hC
  have hb := mul_le_mul_of_nonneg_left he ht
  have hc := mul_le_mul_of_nonneg_left hke (div_nonneg ht hν.le)
  calc
    _ ≤ C*(∫ ω, X ω*Y ω ∂μ)+t*(∫ ω,E ω ∂μ)+(t/ν)*(∫ ω,K ω*E ω ∂μ)+(∫ ω,I ω*E ω ∂μ) := hInt
    _ ≤ _ := by
      refine (add_le_add (add_le_add (add_le_add ha hb) hc) hie).trans_eq ?_
      ring

omit [IsProbabilityMeasure μ] in
/-- The remainder from the integrable coefficient bound and the probability
of the complement of the good event is of order ε² plus the specified
quadratic remainder. -/
theorem contraction_remainder_le {ε A t k b : ℝ}
    (hA : 0≤A) (hb : 0≤b) :
    2*ε*A*(t*(1+k)+Real.sqrt b)≤
      (ε^2+3*(t^2*(1+k^2)+b))*A := by
  have hr := Real.sq_sqrt hb
  have hh : (t*(1+k)+Real.sqrt b)^2≤3*(t^2*(1+k^2)+b) := by
    have he : (t*(1+k)+Real.sqrt b)^2=(t+t*k+Real.sqrt b)^2 := by ring
    rw [he]
    nlinarith only [sq_nonneg (t-t*k),sq_nonneg (t-Real.sqrt b),
      sq_nonneg (t*k-Real.sqrt b),hr]
  have h := mul_le_mul_of_nonneg_right (show 2*ε*(t*(1+k)+Real.sqrt b)≤
    ε^2+3*(t^2*(1+k^2)+b) by nlinarith only [hh,sq_nonneg (ε-(t*(1+k)+Real.sqrt b))]) hA
  linarith only [h]

omit [IsProbabilityMeasure μ] in
/-- Explicit contraction factor for Step 5. Only the constants in the
deterministic local estimate and the mean flux estimate enter this factor. -/
theorem adjoint_contraction_closing {gL gQ gR F ε A R C C₀ : ℝ}
    (hL : 0≤gL) (hLQ : gL≤gQ) (hQR : gQ≤gR)
    (hA : 0≤A) (hR : 0≤R) (hC₀ : 0<C₀)
    (hcut : gQ/8≤2*F+4*(gQ-gL))
    (hF : F≤C*Real.sqrt gL*Real.sqrt (8*C₀*(gQ-gL)+4*A*ε^2)+
      (ε^2+3*R)*A) :
    let D := 128*C^2*8*C₀+32
    gL≤ D/(D+1/2)*gR+
      (512*C^2+48)/(D+1/2)*(ε^2+R)*A := by
  dsimp
  let D := 128*C^2*8*C₀+32
  have hD : 0<D := by dsimp [D]; positivity
  have hN : 0≤512*C^2+48 := by positivity
  have hx : 0≤8*C₀*(gQ-gL)+4*A*ε^2 :=
    add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hLQ))
      (mul_nonneg (by positivity) (sq_nonneg _))
  have hYoung := mul_sqrt_mul_sqrt_le hL hx (C:=16*C)
  have h₁ : gL≤16*C*Real.sqrt gL*Real.sqrt (8*C₀*(gQ-gL)+4*A*ε^2)+
      16*(ε^2+3*R)*A+32*(gQ-gL) := by linarith only [hcut,hF,hLQ]
  have h₂ : gL/2≤D*(gQ-gL)+(512*C^2+48)*(ε^2+R)*A := by
    have h := le_trans h₁ (add_le_add (add_le_add hYoung (le_refl _)) (le_refl _))
    dsimp [D]
    have h₄ : 0≤32*ε^2*A := by positivity
    have h₅ : 0≤512*C^2*R*A := by positivity
    nlinarith only [h,h₄,h₅]
  have h₃ := h₂.trans (add_le_add (mul_le_mul_of_nonneg_left (sub_le_sub_right hQR gL) hD.le) (le_refl _))
  have hden : 0<D+1/2 := by linarith
  have hh : gL≤ (D*gR+(512*C^2+48)*(ε^2+R)*A)/(D+1/2) := by
    rw [le_div_iff₀ hden]
    linarith only [h₃]
  change gL≤D/(D+1/2)*gR+(512*C^2+48)/(D+1/2)*(ε^2+R)*A
  exact hh.trans_eq (by ring)

end OrientedLines
