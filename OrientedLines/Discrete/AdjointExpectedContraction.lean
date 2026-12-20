module

public import OrientedLines.Discrete.AdjointCutoffEnergy
public import OrientedLines.Analysis.AdjointExpected

/-! # Expected adjoint contraction

The full probabilistic conclusion of Proposition 4.1 from the deterministic
local flux bound, central-cell geometry and stationarity.
-/

@[expose] public section

open MeasureTheory Finset
open scoped ENNReal Matrix

namespace OrientedLines.Discrete.Partition
variable {d : ℕ} {U : Box d} (P : Partition U)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Monotonicity of the expected adjoint corrector energy under gluing. -/
theorem integral_corrector_energy_le_cell_mean
    (hsize : ∀ i,0<U.size i) (hU : 0<U.volume)
    {ν g : ℝ} (hν : 0<ν) {κ : Ω→Site d→Fin d→Fin d→ℝ}
    (hκm : ∀ x i j,Measurable fun ω=>κ ω x i j)
    (hκ2 : ∀ x i j,MemLp (fun ω=>κ ω x i j) 2 μ)
    (X : Datum d) (z : Ω→Site d→ℝ) (w : P.Index→Ω→Site d→ℝ)
    (hz : ∀ ω,let Z := U.minimiser hU (fun _ _=>hν) (κ ω) X
      ∀ e∈U.edges,grad (z ω) e.1 e.2=(U.residual (fun _ _=>ν) (κ ω) Z-Z.1) e.1 e.2)
    (hw : ∀ k ω,let B := P.cell k
      let W := B.minimiser (P.cell_volume_pos k) (fun _ _=>hν) (κ ω) X
      ∀ e∈B.edges,grad (w k ω) e.1 e.2=(B.residual (fun _ _=>ν) (κ ω) W-W.1) e.1 e.2)
    (hstationary : ∀ k,(∫ ω,ν*(P.cell k).edgeInner (grad (w k ω)) (grad (w k ω)) ∂μ)=g) :
    (∫ ω,ν*U.edgeInner (grad (z ω)) (grad (z ω)) ∂μ)≤g := by
  let E := fun ω=>ν*U.edgeInner (grad (z ω)) (grad (z ω))
  let Eₖ := fun (k : P.Index) ω=>ν*(P.cell k).edgeInner (grad (w k ω)) (grad (w k ω))
  let A := fun ω=>∑ k : P.Index,P.cellFraction k*Eₖ k ω
  have hEi : Integrable E μ := U.integrable_corrector_energy hsize hU hν hκm hκ2 X z hz
  have hEki (k : P.Index) : Integrable (Eₖ k) μ :=
    (P.cell k).integrable_corrector_energy (P.cell_size_pos k) (P.cell_volume_pos k) hν hκm hκ2 X (w k) (hw k)
  have hAi : Integrable A μ := integrable_finsetSum _ fun k _=>(hEki k).const_mul _
  have hp (ω : Ω) : E ω≤A ω := by
    have hcomp := P.sum_adjoint_grad_comparison hU hν (κ ω) X.1 X.2 (z ω) (fun k=>w k ω) (hz ω) (fun k=>hw k ω)
    have hn : 0≤∑ k : P.Index,P.cellFraction k*(ν*(P.cell k).edgeInner
      (grad (z ω)-grad (w k ω)) (grad (z ω)-grad (w k ω))) :=
      Finset.sum_nonneg fun k _=>mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
        (mul_nonneg hν.le ((P.cell k).edgeInner_self_nonneg _))
    have hE : ∀ k,Eₖ k ω=(P.cell k).coarseForm (fun _ _=>ν) (κ ω) X.1 X.2-2*∑ i,X.1 i*X.2 i :=
      fun k=>(P.cell k).corrector_energy_eq_coarseDefect (P.cell_size_pos k) (P.cell_volume_pos k) hν (κ ω) X (w k ω) (hw k ω)
    have hE₀ : E ω=U.coarseForm (fun _ _=>ν) (κ ω) X.1 X.2-2*∑ i,X.1 i*X.2 i :=
      U.corrector_energy_eq_coarseDefect hsize hU hν (κ ω) X (z ω) (hz ω)
    unfold A
    simp_rw [hE,hE₀,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,P.sum_cellFraction hsize,one_mul]
    linarith only [hcomp,hn]
  have hI := integral_mono hEi hAi hp
  change ∀ k,(∫ ω,Eₖ k ω ∂μ)=g at hstationary
  have hA : (∫ ω,A ω ∂μ)=g := by
    unfold A
    rw [integral_finsetSum _ (fun k _=>(hEki k).const_mul _)]
    simp_rw [integral_const_mul,hstationary,←Finset.sum_mul,P.sum_cellFraction hsize,one_mul]
  rwa [hA] at hI

/-- Proposition 4.1, after the deterministic local estimate and the central
cell geometry have been supplied. All stochastic and variational quantities
are the actual corrector energies and finite-cell fluxes. -/
theorem expected_adjoint_contraction_of_local_estimate
    (hsize : ∀ i,0<U.size i) (hU : 0<U.volume)
    {ν C₀ C ε gQ gR t : ℝ} (hν : 0<ν) (hC₀ : 0<C₀) (hC : 0≤C) (hε : 0≤ε) (ht : 0≤t)
    {κ : Ω→Site d→Fin d→Fin d→ℝ}
    (hκm : ∀ x i j,Measurable fun ω=>κ ω x i j)
    (hκ2 : ∀ x i j,MemLp (fun ω=>κ ω x i j) 2 μ)
    (hκ : ∀ ω x i j,κ ω x i j= -κ ω x j i)
    (s p : Fin d→ℝ) (hs : ∀ i,0<s i)
    (G : Set Ω) (hG : MeasurableSet G)
    (hupper : ∀ ω∈G,∀ k (p q : Fin d→ℝ),(P.cell k).coarseForm (fun _ _=>ν) (κ ω) p q≤
      C₀*(∑ i,(s i*p i^2+(s i)⁻¹*q i^2)))
    (hD : ∀ k : P.Index,MemLp (fun ω=>‖((P.cell k).normalizedCoarseMatrix
      (P.cell_volume_pos k) hν (κ ω) s-1).toEuclideanLin.toContinuousLinearMap‖) 2 μ)
    (hεQ : ∀ k : P.Index,(∫ ω,‖((P.cell k).normalizedCoarseMatrix
      (P.cell_volume_pos k) hν (κ ω) s-1).toEuclideanLin.toContinuousLinearMap‖^2 ∂μ)≤ε^2)
    (z : Ω→Site d→ℝ) (w : P.Index→Ω→Site d→ℝ)
    (hz : ∀ ω,let Z := U.minimiser hU (fun _ _=>hν) (κ ω) (datumEquiv d (Box.normalizationWeight s*Sum.elim p p))
      ∀ e∈U.edges,grad (z ω) e.1 e.2=(U.residual (fun _ _=>ν) (κ ω) Z-Z.1) e.1 e.2)
    (hw : ∀ k ω,let B := P.cell k
      let W := B.minimiser (P.cell_volume_pos k) (fun _ _=>hν) (κ ω) (datumEquiv d (Box.normalizationWeight s*Sum.elim p p))
      ∀ e∈B.edges,grad (w k ω) e.1 e.2=(B.residual (fun _ _=>ν) (κ ω) W-W.1) e.1 e.2)
    (hstationary : ∀ k : P.Index,(∫ ω,ν*(P.cell k).edgeInner (grad (w k ω)) (grad (w k ω)) ∂μ)=gQ)
    (hQR : gQ≤gR)
    (η : Site d→Fin d→ℝ) (hη : ∀ e∈U.edges,0≤η e.1 e.2∧η e.1 e.2≤1)
    (S : Finset P.Index) (hS : ∀ k∈S,∀ e∈(P.cell k).edges,η e.1 e.2=1)
    (hvol : 1/8≤∑ k∈S,P.cellFraction k)
    (K : Ω→ℝ) (hK : MemLp K 2 μ) (hKn : ∀ ω,0≤K ω)
    (hlocal : ∀ ω∈G,ν*U.edgeInner (fun x i=>η x i*grad (z ω) x i) (grad (z ω))≤
      C*Real.sqrt (ν*U.edgeInner (grad (z ω)) (grad (z ω)))*
        Real.sqrt (∑ k : P.Index,P.cellFraction k*(∑ i,(s i)⁻¹*
          ((P.cell k).edgeMean ((P.cell k).adjointFlux ν (κ ω) (z ω)) i)^2))+
      t*(1+K ω/ν)*(ν*U.edgeInner (grad (z ω)) (grad (z ω)))) :
    let D := 128*C^2*8*C₀+32
    let R := t^2*(1+(Real.sqrt (∫ ω,K ω^2 ∂μ)/ν)^2)+(μ Gᶜ).toReal
    (∫ ω,ν*U.edgeInner (grad (z ω)) (grad (z ω)) ∂μ)≤
      D/(D+1/2)*gR+(512*C^2+48)/(D+1/2)*(ε^2+R)*(∑ i,p i^2) := by
  let X := datumEquiv d (Box.normalizationWeight s*Sum.elim p p)
  let A := ∑ i,p i^2
  let E := fun ω=>ν*U.edgeInner (grad (z ω)) (grad (z ω))
  let F := fun ω=>ν*U.edgeInner (fun x i=>η x i*grad (z ω) x i) (grad (z ω))
  let H := G.indicator (fun ω=>∑ k : P.Index,P.cellFraction k*(∑ i,(s i)⁻¹*
          ((P.cell k).edgeMean ((P.cell k).adjointFlux ν (κ ω) (z ω)) i)^2))
  let gL := ∫ ω,E ω ∂μ
  let k := Real.sqrt (∫ ω,K ω^2 ∂μ)/ν
  let R := t^2*(1+k^2)+(μ Gᶜ).toReal
  have hA : 0≤A := Finset.sum_nonneg fun i _=>sq_nonneg _
  have hEn (ω : Ω) : 0≤E ω := mul_nonneg hν.le (U.edgeInner_self_nonneg _)
  have hL : 0≤gL := integral_nonneg hEn
  have hLQ : gL≤gQ := P.integral_corrector_energy_le_cell_mean hsize hU hν hκm hκ2 X z w hz hw hstationary
  have hgQ : 0≤gQ := hL.trans hLQ
  have hE := P.memLp_corrector_energy_two_of_cells hsize hU hν hκm s p hs hD z w hz hw
  have hF := U.integrable_cutoff_corrector_energy hsize hU hν hκm hκ2 X z hz η hη
  have hH := P.integrable_and_integral_meanFlux_on_good_le hsize hU hν hC₀ hκm hκ2 hκ s p hs G hG hupper hD hεQ z w hz hw hstationary
  change Integrable H μ ∧ (∫ ω,H ω ∂μ)≤8*C₀*(gQ-gL)+4*A*ε^2 at hH
  have hHn (ω : Ω) : 0≤H ω := Set.indicator_nonneg (fun ω _=>Finset.sum_nonneg fun k _=>
    mul_nonneg (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (Finset.sum_nonneg fun i _=>mul_nonneg (inv_nonneg.mpr (hs i).le) (sq_nonneg _))) _
  have hbad (ω : Ω) (_ : ω∉G) : F ω≤E ω :=
    mul_le_mul_of_nonneg_left (U.edgeInner_cutoff_nonneg_le η (grad (z ω)) hη).2 hν.le
  have hgood (ω : Ω) (hω : ω∈G) : F ω≤C*Real.sqrt (E ω)*Real.sqrt (H ω)+t*(1+K ω/ν)*E ω := by
    unfold H
    rw [Set.indicator_of_mem hω]
    exact hlocal ω hω
  have hI := _root_.OrientedLines.integral_local_flux_bound hE hF hH.1 hK hEn hHn hKn G hG hC ht hν hgood hbad
  have hsec := P.integral_corrector_energy_sq_le hsize hU hν hκm s p hs hD hεQ z w hz hw
  change (∫ ω,(E ω)^2 ∂μ)≤4*A^2*ε^2 at hsec
  have hsec' : Real.sqrt (∫ ω,(E ω)^2 ∂μ)≤2*ε*A := by
    apply (Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩)
    convert hsec using 1 <;> ring
  have hk : 0≤k := div_nonneg (Real.sqrt_nonneg _) hν.le
  have hb : 0≤(μ Gᶜ).toReal := ENNReal.toReal_nonneg
  have hR : 0≤R := by dsimp [R]; positivity
  have hrem := _root_.OrientedLines.contraction_remainder_le (ε:=ε) (t:=t) (k:=k) hA hb
  have hFi : (∫ ω,F ω ∂μ)≤C*Real.sqrt gL*Real.sqrt (8*C₀*(gQ-gL)+4*A*ε^2)+(ε^2+3*R)*A := by
    refine hI.trans ?_
    change C*Real.sqrt gL*Real.sqrt (∫ ω,H ω ∂μ)+Real.sqrt (∫ ω,E ω^2 ∂μ)*
      (t*(1+k)+Real.sqrt ((μ Gᶜ).toReal))≤_
    exact add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hH.2) (by positivity))
      ((mul_le_mul_of_nonneg_right hsec' (by positivity)).trans hrem)
  have hcut := P.integral_cutoff_energy_comparison hsize hU hν hκm hκ2 X z w hz hw η hη S hS hgQ hvol hstationary
  have hcut' : gQ/8≤2*(∫ ω,F ω ∂μ)+4*(gQ-gL) := by convert hcut using 1; ring
  exact _root_.OrientedLines.adjoint_contraction_closing hL hLQ hQR hA hR hC₀ hcut' hFi

end OrientedLines.Discrete.Partition
