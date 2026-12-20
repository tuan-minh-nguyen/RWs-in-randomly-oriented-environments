module

public import OrientedLines.Discrete.AdjointFluxPairing
public import OrientedLines.Analysis.Contraction
public import OrientedLines.Analysis.GaussianQuadratic
/-! # The pointwise and averaged cutoff-energy estimates of Step 5. -/

@[expose] public section

namespace OrientedLines.Discrete.Box
open Finset MeasureTheory
variable {d : ℕ} (U : Box d)

theorem edgeInner_cutoff_nonneg_le (η F : Site d→Fin d→ℝ)
    (hη : ∀ e∈U.edges,0≤η e.1 e.2∧η e.1 e.2≤1) :
    0≤U.edgeInner (fun x i=>η x i*F x i) F ∧
      U.edgeInner (fun x i=>η x i*F x i) F≤U.edgeInner F F := by
  unfold edgeInner
  constructor
  · apply div_nonneg _ (Nat.cast_nonneg _)
    apply Finset.sum_nonneg
    intro e he
    rw [show U.edgeWeight e.1 e.2*(η e.1 e.2*F e.1 e.2)*F e.1 e.2=
      U.edgeWeight e.1 e.2*η e.1 e.2*(F e.1 e.2)^2 by ring]
    exact mul_nonneg (mul_nonneg (U.edgeWeight_pos e.1 e.2).le (hη e he).1) (sq_nonneg _)
  · apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply Finset.sum_le_sum
    intro e he
    have hh := mul_le_mul_of_nonneg_right (hη e he).2
      (mul_nonneg (U.edgeWeight_pos e.1 e.2).le (sq_nonneg (F e.1 e.2)))
    calc
      _ = η e.1 e.2*(U.edgeWeight e.1 e.2*(F e.1 e.2)^2) := by ring
      _ ≤ _ := hh
      _ = _ := by ring

theorem edgeInner_cutoff_comparison (η F G : Site d→Fin d→ℝ)
    (hη : ∀ e∈U.edges,0≤η e.1 e.2∧η e.1 e.2≤1) :
    U.edgeInner (fun x i=>η x i*G x i) G≤
      2*U.edgeInner (fun x i=>η x i*F x i) F+2*U.edgeInner (F-G) (F-G) := by
  unfold edgeInner
  rw [←mul_div_assoc,←mul_div_assoc,←add_div,Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro e he
  have h₁ : (G e.1 e.2)^2≤2*(F e.1 e.2)^2+2*(F e.1 e.2-G e.1 e.2)^2 := by
    nlinarith [sq_nonneg (2*F e.1 e.2-G e.1 e.2)]
  have h₂ := mul_le_mul_of_nonneg_left h₁ (mul_nonneg (U.edgeWeight_pos e.1 e.2).le (hη e he).1)
  have h₃ := mul_le_mul_of_nonneg_right (hη e he).2
    (mul_nonneg (U.edgeWeight_pos e.1 e.2).le (sq_nonneg (F e.1 e.2-G e.1 e.2)))
  simp only [Pi.sub_apply]
  nlinarith only [h₂,h₃]

/-- The cutoff energy of a corrector is integrable and measurable without
making a measurable choice of the additive constant in that corrector. -/
theorem integrable_cutoff_corrector_energy
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hsize : ∀ i,0<U.size i) (hU : 0<U.volume) {ν : ℝ} (hν : 0<ν)
    {κ : Ω→Site d→Fin d→Fin d→ℝ}
    (hκm : ∀ x i j,Measurable fun ω=>κ ω x i j)
    (hκ4 : ∀ x i j,MemLp (fun ω=>κ ω x i j) 4 μ)
    (P : Datum d) (z : Ω→Site d→ℝ)
    (hz : ∀ ω,let Z := U.minimiser hU (fun _ _=>hν) (κ ω) P
      ∀ e∈U.edges,grad (z ω) e.1 e.2=(U.residual (fun _ _=>ν) (κ ω) Z-Z.1) e.1 e.2)
    (η : Site d→Fin d→ℝ) (hη : ∀ e∈U.edges,0≤η e.1 e.2∧η e.1 e.2≤1) :
    Integrable (fun ω=>ν*U.edgeInner (fun x i=>η x i*grad (z ω) x i) (grad (z ω))) μ := by
  have hE := U.memLp_corrector_energy_two hsize hU hν hκm hκ4 P z hz
  have hmeas : Measurable (fun ω=>ν*U.edgeInner (fun x i=>η x i*grad (z ω) x i) (grad (z ω))) := by
    unfold edgeInner
    apply Measurable.const_mul
    apply Measurable.div_const
    apply Finset.measurable_sum _
    intro e he
    have h := U.measurable_corrector_grad_apply hU hν hκm P z hz he
    exact (measurable_const.mul (measurable_const.mul h)).mul h
  apply (hE.integrable (by norm_num)).mono' hmeas.aestronglyMeasurable
  apply Filter.Eventually.of_forall
  intro ω
  have h := U.edgeInner_cutoff_nonneg_le η (grad (z ω)) hη
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg hν.le h.1)]
  exact mul_le_mul_of_nonneg_left h.2 hν.le

end OrientedLines.Discrete.Box

namespace OrientedLines.Discrete.Partition
open Finset MeasureTheory
variable {d : ℕ} {U : Box d} (P : Partition U)

/-- The pointwise cutoff energy comparison from Step 5, with the actual
local and global corrector gradients. -/
theorem sum_cutoff_energy_le (hsize : ∀ i,0<U.size i) (hU : 0<U.volume)
    {ν : ℝ} (hν : 0<ν) (κ : Site d→Fin d→Fin d→ℝ)
    (X : Datum d) (z : Site d→ℝ) (w : P.Index→Site d→ℝ)
    (hz : let Z := U.minimiser hU (fun _ _=>hν) κ X
      ∀ e∈U.edges,grad z e.1 e.2=(U.residual (fun _ _=>ν) κ Z-Z.1) e.1 e.2)
    (hw : ∀ k : P.Index,let B := P.cell k
      let W := B.minimiser (P.cell_volume_pos k) (fun _ _=>hν) κ X
      ∀ e∈B.edges,grad (w k) e.1 e.2=(B.residual (fun _ _=>ν) κ W-W.1) e.1 e.2)
    (η : Site d→Fin d→ℝ) (hη : ∀ e∈U.edges,0≤η e.1 e.2∧η e.1 e.2≤1) :
    (∑ k : P.Index,P.cellFraction k*(ν*(P.cell k).edgeInner
      (fun x i=>η x i*grad (w k) x i) (grad (w k))))≤
      2*(ν*U.edgeInner (fun x i=>η x i*grad z x i) (grad z))+
      4*((∑ k : P.Index,P.cellFraction k*(ν*(P.cell k).edgeInner (grad (w k)) (grad (w k))))-
        ν*U.edgeInner (grad z) (grad z)) := by
  let E := fun k : P.Index=>ν*(P.cell k).edgeInner (grad (w k)) (grad (w k))
  let E₀ := ν*U.edgeInner (grad z) (grad z)
  let A := fun k : P.Index=>ν*(P.cell k).edgeInner (fun x i=>η x i*grad z x i) (grad z)
  let B := fun k : P.Index=>ν*(P.cell k).edgeInner (grad z-grad (w k)) (grad z-grad (w k))
  have hfrac (k : P.Index) : 0≤P.cellFraction k := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hcomp := P.sum_adjoint_grad_comparison hU hν κ X.1 X.2 z w hz hw
  have hE : ∀ k,E k=(P.cell k).coarseForm (fun _ _=>ν) κ X.1 X.2-2*∑ i,X.1 i*X.2 i :=
    fun k=>(P.cell k).corrector_energy_eq_coarseDefect (P.cell_size_pos k) (P.cell_volume_pos k) hν κ X (w k) (hw k)
  have hE₀ : E₀=U.coarseForm (fun _ _=>ν) κ X.1 X.2-2*∑ i,X.1 i*X.2 i :=
    U.corrector_energy_eq_coarseDefect hsize hU hν κ X z hz
  have hdiff : (∑ k,P.cellFraction k*E k)-E₀=
      (∑ k,P.cellFraction k*(P.cell k).coarseForm (fun _ _=>ν) κ X.1 X.2)-U.coarseForm (fun _ _=>ν) κ X.1 X.2 := by
    simp_rw [hE,hE₀,mul_sub,Finset.sum_sub_distrib,←Finset.sum_mul,P.sum_cellFraction hsize,one_mul]
    ring
  rw [←hdiff] at hcomp
  change _≤2*(ν*U.edgeInner (fun x i=>η x i*grad z x i) (grad z))+4*((∑ k,P.cellFraction k*E k)-E₀)
  calc
    _ ≤ ∑ k : P.Index,P.cellFraction k*(2*A k+2*B k) := by
      apply Finset.sum_le_sum
      intro k _
      apply mul_le_mul_of_nonneg_left _ (hfrac k)
      have hh := mul_le_mul_of_nonneg_left ((P.cell k).edgeInner_cutoff_comparison η (grad z) (grad (w k))
        (fun e he=>hη e (P.cell_edges_subset k he))) hν.le
      dsimp [A,B]
      linarith only [hh]
    _ = 2*(∑ k,P.cellFraction k*A k)+2*(∑ k,P.cellFraction k*B k) := by
      rw [Finset.mul_sum,Finset.mul_sum,←Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _=>by ring
    _ ≤ _ := by
      have hA : (∑ k,P.cellFraction k*A k)=ν*U.edgeInner (fun x i=>η x i*grad z x i) (grad z) := by
        rw [← P.sum_cells_edgeInner (fun x i=>η x i*grad z x i) (grad z),Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _=>by unfold A cellFraction; ring
      rw [hA]
      change _≤2*_+4*((∑ k,P.cellFraction k*E k)-E₀)
      change (∑ k,P.cellFraction k*B k)≤_ at hcomp
      linarith only [hcomp]

/-- Equation (cutoff.energy). The selected central cells are exactly those
where the edge cutoff equals one. Their volume fraction is supplied by the
rectangular geometry. -/
theorem integral_cutoff_energy_comparison
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    (hsize : ∀ i,0<U.size i) (hU : 0<U.volume)
    {ν g r : ℝ} (hν : 0<ν) {κ : Ω→Site d→Fin d→Fin d→ℝ}
    (hκm : ∀ x i j,Measurable fun ω=>κ ω x i j)
    (hκ4 : ∀ x i j,MemLp (fun ω=>κ ω x i j) 4 μ)
    (X : Datum d) (z : Ω→Site d→ℝ) (w : P.Index→Ω→Site d→ℝ)
    (hz : ∀ ω,let Z := U.minimiser hU (fun _ _=>hν) (κ ω) X
      ∀ e∈U.edges,grad (z ω) e.1 e.2=(U.residual (fun _ _=>ν) (κ ω) Z-Z.1) e.1 e.2)
    (hw : ∀ k ω,let B := P.cell k
      let W := B.minimiser (P.cell_volume_pos k) (fun _ _=>hν) (κ ω) X
      ∀ e∈B.edges,grad (w k ω) e.1 e.2=(B.residual (fun _ _=>ν) (κ ω) W-W.1) e.1 e.2)
    (η : Site d→Fin d→ℝ) (hη : ∀ e∈U.edges,0≤η e.1 e.2∧η e.1 e.2≤1)
    (S : Finset P.Index) (hS : ∀ k∈S,∀ e∈(P.cell k).edges,η e.1 e.2=1)
    (hg : 0≤g) (hr : r≤∑ k∈S,P.cellFraction k)
    (hstationary : ∀ k,(∫ ω,ν*(P.cell k).edgeInner (grad (w k ω)) (grad (w k ω)) ∂μ)=g) :
    r*g≤2*(∫ ω,ν*U.edgeInner (fun x i=>η x i*grad (z ω) x i) (grad (z ω)) ∂μ)+
      4*(g-(∫ ω,ν*U.edgeInner (grad (z ω)) (grad (z ω)) ∂μ)) := by
  let E := fun ω=>ν*U.edgeInner (grad (z ω)) (grad (z ω))
  let F := fun ω=>ν*U.edgeInner (fun x i=>η x i*grad (z ω) x i) (grad (z ω))
  let Eₖ := fun (k : P.Index) ω=>ν*(P.cell k).edgeInner (grad (w k ω)) (grad (w k ω))
  let Fₖ := fun (k : P.Index) ω=>ν*(P.cell k).edgeInner (fun x i=>η x i*grad (w k ω) x i) (grad (w k ω))
  have hEi : Integrable E μ := (U.memLp_corrector_energy_two hsize hU hν hκm hκ4 X z hz).integrable (by norm_num)
  have hFi : Integrable F μ := U.integrable_cutoff_corrector_energy hsize hU hν hκm hκ4 X z hz η hη
  have hEki (k : P.Index) : Integrable (Eₖ k) μ :=
    ((P.cell k).memLp_corrector_energy_two (P.cell_size_pos k) (P.cell_volume_pos k) hν hκm hκ4 X (w k) (hw k)).integrable (by norm_num)
  have hFki (k : P.Index) : Integrable (Fₖ k) μ :=
    (P.cell k).integrable_cutoff_corrector_energy (P.cell_size_pos k) (P.cell_volume_pos k) hν hκm hκ4 X (w k) (hw k) η
      (fun e he=>hη e (P.cell_edges_subset k he))
  have hfrac (k : P.Index) : 0≤P.cellFraction k := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  let A := fun ω=>∑ k : P.Index,P.cellFraction k*Eₖ k ω
  let B := fun ω=>∑ k : P.Index,P.cellFraction k*Fₖ k ω
  have hAi : Integrable A μ := integrable_finsetSum _ fun k _=>(hEki k).const_mul _
  have hBi : Integrable B μ := integrable_finsetSum _ fun k _=>(hFki k).const_mul _
  have hI := integral_mono hBi ((hFi.const_mul 2).add ((hAi.sub hEi).const_mul 4))
    (fun ω=>P.sum_cutoff_energy_le hsize hU hν (κ ω) X (z ω) (fun k=>w k ω) (hz ω) (fun k=>hw k ω) η hη)
  change (∫ ω,B ω ∂μ)≤∫ ω,2*F ω+4*(A ω-E ω) ∂μ at hI
  have hR : Integrable (fun ω=>4*(A ω-E ω)) μ := (hAi.sub hEi).const_mul 4
  rw [integral_add (hFi.const_mul 2) hR] at hI
  rw [integral_const_mul 2 F,integral_const_mul 4 (fun ω=>A ω-E ω),integral_sub hAi hEi] at hI
  change ∀ k,(∫ ω,Eₖ k ω ∂μ)=g at hstationary
  have hA : (∫ ω,A ω ∂μ)=g := by
    unfold A
    rw [integral_finsetSum _ (fun k _=>(hEki k).const_mul _)]
    simp_rw [integral_const_mul,hstationary,←Finset.sum_mul,P.sum_cellFraction hsize,one_mul]
  have hFknn (k : P.Index) (ω : Ω) : 0≤Fₖ k ω :=
    mul_nonneg hν.le ((P.cell k).edgeInner_cutoff_nonneg_le η (grad (w k ω))
      (fun e he=>hη e (P.cell_edges_subset k he))).1
  have hFk (k : P.Index) (hk : k∈S) : ∀ ω,Fₖ k ω=Eₖ k ω := by
    intro ω
    unfold Fₖ Eₖ
    congr 1
    apply (P.cell k).edgeInner_congr_left
    intro e he
    rw [hS k hk e he,one_mul]
  have hB : r*g≤∫ ω,B ω ∂μ := by
    unfold B
    rw [integral_finsetSum _ (fun k _=>(hFki k).const_mul _)]
    simp_rw [integral_const_mul]
    calc
      _ ≤ (∑ k∈S,P.cellFraction k)*g := mul_le_mul_of_nonneg_right hr hg
      _ = ∑ k∈S,P.cellFraction k*(∫ ω,Fₖ k ω ∂μ) := by
        rw [Finset.sum_mul]
        apply Finset.sum_congr rfl
        intro k hk
        rw [show Fₖ k=Eₖ k from funext (hFk k hk),hstationary k]
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun k _ _=>
        mul_nonneg (hfrac k) (integral_nonneg (hFknn k)))
  rw [hA] at hI
  exact hB.trans hI

end OrientedLines.Discrete.Partition
