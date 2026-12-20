module

public import OrientedLines.Discrete.AdjointLocalScaled
public import OrientedLines.Discrete.ContractionGood
public import OrientedLines.Discrete.AlignedGoodEvent
public import OrientedLines.Discrete.MaxPlaquette
public import OrientedLines.Discrete.CellTranslation

/-! # Expected adjoint contraction on the aligned partition. -/

@[expose] public section

namespace OrientedLines.Discrete.Box
open Finset MeasureTheory Matrix
open scoped Matrix ENNReal

variable {d : ℕ} (U : Box d)

/-- A choice of the adjoint corrector; all uses depend only on its gradient
on the cell. -/
noncomputable def adjointCorrector (hsize : ∀ i,0<U.size i) (hU : 0<U.volume)
    {ν : ℝ} (hν : 0<ν) (κ : Site d→Fin d→Fin d→ℝ) (P : Datum d) : Site d→ℝ :=
  (U.exists_adjoint_corrector hsize hU hν κ P).choose

theorem adjointCorrector_grad (hsize : ∀ i,0<U.size i) (hU : 0<U.volume)
    {ν : ℝ} (hν : 0<ν) (κ : Site d→Fin d→Fin d→ℝ) (P : Datum d) :
    let Z := U.minimiser hU (fun _ _=>hν) κ P
    ∀ e∈U.edges,grad (U.adjointCorrector hsize hU hν κ P) e.1 e.2=(U.residual (fun _ _=>ν) κ Z-Z.1) e.1 e.2 :=
  (U.exists_adjoint_corrector hsize hU hν κ P).choose_spec.1

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- The expected normalized adjoint energy g_U of Proposition 4.1. -/
noncomputable def expectedAdjointEnergy (hU : 0<U.volume)
    {ν : ℝ} (hν : 0<ν) (κ : Ω→Site d→Fin d→Fin d→ℝ) (s p : Fin d→ℝ) (μ : Measure Ω) : ℝ :=
  ∫ ω, (Sum.elim p p) ⬝ᵥ ((U.normalizedCoarseMatrix hU hν (κ ω) s-1) *ᵥ Sum.elim p p) ∂μ

omit [IsProbabilityMeasure μ] in
theorem expectedAdjointEnergy_eq_integral (hsize : ∀ i,0<U.size i) (hU : 0<U.volume)
    {ν : ℝ} (hν : 0<ν) (κ : Ω→Site d→Fin d→Fin d→ℝ) (s p : Fin d→ℝ) (hs : ∀ i,0<s i) :
    let X := datumEquiv d (normalizationWeight s*Sum.elim p p)
    U.expectedAdjointEnergy hU hν κ s p μ=
    ∫ ω,ν*U.edgeInner (grad (U.adjointCorrector hsize hU hν (κ ω) X))
      (grad (U.adjointCorrector hsize hU hν (κ ω) X)) ∂μ := by
  dsimp [expectedAdjointEnergy]
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun ω=>
    (U.normalizedCoarseMatrix_corrector_energy hsize hU hν (κ ω) s p hs _
      (U.adjointCorrector_grad hsize hU hν (κ ω) _)).symm

theorem expectedAdjointEnergy_eq_of_size_eq (V : Box d)
    (hsize : ∀ i,0<U.size i) (hvsize : ∀ i,0<V.size i) (hU : 0<U.volume) (hV : 0<V.volume)
    (hUV : U.size=V.size) {ν : ℝ} (hν : 0<ν) (κ : Ω→Site d→Fin d→Fin d→ℝ)
    (τ : Site d→Ω≃ᵐ Ω) (hτ : ∀ a,MeasurePreserving (τ a) μ μ)
    (hκ : ∀ a ω x i j,κ ω (siteShift a x) i j=κ (τ a ω) x i j)
    (s p : Fin d→ℝ) (hs : ∀ i,0<s i) :
    V.expectedAdjointEnergy hV hν κ s p μ=U.expectedAdjointEnergy hU hν κ s p μ := by
  rw [V.expectedAdjointEnergy_eq_integral hvsize hV hν κ s p hs,
    U.expectedAdjointEnergy_eq_integral hsize hU hν κ s p hs]
  exact U.integral_corrector_energy_eq_of_size_eq V hsize hU hV hUV hν κ τ hτ hκ _
    (fun ω=>U.adjointCorrector hsize hU hν (κ ω) _)
    (fun ω=>V.adjointCorrector hvsize hV hν (κ ω) _)
    (fun ω=>U.adjointCorrector_grad hsize hU hν (κ ω) _)
    (fun ω=>V.adjointCorrector_grad hvsize hV hν (κ ω) _)

/-- Expected energy is subadditive under a partition, expressed directly
as the normalized quadratic energy. -/
theorem expectedAdjointEnergy_le_of_equal_cells (hsize : ∀ i,0<U.size i)
    (hU : 0<U.volume) (P : Partition U) (V : Box d) (hvsize : ∀ i,0<V.size i)
    (hV : 0<V.volume) (hUV : ∀ k,V.size=(P.cell k).size)
    {ν : ℝ} (hν : 0<ν) (κ : Ω→Site d→Fin d→Fin d→ℝ)
    (hκm : ∀ x i j,Measurable fun ω=>κ ω x i j)
    (hκ2 : ∀ x i j,MemLp (fun ω=>κ ω x i j) 2 μ)
    (τ : Site d→Ω≃ᵐ Ω) (hτ : ∀ a,MeasurePreserving (τ a) μ μ)
    (hκ : ∀ a ω x i j,κ ω (siteShift a x) i j=κ (τ a ω) x i j)
    (s p : Fin d→ℝ) (hs : ∀ i,0<s i) :
    U.expectedAdjointEnergy hU hν κ s p μ≤V.expectedAdjointEnergy hV hν κ s p μ := by
  rw [U.expectedAdjointEnergy_eq_integral hsize hU hν κ s p hs]
  let X := datumEquiv d (normalizationWeight s*Sum.elim p p)
  let z := fun ω=>U.adjointCorrector hsize hU hν (κ ω) X
  let w := fun (k : P.Index) ω=>(P.cell k).adjointCorrector (P.cell_size_pos k) (P.cell_volume_pos k) hν (κ ω) X
  apply P.integral_corrector_energy_le_cell_mean hsize hU hν hκm hκ2 X z w
    (fun ω=>U.adjointCorrector_grad hsize hU hν (κ ω) X)
    (fun k ω=>(P.cell k).adjointCorrector_grad (P.cell_size_pos k) (P.cell_volume_pos k) hν (κ ω) X)
  intro k
  rw [←(P.cell k).expectedAdjointEnergy_eq_integral (P.cell_size_pos k) (P.cell_volume_pos k) hν κ s p hs]
  exact V.expectedAdjointEnergy_eq_of_size_eq (P.cell k) hvsize (P.cell_size_pos k) hV (P.cell_volume_pos k)
    (hUV k) hν κ τ hτ hκ s p hs

end OrientedLines.Discrete.Box

namespace OrientedLines.Discrete.Box
open Finset MeasureTheory Matrix
open scoped ENNReal Matrix
variable (U : Box 3)
variable (n b q : Fin 3→ℕ) {a : ℕ} (ha : 0<a)
variable (hn : ∀ i,0<n i) (hb : ∀ i,0<b i) (hq : ∀ i,0<q i)
variable (hsize : ∀ i,U.size i=n i*(4*b i)*(q i*a))
local notation "m" => (fun i=>4*b i)
local notation "hm" => (fun i=>Nat.mul_pos (by decide : 0<4) (hb i))
local notation "r" => (fun i=>q i*a)
local notation "hr" => (fun i=>Nat.mul_pos (hq i) ha)
local notation "S" => U.coarseUniformPartition n m r hn hm hr hsize
local notation "P" => U.fineUniformPartition n m r hn hm hr hsize
local notation "Q" => U.subUniformPartition n m r hn hm hr hsize
local notation "N" => (fun i=>n i*(4*b i)*q i)
local notation "hN" => (fun i=>Nat.mul_pos (Nat.mul_pos (hn i) (hm i)) (hq i))
local notation "hsizeB" => U.contraction_cube_grid_size n m q hsize
local notation "B" => U.uniformPartition N (fun _=>a) hN (fun _=>ha) hsizeB
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

set_option maxHeartbeats 1500000 in
/-- The expected contraction on aligned partitions. The geometric hypotheses
are the side-length inequalities of Proposition 4.1. -/
theorem expected_contraction_aligned
    (hU : 0<U.volume) {ν sbar C C₀ ℓ L β ε : ℝ}
    (hν : 0<ν) (hsbar : 0<sbar) (hC : 1≤C) (hC₀ : 1≤C₀)
    (hℓ : 0≤ℓ) (hL : 0<L) (hℓL : ℓ≤L)
    (hβ : 0≤β) (haβ : (a:ℝ)*β≤ℓ) (hβℓ : β≤ℓ) (hε : 0≤ε)
    (hder : ∀ x,|deriv slabProfile x|≤C) (hder₂ : ∀ x,|deriv (deriv slabProfile) x|≤C)
    (κ : Ω→Site 3→Fin 3→Fin 3→ℝ)
    (hκm : ∀ x i j,Measurable fun ω=>κ ω x i j)
    (hκ2 : ∀ x i j,MemLp (fun ω=>κ ω x i j) 2 μ)
    (hκskew : ∀ ω x i j,κ ω x i j= -κ ω x j i)
    (τ : Site 3→Ω≃ᵐ Ω) (hτ : ∀ t,MeasurePreserving (τ t) μ μ)
    (hκτ : ∀ t ω x i j,κ ω (siteShift t x) i j=κ (τ t ω) x i j)
    (s p : Fin 3→ℝ) (hs : ∀ i,0<s i) (hsν : ∀ i,ν≤s i)
    (hsβ : ∀ i,sbar≤β^2*s i)
    (hsideQ : ∀ i,((q i*a:ℕ):ℝ)^2≤(ℓ^2/sbar)*s i)
    (hsideW : ∀ i,((4*b i*q i*a:ℕ):ℝ)^2≤(L^2/sbar)*s i)
    (hW : ∀ i,L≤β*((4*b i*q i*a:ℕ):ℝ))
    (hweight : ∀ i,s i/((4*b i*q i*a:ℕ):ℝ)^2≤4*sbar/L^2)
    (hratio : ∀ i,((q i*a:ℕ):ℝ)/((4*b i*q i*a:ℕ):ℝ)≤ℓ/L)
    (j₀ : (P).Index)
    (hεD : MemLp (fun ω=>‖(((P).cell j₀).normalizedCoarseMatrix ((P).cell_volume_pos j₀) hν (κ ω) s-1).toEuclideanLin.toContinuousLinearMap‖) 2 μ)
    (hεQ : (∫ ω,‖(((P).cell j₀).normalizedCoarseMatrix ((P).cell_volume_pos j₀) hν (κ ω) s-1).toEuclideanLin.toContinuousLinearMap‖^2 ∂μ)≤ε^2)
    (V : Box 3) {R : ℕ} (hR : 0<R) (hV : 0<V.volume) (hVR : ∀ i,V.size i=R) (hRa : R∣a) :
    let H := 100*C*(1+3*C)*(C₀+1)
    let D := 128*H^2*8*C₀+32
    let T := 54*H+18*C
    let G := U.coarseGoodEvent N hN ha hsizeB ν hν κ s C₀
    let K := fun ω=>U.maxPlaquetteAbs (κ ω)
    let rem := (ℓ/L)^2*(1+(Real.sqrt (∫ ω,K ω^2 ∂μ)/ν)^2)+(μ Gᶜ).toReal
    U.expectedAdjointEnergy hU hν κ s p μ≤
      D/(D+1/2)*V.expectedAdjointEnergy hV hν κ s p μ+
      ((512*H^2+48)/(D+1/2))*(1+T^2)*(ε^2+rem)*(∑ i,p i^2) := by
  let H := 100*C*(1+3*C)*(C₀+1)
  let D := 128*H^2*8*C₀+32
  let T := 54*H+18*C
  let G := U.coarseGoodEvent N hN ha hsizeB ν hν κ s C₀
  let K := fun ω=>U.maxPlaquetteAbs (κ ω)
  let X := datumEquiv 3 (normalizationWeight s*Sum.elim p p)
  have hsizeU : ∀ i,0<U.size i := fun i=>by rw [hsizeB i]; exact Nat.mul_pos (hN i) ha
  have hsizeV : ∀ i,0<V.size i := fun i=>by rw [hVR i]; exact hR
  let z := fun ω=>U.adjointCorrector hsizeU hU hν (κ ω) X
  let w := fun (j : (P).Index) ω=>((P).cell j).adjointCorrector ((P).cell_size_pos j) ((P).cell_volume_pos j) hν (κ ω) X
  let gQ := ((P).cell j₀).expectedAdjointEnergy ((P).cell_volume_pos j₀) hν κ s p μ
  let gR := V.expectedAdjointEnergy hV hν κ s p μ
  have hH : 0≤H := by dsimp [H]; positivity
  have hT : 0≤T := by dsimp [T]; positivity
  have hG : MeasurableSet G := U.measurableSet_coarseGoodEvent N hN ha hsizeB ν hν κ s C₀ hκm
  have hKn (ω : Ω) : 0≤K ω := U.maxPlaquetteAbs_nonneg _
  have hK : MemLp K 2 μ := U.memLp_maxPlaquetteAbs_two hκm hκ2
  have hz (ω : Ω) := U.adjointCorrector_grad hsizeU hU hν (κ ω) X
  have hw (j : (P).Index) (ω : Ω) := ((P).cell j).adjointCorrector_grad ((P).cell_size_pos j) ((P).cell_volume_pos j) hν (κ ω) X
  have hsizeQ (j : (P).Index) := (U.fineUniformPartition_cell_aligned n m q ha hn hm hq hsize j).1
  have hsizeW (k : (S).Index) := (U.coarseUniformPartition_cell_aligned n m q ha hn hm hq hsize k).1
  have heq (j : (P).Index) : ((P).cell j₀).size=((P).cell j).size := by
    funext i
    rw [hsizeQ j₀ i,hsizeQ j i]
  have hstationary (j : (P).Index) :
      (∫ ω,ν*((P).cell j).edgeInner (grad (w j ω)) (grad (w j ω)) ∂μ)=gQ := by
    rw [←((P).cell j).expectedAdjointEnergy_eq_integral ((P).cell_size_pos j) ((P).cell_volume_pos j) hν κ s p hs]
    exact ((P).cell j₀).expectedAdjointEnergy_eq_of_size_eq ((P).cell j)
      ((P).cell_size_pos j₀) ((P).cell_size_pos j) ((P).cell_volume_pos j₀) ((P).cell_volume_pos j)
      (heq j) hν κ τ hτ hκτ s p hs
  have hD' (j : (P).Index) :
      MemLp (fun ω=>‖(((P).cell j).normalizedCoarseMatrix ((P).cell_volume_pos j) hν (κ ω) s-1).toEuclideanLin.toContinuousLinearMap‖) 2 μ :=
    ((P).cell j₀).memLp_normalizedCoarseMatrix_sub_one_norm_two_of_size_eq ((P).cell j)
      ((P).cell_volume_pos j₀) ((P).cell_volume_pos j) (heq j) hν κ τ hτ hκτ s hεD
  have hεQ' (j : (P).Index) :
      (∫ ω,‖(((P).cell j).normalizedCoarseMatrix ((P).cell_volume_pos j) hν (κ ω) s-1).toEuclideanLin.toContinuousLinearMap‖^2 ∂μ)≤ε^2 := by
    rw [((P).cell j₀).integral_normalizedCoarseMatrix_eq_of_size_eq ((P).cell j)
      ((P).cell_volume_pos j₀) ((P).cell_volume_pos j) (heq j) hν κ τ hτ hκτ s]
    exact hεQ
  have hQR : gQ≤gR := by
    obtain ⟨c,hc⟩ := hRa
    have hcpos : 0<c := by
      by_contra h
      have hc0 : c=0 := by omega
      rw [hc,hc0,Nat.mul_zero] at ha
      omega
    let A := (P).cell j₀
    have hA : ∀ i,A.size i=(q i*c)*R := by
      intro i
      change ((P).cell j₀).size i=q i*c*R
      rw [hsizeQ j₀ i,hc]
      ring
    let F := A.uniformPartition (fun i=>q i*c) (fun _=>R)
      (fun i=>Nat.mul_pos (hq i) hcpos) (fun _=>hR) hA
    have hF (k : F.Index) : V.size=(F.cell k).size := by
      funext i
      rw [hVR i,Partition.uniform_cell_size (fun i=>q i*c) (fun _=>R)
        (fun i=>Nat.mul_pos (hq i) hcpos) (fun _=>hR) hA k i]
    exact A.expectedAdjointEnergy_le_of_equal_cells ((P).cell_size_pos j₀) ((P).cell_volume_pos j₀)
      F V hsizeV hV hF hν κ hκm hκ2 τ hτ hκτ s p hs
  have hupper (ω : Ω) (hω : ω∈G) (j : (P).Index) (p' q' : Fin 3→ℝ) :
      ((P).cell j).coarseForm (fun _ _=>ν) (κ ω) p' q'≤
        C₀*(∑ i,(s i*p' i^2+(s i)⁻¹*q' i^2)) := by
    have hj := U.fineUniformPartition_cell_aligned n m q ha hn hm hq hsize j
    exact U.coarseForm_upper_of_aligned N q hN ha hsizeB hq ((P).cell j) hj.1 hj.2
      ((P).cell_vertices_subset j) hν (κ ω) s hs hω p' q'
  let η := edgeAvg ((S).glue (S).slabCutoffs)
  have hη : ∀ e∈U.edges,0≤η e.1 e.2∧η e.1 e.2≤1 :=
    fun _ he=>(S).slabCutoffs_edgeAvg_nonneg_le_one he
  let I := U.centralCells n b r hn hb hr hsize
  have hI : ∀ k∈I,∀ e∈((P).cell k).edges,η e.1 e.2=1 :=
    fun _ hk _ he=>U.centralCells_edgeAvg_eq_one n b r hn hb hr hsize hk he
  have hvol : 1/8≤∑ k∈I,(P).cellFraction k := by
    rw [U.sum_centralCells_fraction n b r hn hb hr hsize]
    norm_num
  have hlocal (ω : Ω) (hω : ω∈G) :
      ν*U.edgeInner (fun x i=>η x i*grad (z ω) x i) (grad (z ω))≤
      H*Real.sqrt (ν*U.edgeInner (grad (z ω)) (grad (z ω)))*
        Real.sqrt (∑ j : (P).Index,(P).cellFraction j*(∑ i,(s i)⁻¹*
          (((P).cell j).edgeMean (((P).cell j).adjointFlux ν (κ ω) (z ω)) i)^2))+
      (T*(ℓ/L))*(1+K ω/ν)*(ν*U.edgeInner (grad (z ω)) (grad (z ω))) := by
    have hzh := U.adjointFlux_harmonic_of_corrector hU hν (κ ω) X (z ω) (hz ω)
    have hp := U.good_adjoint_poincare_bounds n m q ha hn hm hq hsize hν hsbar
      (show 0<C₀ by linarith) (κ ω) (hκskew ω) (z ω) hzh s hs hsideQ hsideW hω
    apply U.local_flux_bound_scaled n m r hn hm hr hsize hU hν hsbar hC hC₀ (Nat.cast_nonneg a)
      hℓ hL hℓL hβ haβ hβℓ (hKn ω) hder hder₂ (κ ω) (z ω) hzh
      (U.abs_plaquette_le_maxPlaquetteAbs (κ ω)) s hs hsν hsβ
      (fun k i=>by rw [hsizeW k i]; exact hW i)
      (fun k i=>by rw [hsizeW k i]; exact hweight i) _ hp.1 hp.2
    intro k j i
    let f := U.uniformRefinementIndex n m r hn hm hr hsize (k,j)
    rw [←U.uniformRefinement_cell n m r hn hm hr hsize k j,hsizeQ f i,hsizeW k i]
    exact hratio i
  have hh := (P).expected_adjoint_contraction_of_local_estimate hsizeU hU hν (show 0<C₀ by linarith)
    hH hε (show 0≤T*(ℓ/L) by positivity) hκm hκ2 hκskew s p hs G hG hupper hD' hεQ'
    z w hz hw hstationary hQR η hη I hI hvol K hK hKn hlocal
  rw [U.expectedAdjointEnergy_eq_integral hsizeU hU hν κ s p hs]
  refine hh.trans ?_
  let J := (ℓ/L)^2*(1+(Real.sqrt (∫ ω,K ω^2 ∂μ)/ν)^2)
  let bbad := (μ Gᶜ).toReal
  have hJ : 0≤J := by dsimp [J]; positivity
  have hb' : 0≤bbad := ENNReal.toReal_nonneg
  have hrem : ε^2+(T*(ℓ/L))^2*(1+(Real.sqrt (∫ ω,K ω^2 ∂μ)/ν)^2)+bbad≤
      (1+T^2)*(ε^2+J+bbad) := by
    have he : (T*(ℓ/L))^2*(1+(Real.sqrt (∫ ω,K ω^2 ∂μ)/ν)^2)=T^2*J := by dsimp [J]; ring
    rw [he]
    nlinarith only [hJ,mul_nonneg (sq_nonneg T) (sq_nonneg ε),mul_nonneg (sq_nonneg T) hb']
  change D/(D+1/2)*gR+((512*H^2+48)/(D+1/2))*
    (ε^2+((T*(ℓ/L))^2*(1+(Real.sqrt (∫ ω,K ω^2 ∂μ)/ν)^2)+bbad))*(∑ i,p i^2)≤_
  have hD : 0<D := by dsimp [D]; positivity
  have hcoeff : 0≤(512*H^2+48)/(D+1/2) := by positivity
  have hp : 0≤∑ i,p i^2 := Finset.sum_nonneg fun i _=>sq_nonneg _
  change _≤D/(D+1/2)*gR+((512*H^2+48)/(D+1/2))*(1+T^2)*(ε^2+(J+bbad))*(∑ i,p i^2)
  apply add_le_add (le_refl _)
  apply mul_le_mul_of_nonneg_right _ hp
  rw [mul_assoc ((512*H^2+48)/(D+1/2)) (1+T^2)]
  apply mul_le_mul_of_nonneg_left _ hcoeff
  simpa only [add_assoc] using hrem

end OrientedLines.Discrete.Box
