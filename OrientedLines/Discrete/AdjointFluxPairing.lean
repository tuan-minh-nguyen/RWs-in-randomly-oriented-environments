module

public import OrientedLines.Discrete.CutoffNorm
public import OrientedLines.Discrete.MeanSplit
public import OrientedLines.Discrete.PlaquetteOperator
/-! # Weighted adjoint flux estimates

The weighted Cauchy--Schwarz bounds and local flux estimate of Step 4
of Proposition 4.1.
-/

@[expose] public section

namespace OrientedLines.Discrete.Box
open Finset
open scoped RealInnerProductSpace
variable {d : ℕ} (U : Box d)

theorem weightedEdgeSq_nonneg (s : Fin d→ℝ) (hs : ∀ i,0≤s i) (F : Site d→Fin d→ℝ) :
    0≤U.weightedEdgeSq s F :=
  U.edgeInner_mulHom_self_nonneg (fun _ i=>hs i) F

theorem weightedEdgeSq_sqrt_eq (s : Fin d→ℝ) (hs : ∀ i,0≤s i) (F : Site d→Fin d→ℝ) :
    U.edgeInner (fun x i=>Real.sqrt (s i)*F x i) (fun x i=>Real.sqrt (s i)*F x i)=
      U.weightedEdgeSq s F := by
  unfold edgeInner weightedEdgeSq
  congr 1
  apply Finset.sum_congr rfl
  intro e _
  rw [mulHom_apply]
  have h := Real.mul_self_sqrt (hs e.2)
  linear_combination U.edgeWeight e.1 e.2*(F e.1 e.2)^2*h

theorem edgeInner_weighted_cauchy (s : Fin d→ℝ) (hs : ∀ i,0<s i) (F G : Site d→Fin d→ℝ) :
    |U.edgeInner F G|≤Real.sqrt (U.weightedEdgeSq s F)*
      Real.sqrt (U.weightedEdgeSq (fun i=>(s i)⁻¹) G) := by
  let A := fun x i=>Real.sqrt (s i)*F x i
  let B := fun x i=>Real.sqrt ((s i)⁻¹)*G x i
  have hAB : U.edgeInner A B=U.edgeInner F G := by
    unfold edgeInner
    congr 1
    apply Finset.sum_congr rfl
    intro e _
    dsimp [A,B]
    have h : Real.sqrt (s e.2)*Real.sqrt ((s e.2)⁻¹)=1 := by
      rw [←Real.sqrt_mul (hs e.2).le,mul_inv_cancel₀ (hs e.2).ne',Real.sqrt_one]
    linear_combination U.edgeWeight e.1 e.2*F e.1 e.2*G e.1 e.2*h
  have hh := abs_real_inner_le_norm (U.weightedEdgeRestrict A) (U.weightedEdgeRestrict B)
  rw [U.inner_weightedEdgeRestrict,hAB] at hh
  have hA : ‖U.weightedEdgeRestrict A‖=Real.sqrt (U.weightedEdgeSq s F) := by
    rw [← U.weightedEdgeSq_sqrt_eq s (fun i=>(hs i).le) F,← U.norm_sq_weightedEdgeRestrict,Real.sqrt_sq (norm_nonneg _)]
  have hB : ‖U.weightedEdgeRestrict B‖=Real.sqrt (U.weightedEdgeSq (fun i=>(s i)⁻¹) G) := by
    rw [← U.weightedEdgeSq_sqrt_eq (fun i=>(s i)⁻¹) (fun i=>inv_nonneg.mpr (hs i).le) G,
      ← U.norm_sq_weightedEdgeRestrict,Real.sqrt_sq (norm_nonneg _)]
  rwa [hA,hB] at hh

theorem weightedEdgeSq_constField (hsize : ∀ i,0<U.size i) (s p : Fin d→ℝ) :
    U.weightedEdgeSq s (constField p)=∑ i,s i*(p i)^2 := by
  rw [U.weightedEdgeSq_eq_sum]
  exact Finset.sum_congr rfl fun i _=>by rw [U.edgeMean_of_const hsize (F:=fun x j=>(constField p x j)^2) (c:=(p i)^2) i (fun _=>rfl)]

theorem weightedEdgeSq_mean_le (hsize : ∀ i,0<U.size i) (s : Fin d→ℝ)
    (hs : ∀ i,0≤s i) (F : Site d→Fin d→ℝ) :
    (∑ i,s i*(U.edgeMean F i)^2)≤U.weightedEdgeSq s F := by
  rw [U.weightedEdgeSq_eq_sum]
  apply Finset.sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (hs i)
  have h := U.edgeMean_sq_sub_const_eq_variance hsize F i 0
  simp only [sub_zero] at h
  have hn : 0≤U.edgeMean (fun x j=>(F x j-U.edgeMean F i)^2) i := by
    unfold edgeMean
    exact div_nonneg (Finset.sum_nonneg fun x _=>mul_nonneg (U.edgeWeight_pos x i).le (sq_nonneg _)) (Nat.cast_nonneg _)
  linarith

/-- Cauchy--Schwarz for the mean term on one cell. -/
theorem abs_dot_edgeMean_weighted_le (hsize : ∀ i,0<U.size i)
    (s : Fin d→ℝ) (hs : ∀ i,0<s i) (F G : Site d→Fin d→ℝ) :
    |∑ i,U.edgeMean F i*U.edgeMean G i|≤
      Real.sqrt (∑ i,s i*(U.edgeMean F i)^2)*Real.sqrt (∑ i,(s i)⁻¹*(U.edgeMean G i)^2) := by
  have h := U.edgeInner_weighted_cauchy s hs (constField (U.edgeMean F)) (constField (U.edgeMean G))
  rw [U.weightedEdgeSq_constField hsize,U.weightedEdgeSq_constField hsize,U.edgeInner_constField] at h
  have he : (∑ i,U.edgeMean G i*U.edgeMean (constField (U.edgeMean F)) i)=
      ∑ i,U.edgeMean F i*U.edgeMean G i := by
    apply Finset.sum_congr rfl
    intro i _
    rw [U.edgeMean_of_const hsize (F:=constField (U.edgeMean F)) (c:=U.edgeMean F i) i (fun _=>rfl)]
    ring
  rwa [he] at h

/-- (stream.local.bound) for the actual weighted stream matrix. -/
theorem edgeInner_streamOp_self_le (hU : 0<U.volume)
    (κ : Site d→Fin d→Fin d→ℝ) (F : Site d→Fin d→ℝ) {K : ℝ}
    (hκ : ∀ p : ↥U.plaquettes,|κ p.val.1 p.val.2.1 p.val.2.2|≤K) :
    U.edgeInner (U.streamOp κ F) (U.streamOp κ F)≤16*(d:ℝ)^2*K^2*U.edgeInner F F := by
  have hh := U.sum_norm_sq_finiteStream_le hU ({()} : Finset Unit) (fun _=>κ)
    (M:=K^2) (sq_nonneg _) (fun p=>by
      simp only [Finset.sum_singleton]
      have h := pow_le_pow_left₀ (abs_nonneg _) (hκ p) 2
      simpa only [sq_abs] using h) (U.weightedEdgeRestrict F)
  rw [Finset.sum_singleton,U.finiteStreamCLM_apply,U.finiteStream_weightedEdgeRestrict hU,
    U.norm_sq_weightedEdgeRestrict,U.norm_sq_weightedEdgeRestrict] at hh
  exact hh

theorem weightedEdgeSq_le_of_weight_le (s : Fin d→ℝ) {A : ℝ} (hs : ∀ i,s i≤A)
    (F : Site d→Fin d→ℝ) :
    U.weightedEdgeSq s F≤A*U.edgeInner F F := by
  unfold weightedEdgeSq edgeInner
  rw [←mul_div_assoc,Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  apply Finset.sum_le_sum
  intro e _
  rw [mulHom_apply]
  have hh := mul_le_mul_of_nonneg_right (hs e.2)
    (mul_nonneg (U.edgeWeight_pos e.1 e.2).le (sq_nonneg (F e.1 e.2)))
  calc
    _ = s e.2*(U.edgeWeight e.1 e.2*(F e.1 e.2)^2) := by ring
    _ ≤ _ := hh
    _ = _ := by ring

theorem edgeInner_adjointFlux_self_le (hU : 0<U.volume)
    (ν : ℝ) (κ : Site d→Fin d→Fin d→ℝ) (z : Site d→ℝ) {K : ℝ}
    (hκ : ∀ p : ↥U.plaquettes,|κ p.val.1 p.val.2.1 p.val.2.2|≤K) :
    U.edgeInner (U.adjointFlux ν κ z) (U.adjointFlux ν κ z)≤
      (2*ν^2+32*(d:ℝ)^2*K^2)*U.edgeInner (grad z) (grad z) := by
  have he : U.adjointFlux ν κ z=U.streamOp κ (grad z)-ν•grad z := by
    unfold adjointFlux; abel
  rw [he]
  refine (U.edgeInner_sub_self_le _ _).trans ?_
  rw [U.edgeInner_smul_left,U.edgeInner_smul_right]
  have hh := U.edgeInner_streamOp_self_le hU κ (grad z) hκ
  linarith

end OrientedLines.Discrete.Box

namespace OrientedLines.Discrete.Partition
open Finset
variable {d : ℕ} {U : Box d} (P : Partition U)

/-- The H₁ bound in Step 4, using (stream.local.bound) on each cell. -/
theorem sum_adjointFlux_weightedEdgeSq_le
    (ν : ℝ) (κ : Site d→Fin d→Fin d→ℝ) (z : Site d→ℝ)
    (s : Fin d→ℝ) {A K : ℝ} (hA : 0≤A) (hs : ∀ i,(s i)⁻¹≤A)
    (hκ : ∀ p : ↥U.plaquettes,|κ p.val.1 p.val.2.1 p.val.2.2|≤K) :
    (∑ k : P.Index,P.cellFraction k*(P.cell k).weightedEdgeSq (fun i=>(s i)⁻¹)
      ((P.cell k).adjointFlux ν κ z))≤
        A*(2*ν^2+32*(d:ℝ)^2*K^2)*U.edgeInner (grad z) (grad z) := by
  calc
    _ ≤ ∑ k : P.Index,P.cellFraction k*(A*((2*ν^2+32*(d:ℝ)^2*K^2)*
        (P.cell k).edgeInner (grad z) (grad z))) := by
      apply Finset.sum_le_sum
      intro k _
      apply mul_le_mul_of_nonneg_left _ (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      refine ((P.cell k).weightedEdgeSq_le_of_weight_le _ hs _).trans ?_
      apply mul_le_mul_of_nonneg_left _ hA
      exact (P.cell k).edgeInner_adjointFlux_self_le (P.cell_volume_pos k) ν κ z
        (fun p=>hκ ⟨p.val,P.cell_plaquettes_subset k p.property⟩)
    _ = _ := by
      rw [←P.sum_cells_edgeInner (grad z) (grad z),Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _=>by unfold cellFraction; ring

/-- The weighted Cauchy--Schwarz estimate in (cutoff.pairing) for the
actual flux in each subcell. -/
theorem abs_edgeInner_adjointFlux_le (hU : 0<U.volume) (ν : ℝ)
    (κ : Site d→Fin d→Fin d→ℝ) (z : Site d→ℝ) (V : Site d→Fin d→ℝ)
    (s : Fin d→ℝ) (hs : ∀ i,0<s i) :
    |U.edgeInner V (U.adjointFlux ν κ z)|≤
      Real.sqrt (U.weightedEdgeSq s V)*
        Real.sqrt (∑ k : P.Index,P.cellFraction k*(∑ i,(s i)⁻¹*
          ((P.cell k).edgeMean ((P.cell k).adjointFlux ν κ z) i)^2))+
      Real.sqrt (∑ k : P.Index,P.cellFraction k*(P.cell k).weightedEdgeSq s
        (V-constField ((P.cell k).edgeMean V)))*
        Real.sqrt (∑ k : P.Index,P.cellFraction k*(P.cell k).weightedEdgeSq
          (fun i=>(s i)⁻¹) ((P.cell k).adjointFlux ν κ z)) := by
  let w := P.cellFraction
  let J := fun k : P.Index=>(P.cell k).adjointFlux ν κ z
  let A := fun k : P.Index=>∑ i,s i*((P.cell k).edgeMean V i)^2
  let B := fun k : P.Index=>∑ i,(s i)⁻¹*((P.cell k).edgeMean (J k) i)^2
  let C := fun k : P.Index=>(P.cell k).weightedEdgeSq s (V-constField ((P.cell k).edgeMean V))
  let D := fun k : P.Index=>(P.cell k).weightedEdgeSq (fun i=>(s i)⁻¹) (J k)
  have hw (k : P.Index) : 0≤w k := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hAn (k : P.Index) : 0≤A k := Finset.sum_nonneg fun i _=>mul_nonneg (hs i).le (sq_nonneg _)
  have hBn (k : P.Index) : 0≤B k := Finset.sum_nonneg fun i _=>mul_nonneg (inv_nonneg.mpr (hs i).le) (sq_nonneg _)
  have hCn (k : P.Index) : 0≤C k := (P.cell k).weightedEdgeSq_nonneg s (fun i=>(hs i).le) _
  have hDn (k : P.Index) : 0≤D k := (P.cell k).weightedEdgeSq_nonneg _ (fun i=>inv_nonneg.mpr (hs i).le) _
  have hpt (k : P.Index) :
      |(∑ i,(P.cell k).edgeMean V i*(P.cell k).edgeMean (J k) i)+
        (P.cell k).edgeInner (V-constField ((P.cell k).edgeMean V)) (J k)|≤
      Real.sqrt (A k)*Real.sqrt (B k)+Real.sqrt (C k)*Real.sqrt (D k) :=
    (abs_add_le _ _).trans (add_le_add
      ((P.cell k).abs_dot_edgeMean_weighted_le (P.cell_size_pos k) s hs V (J k))
      ((P.cell k).edgeInner_weighted_cauchy s hs _ (J k)))
  have hcs (X Y : P.Index→ℝ) (hX : ∀ k,0≤X k) (hY : ∀ k,0≤Y k) :
      (∑ k,w k*(Real.sqrt (X k)*Real.sqrt (Y k)))≤
        Real.sqrt (∑ k,w k*X k)*Real.sqrt (∑ k,w k*Y k) := by
    have h := abs_sum_weighted_le Finset.univ w (fun k=>Real.sqrt (X k))
      (fun k=>Real.sqrt (Y k)) (fun k _=>hw k)
    simp_rw [Real.sq_sqrt (hX _),Real.sq_sqrt (hY _)] at h
    apply (le_abs_self _).trans h
  have hAsum : (∑ k,w k*A k)≤U.weightedEdgeSq s V := by
    rw [P.weightedEdgeSq_eq_cells]
    exact Finset.sum_le_sum fun k _=>mul_le_mul_of_nonneg_left
      ((P.cell k).weightedEdgeSq_mean_le (P.cell_size_pos k) s (fun i=>(hs i).le) V) (hw k)
  rw [P.edgeInner_adjointFlux_eq_sum hU ν κ z V]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ k,w k*(Real.sqrt (A k)*Real.sqrt (B k)+Real.sqrt (C k)*Real.sqrt (D k)) := by
      apply Finset.sum_le_sum
      intro k _
      rw [abs_mul]
      change |w k| * _≤_
      rw [abs_of_nonneg (hw k)]
      exact mul_le_mul_of_nonneg_left (hpt k) (hw k)
    _ = (∑ k,w k*(Real.sqrt (A k)*Real.sqrt (B k)))+
        (∑ k,w k*(Real.sqrt (C k)*Real.sqrt (D k))) := by
      simp only [mul_add,Finset.sum_add_distrib]
    _ ≤ Real.sqrt (∑ k,w k*A k)*Real.sqrt (∑ k,w k*B k)+
        Real.sqrt (∑ k,w k*C k)*Real.sqrt (∑ k,w k*D k) :=
      add_le_add (hcs A B hAn hBn) (hcs C D hCn hDn)
    _ ≤ _ := by
      exact add_le_add (mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hAsum) (Real.sqrt_nonneg _)) (le_refl _)

theorem sum_adjointFlux_mean_sq_le_weightedEdgeSq
    (ν : ℝ) (κ : Site d→Fin d→Fin d→ℝ) (z : Site d→ℝ)
    (s : Fin d→ℝ) (hs : ∀ i,0<s i) :
    (∑ k : P.Index,P.cellFraction k*(∑ i,(s i)⁻¹*
      ((P.cell k).edgeMean ((P.cell k).adjointFlux ν κ z) i)^2))≤
      (∑ k : P.Index,P.cellFraction k*(P.cell k).weightedEdgeSq (fun i=>(s i)⁻¹)
        ((P.cell k).adjointFlux ν κ z)) :=
  Finset.sum_le_sum fun k _=>mul_le_mul_of_nonneg_left
    ((P.cell k).weightedEdgeSq_mean_le (P.cell_size_pos k) _ (fun i=>inv_nonneg.mpr (hs i).le) _)
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

/-- Combining the cutoff, variance and local flux bounds. This is the
deterministic estimate in Step 4 before substituting length scales. -/
theorem local_flux_bound (hU : 0<U.volume) (S : Partition U)
    (ν : ℝ) (κ : Site d→Fin d→Fin d→ℝ) (z : Site d→ℝ)
    (χ : S.Index→Site d→ℝ) (hχ : ∀ k,χ k∈(S.cell k).zeroBoundary)
    (hz : ∀ x∈U.interior,U.adjDiv (U.adjointFlux ν κ z) x=0)
    (s : Fin d→ℝ) (hs : ∀ i,0<s i)
    {K δ A₀ A₁ B D : ℝ} (hK : 0≤K) (hδ : 0≤δ)
    (hκ : ∀ p : ↥U.plaquettes,|κ p.val.1 p.val.2.1 p.val.2.2|≤K)
    (hgrad : ∀ e∈U.edges,|grad (S.glue χ) e.1 e.2|≤δ)
    (hA₀ : 0≤A₀) (hA₁ : 0≤A₁) (hB : 0≤B) (hD : 0≤D)
    (hV : U.weightedEdgeSq s (S.cutoffField χ z)≤
      (A₀+A₁)^2*U.edgeInner (grad z) (grad z))
    (hVar : (∑ k : P.Index,P.cellFraction k*(P.cell k).weightedEdgeSq s
      (S.cutoffField χ z-constField ((P.cell k).edgeMean (S.cutoffField χ z))))≤
      B^2*U.edgeInner (grad z) (grad z))
    (hFlux : (∑ k : P.Index,P.cellFraction k*(P.cell k).weightedEdgeSq
      (fun i=>(s i)⁻¹) ((P.cell k).adjointFlux ν κ z))≤
      D^2*U.edgeInner (grad z) (grad z)) :
    ν*U.edgeInner (fun x i=>edgeAvg (S.glue χ) x i*grad z x i) (grad z)≤
      A₀*Real.sqrt (U.edgeInner (grad z) (grad z))*
        Real.sqrt (∑ k : P.Index,P.cellFraction k*(∑ i,(s i)⁻¹*
          ((P.cell k).edgeMean ((P.cell k).adjointFlux ν κ z) i)^2))+
      ((A₁+B)*D+6*d*K*δ)*U.edgeInner (grad z) (grad z) := by
  let E := U.edgeInner (grad z) (grad z)
  let H₀ := Real.sqrt (∑ k : P.Index,P.cellFraction k*(∑ i,(s i)⁻¹*
      ((P.cell k).edgeMean ((P.cell k).adjointFlux ν κ z) i)^2))
  let H₁ := Real.sqrt (∑ k : P.Index,P.cellFraction k*(P.cell k).weightedEdgeSq
      (fun i=>(s i)⁻¹) ((P.cell k).adjointFlux ν κ z))
  have hE : 0≤E := U.edgeInner_self_nonneg _
  have hH₀ : 0≤H₀ := Real.sqrt_nonneg _
  have hH₁ : 0≤H₁ := Real.sqrt_nonneg _
  have h01 : H₀≤H₁ := Real.sqrt_le_sqrt (P.sum_adjointFlux_mean_sq_le_weightedEdgeSq ν κ z s hs)
  have hV' : Real.sqrt (U.weightedEdgeSq s (S.cutoffField χ z))≤(A₀+A₁)*Real.sqrt E := by
    have h := Real.sqrt_le_sqrt hV
    rwa [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (add_nonneg hA₀ hA₁)] at h
  have hVar' : Real.sqrt (∑ k : P.Index,P.cellFraction k*(P.cell k).weightedEdgeSq s
      (S.cutoffField χ z-constField ((P.cell k).edgeMean (S.cutoffField χ z))))≤B*Real.sqrt E := by
    have h := Real.sqrt_le_sqrt hVar
    rwa [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hB] at h
  have hFlux' : H₁≤D*Real.sqrt E := by
    have h := Real.sqrt_le_sqrt hFlux
    rwa [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hD] at h
  have hp := P.abs_edgeInner_adjointFlux_le hU ν κ z (S.cutoffField χ z) s hs
  have ht := S.cutoff_local_contraction hU ν κ z χ hz hχ hK hδ hκ hgrad
  change _≤A₀*Real.sqrt E*H₀+((A₁+B)*D+6*d*K*δ)*E
  refine ht.trans ?_
  have hp' : |U.edgeInner (S.cutoffField χ z) (U.adjointFlux ν κ z)|≤
      (A₀+A₁)*Real.sqrt E*H₀+B*Real.sqrt E*H₁ :=
    hp.trans (add_le_add (mul_le_mul_of_nonneg_right hV' hH₀) (mul_le_mul_of_nonneg_right hVar' hH₁))
  have h₁ := mul_le_mul_of_nonneg_left h01 (show 0≤A₁*Real.sqrt E by positivity)
  have h₂ := mul_le_mul_of_nonneg_left hFlux' (show 0≤(A₁+B)*Real.sqrt E by positivity)
  have he : (A₁+B)*Real.sqrt E*(D*Real.sqrt E)=(A₁+B)*D*E := by
    rw [show (A₁+B)*Real.sqrt E*(D*Real.sqrt E)=(A₁+B)*D*(Real.sqrt E)^2 by ring,Real.sq_sqrt hE]
  rw [he] at h₂
  change |U.edgeInner (S.cutoffField χ z) (U.adjointFlux ν κ z)|+6*d*K*δ*E≤_
  linarith only [hp',h₁,h₂]

end OrientedLines.Discrete.Partition

