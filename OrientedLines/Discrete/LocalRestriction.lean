module

public import OrientedLines.Discrete.LocalPairDensity

/-! # Stability of the cell bulk under a change of stream coefficients -/

@[expose] public section
open Finset
namespace OrientedLines.Discrete.Box
open Analysis
variable {d : ℕ} (U : Box d)

/-- At rate one the two components of the transformed minimum are exactly the
weighted gradient and second-potential gradient. -/
theorem transformedMinimizer_eq_weightedPotentials (hsize : ∀ i,0<U.size i)
    (hU : 0<U.volume) (κ : Site d→Fin d→Fin d→ℝ) (P : Datum d) :
    let Z := U.minimiser hU (fun _ _=>zero_lt_one) κ P
    let ψ := U.secondMinimisingPotential hU zero_lt_one κ P
    transformedMinimizer (U.responseVariations 1) (U.responseBase 1 P)
       (1+U.responseCoefficient 1 κ) =
      WithLp.toLp 2 (U.weightedEdgeRestrict Z.1,U.weightedEdgeRestrict (grad ψ)) := by
  dsimp only
  rw [U.transformedMinimizer_eq_response hU zero_lt_one,U.responseTransform_apply hU zero_lt_one]
  simp only [Real.sqrt_one,inv_one,one_smul]
  congr 1
  congr 1
  ext e
  rw [U.weightedEdgeRestrict_apply,U.weightedEdgeRestrict_apply]
  have h := (U.secondMinimisingPotential_spec hsize hU zero_lt_one κ P).1 e.val e.property
  rw [h]
  simp [residual,mulHom_apply]

/-- A response-operator difference controls the corresponding stream difference
on any edge field. -/
theorem norm_streamOp_sub_coeff_le (hU : 0<U.volume)
    (κ κ' : Site d→Fin d→Fin d→ℝ) (F F' : Site d→Fin d→ℝ) :
    ‖U.weightedEdgeRestrict (U.streamOp κ' F'-U.streamOp κ F)‖ ≤
      (‖U.responseCoefficient 1 κ‖+‖U.responseCoefficient 1 κ'-U.responseCoefficient 1 κ‖)*
        ‖U.weightedEdgeRestrict (F'-F)‖+
      ‖U.responseCoefficient 1 κ'-U.responseCoefficient 1 κ‖*‖U.weightedEdgeRestrict F‖ := by
  let T := U.responseCoefficient 1 κ
  let T' := U.responseCoefficient 1 κ'
  let z : U.ResponseSpace := WithLp.toLp 2 (U.weightedEdgeRestrict F,0)
  let z' : U.ResponseSpace := WithLp.toLp 2 (U.weightedEdgeRestrict F',0)
  have hz (G : Site d→Fin d→ℝ) : ‖(WithLp.toLp 2 (U.weightedEdgeRestrict G,(0:U.EdgeSpace)):U.ResponseSpace)‖ =
      ‖U.weightedEdgeRestrict G‖ := WithLp.norm_toLp_fst 2 _ _ _
  have he : T' z'-T z = WithLp.toLp 2 (0,-U.weightedEdgeRestrict (U.streamOp κ' F'-U.streamOp κ F)) := by
    dsimp only [T,T',z,z']
    rw [U.responseCoefficient_apply,U.responseCoefficient_apply]
    simp only [inv_one,neg_smul,one_smul,WithLp.ofLp_toLp,U.finiteStream_weightedEdgeRestrict hU,map_sub]
    apply WithLp.ofLp_injective 2
    change ((0:U.EdgeSpace),-U.weightedEdgeRestrict (U.streamOp κ' F'))-
      (0,-U.weightedEdgeRestrict (U.streamOp κ F)) =
      (0,-(U.weightedEdgeRestrict (U.streamOp κ' F')-U.weightedEdgeRestrict (U.streamOp κ F)))
    ext <;> simp <;> abel
  have hnorm : ‖T' z'-T z‖ = ‖U.weightedEdgeRestrict (U.streamOp κ' F'-U.streamOp κ F)‖ := by
    rw [he,WithLp.norm_toLp_snd,norm_neg]
  have hdiff : z'-z = WithLp.toLp 2 (U.weightedEdgeRestrict (F'-F),0) := by
    apply WithLp.ofLp_injective 2
    change (U.weightedEdgeRestrict F', (0:U.EdgeSpace))-(U.weightedEdgeRestrict F,0) = _
    rw [WithLp.ofLp_toLp,map_sub]
    exact Prod.ext rfl (sub_self _)
  have ht : ‖T'‖≤‖T‖+‖T'-T‖ := by
    calc ‖T'‖ = ‖T+(T'-T)‖ := by congr 1; abel
         _ ≤ _ := norm_add_le _ _
  rw [← hnorm]
  calc
    _ = ‖T' (z'-z)+(T'-T) z‖ := by
      congr 1
      rw [map_sub,ContinuousLinearMap.sub_apply]
      abel
    _ ≤ ‖T' (z'-z)‖+‖(T'-T) z‖ := norm_add_le _ _
    _ ≤ ‖T'‖*‖z'-z‖+‖T'-T‖*‖z‖ :=
      add_le_add (T'.le_opNorm _) ((T'-T).le_opNorm _)
    _ ≤ _ := by
      rw [hdiff,hz,show ‖z‖=‖U.weightedEdgeRestrict F‖ from hz F]
      exact add_le_add (mul_le_mul_of_nonneg_right ht (norm_nonneg _)) le_rfl

/-- A common bound for both minimizing fields and their flux differences. -/
theorem localDatum_restriction_bound (hsize : ∀ i,0<U.size i) (hU : 0<U.volume)
    (κ κ' : Site d→Fin d→Fin d→ℝ) (P : Datum d) :
    let Y := transformedMinimizer (U.responseVariations 1) (U.responseBase 1 P) (1+U.responseCoefficient 1 κ)
    let Y' := transformedMinimizer (U.responseVariations 1) (U.responseBase 1 P) (1+U.responseCoefficient 1 κ')
    let Z := U.minimiser hU (fun _ _=>zero_lt_one) κ P
    let Z' := U.minimiser hU (fun _ _=>zero_lt_one) κ' P
    let ψ := U.secondMinimisingPotential hU zero_lt_one κ P
    let ψ' := U.secondMinimisingPotential hU zero_lt_one κ' P
    let H := (1+‖U.responseCoefficient 1 κ‖+‖U.responseCoefficient 1 κ'-U.responseCoefficient 1 κ‖)*‖Y'-Y‖+
      ‖U.responseCoefficient 1 κ'-U.responseCoefficient 1 κ‖*‖Y‖
    ‖U.weightedEdgeRestrict (Z'.2-Z.2)‖≤H ∧
    ‖U.weightedEdgeRestrict (U.localDatumBulk hU κ' P-U.localDatumBulk hU κ P)‖≤
      ((∑ i,|P.1 i|)+(∑ i,|P.2 i|))*H := by
  dsimp only
  let Y := transformedMinimizer (U.responseVariations 1) (U.responseBase 1 P) (1+U.responseCoefficient 1 κ)
  let Y' := transformedMinimizer (U.responseVariations 1) (U.responseBase 1 P) (1+U.responseCoefficient 1 κ')
  let Z := U.minimiser hU (fun _ _=>zero_lt_one) κ P
  let Z' := U.minimiser hU (fun _ _=>zero_lt_one) κ' P
  let ψ := U.secondMinimisingPotential hU zero_lt_one κ P
  let ψ' := U.secondMinimisingPotential hU zero_lt_one κ' P
  let T := U.responseCoefficient 1 κ
  let Δ := ‖U.responseCoefficient 1 κ'-T‖
  let e := ‖Y'-Y‖
  let H := (1+‖T‖+Δ)*e+Δ*‖Y‖
  have hY : Y=WithLp.toLp 2 (U.weightedEdgeRestrict Z.1,U.weightedEdgeRestrict (grad ψ)) :=
    U.transformedMinimizer_eq_weightedPotentials hsize hU κ P
  have hY' : Y'=WithLp.toLp 2 (U.weightedEdgeRestrict Z'.1,U.weightedEdgeRestrict (grad ψ')) :=
    U.transformedMinimizer_eq_weightedPotentials hsize hU κ' P
  have hF : ‖U.weightedEdgeRestrict (Z'.1-Z.1)‖≤e := by
    rw [map_sub]
    have h := WithLp.norm_fst_le U.EdgeSpace (Y'-Y)
    rw [hY,hY'] at h
    simpa only [e,hY,hY',WithLp.fst,WithLp.snd,WithLp.ofLp_sub,WithLp.ofLp_toLp,Prod.fst_sub,Prod.snd_sub] using h
  have hG : ‖U.weightedEdgeRestrict (grad ψ'-grad ψ)‖≤e := by
    rw [map_sub]
    have h := WithLp.norm_snd_le U.EdgeSpace (Y'-Y)
    rw [hY,hY'] at h
    simpa only [e,hY,hY',WithLp.fst,WithLp.snd,WithLp.ofLp_sub,WithLp.ofLp_toLp,Prod.fst_sub,Prod.snd_sub] using h
  have hF0 : ‖U.weightedEdgeRestrict Z.1‖≤‖Y‖ := by
    have h := WithLp.norm_fst_le U.EdgeSpace Y
    rw [hY] at h ⊢
    exact h
  have hG0 : ‖U.weightedEdgeRestrict (grad ψ)‖≤‖Y‖ := by
    have h := WithLp.norm_snd_le U.EdgeSpace Y
    rw [hY] at h ⊢
    exact h
  have hstream (F F' : Site d→Fin d→ℝ) (hf : ‖U.weightedEdgeRestrict (F'-F)‖≤e)
      (hf0 : ‖U.weightedEdgeRestrict F‖≤‖Y‖) :
      ‖U.weightedEdgeRestrict (U.streamOp κ' F'-U.streamOp κ F)‖≤(‖T‖+Δ)*e+Δ*‖Y‖ :=
    (U.norm_streamOp_sub_coeff_le hU κ κ' F F').trans (add_le_add
      (mul_le_mul_of_nonneg_left hf (add_nonneg (norm_nonneg _) (norm_nonneg _)))
      (mul_le_mul_of_nonneg_left hf0 (norm_nonneg _)))
  have heH : e≤H := by
    dsimp [H,Δ,e]
    nlinarith only [mul_nonneg (norm_nonneg T) (norm_nonneg (Y'-Y)),
      mul_nonneg (norm_nonneg (U.responseCoefficient 1 κ'-T)) (norm_nonneg (Y'-Y)),
      mul_nonneg (norm_nonneg (U.responseCoefficient 1 κ'-T)) (norm_nonneg Y)]
  have hsum (F F' G G' : Site d→Fin d→ℝ)
      (hf : ‖U.weightedEdgeRestrict (F'-F)‖≤e)
      (hg : ‖U.weightedEdgeRestrict (G'-G)‖≤e) (hg0 : ‖U.weightedEdgeRestrict G‖≤‖Y‖) :
      ‖U.weightedEdgeRestrict ((F'+U.streamOp κ' G')-(F+U.streamOp κ G))‖≤H := by
    rw [show (F'+U.streamOp κ' G')-(F+U.streamOp κ G) =
        (F'-F)+(U.streamOp κ' G'-U.streamOp κ G) by abel,map_add]
    refine (norm_add_le _ _).trans ((add_le_add hf (hstream G G' hg hg0)).trans_eq ?_)
    dsimp [H]; ring
  have hres (c : Site d→Fin d→Fin d→ℝ) :
      U.weightedEdgeRestrict (U.minimiser hU (fun _ _=>zero_lt_one) c P).2 =
      U.weightedEdgeRestrict (grad (U.secondMinimisingPotential hU zero_lt_one c P)+
        U.streamOp c (U.minimiser hU (fun _ _=>zero_lt_one) c P).1) := by
    ext a
    simp only [U.weightedEdgeRestrict_apply,Pi.add_apply]
    have hh := (U.secondMinimisingPotential_spec hsize hU zero_lt_one c P).1 a.val a.property
    simp only [residual,mulHom_apply,inv_one,one_mul,Pi.sub_apply] at hh
    rw [hh]
    ring
  refine ⟨?_,?_⟩
  · change ‖U.weightedEdgeRestrict (Z'.2-Z.2)‖≤H
    rw [map_sub,hres κ',hres κ,←map_sub]
    exact hsum (grad ψ) (grad ψ') Z.1 Z'.1 hG hF hF0
  · change ‖U.weightedEdgeRestrict (U.localBulk κ' P.1 P.2 Z'.1 ψ'-
        U.localBulk κ P.1 P.2 Z.1 ψ)‖≤_ 
    let B := ∑ i, |P.1 i|
    let C := ∑ i, |P.2 i|
    let A := Z.1+U.streamOp κ (grad ψ)
    let A' := Z'.1+U.streamOp κ' (grad ψ')
    have heq : U.localBulk κ' P.1 P.2 Z'.1 ψ'-U.localBulk κ P.1 P.2 Z.1 ψ =
        constField P.1*(A'-A)+constField P.2*(grad ψ'-grad ψ) := by
      funext x i
      simp only [localBulk,A,A',Pi.add_apply,Pi.sub_apply,Pi.mul_apply]
      ring
    rw [heq,map_add]
    refine (norm_add_le _ _).trans ?_
    have hp : ∀ a∈U.edges, |constField P.1 a.1 a.2|≤B := fun a _=>
      Finset.single_le_sum (f:=fun i=>|P.1 i|) (fun _ _=>abs_nonneg _) (Finset.mem_univ a.2)
    have hq : ∀ a∈U.edges, |constField P.2 a.1 a.2|≤C := fun a _=>
      Finset.single_le_sum (f:=fun i=>|P.2 i|) (fun _ _=>abs_nonneg _) (Finset.mem_univ a.2)
    have hB : 0≤B := Finset.sum_nonneg fun _ _=>abs_nonneg _
    have hC : 0≤C := Finset.sum_nonneg fun _ _=>abs_nonneg _
    calc
      _ ≤ B*‖U.weightedEdgeRestrict (A'-A)‖+C*‖U.weightedEdgeRestrict (grad ψ'-grad ψ)‖ :=
        add_le_add (U.norm_weightedEdge_mul_le _ _ hB hp) (U.norm_weightedEdge_mul_le _ _ hC hq)
      _ ≤ B*H+C*H := add_le_add
        (mul_le_mul_of_nonneg_left (hsum Z.1 Z'.1 (grad ψ) (grad ψ') hF hG hG0) hB)
        (mul_le_mul_of_nonneg_left (hG.trans heH) hC)
      _ = _ := by change _=(B+C)*H; ring

end OrientedLines.Discrete.Box
