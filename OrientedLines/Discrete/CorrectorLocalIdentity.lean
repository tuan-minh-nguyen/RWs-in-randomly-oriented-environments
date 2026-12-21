module

public import OrientedLines.Discrete.LocalCurrent
public import OrientedLines.Discrete.SecondPotential

/-! # Local energy and cross identities for the minimizing pairs -/

@[expose] public section
open Finset
namespace OrientedLines.Discrete.Box

variable {d : ℕ} (U : Box d)

private theorem edgeInner_mul_left (A B C : Site d → Fin d → ℝ) :
    U.edgeInner (A*B) C = U.edgeInner A (B*C) := by
  unfold edgeInner
  congr 1
  refine Finset.sum_congr rfl fun e _=>?_
  simp only [Pi.mul_apply]
  ring

private theorem edgeInner_product_test (η u : Site d → ℝ) (G : Site d → Fin d → ℝ) :
    U.edgeInner (grad (η*u)) G =
      U.edgeInner (edgeAvg η*grad u) G + U.edgeInner (grad η) (edgeAvg u*G) := by
  have h : grad (η*u) = edgeAvg η*grad u + grad η*edgeAvg u := by
    funext x i
    have hh := grad_mul η u x i
    simp only [Pi.mul_apply,Pi.add_apply] at hh ⊢
    change grad (fun y=>η y*u y) x i = _
    linarith only [hh]
  rw [h,U.edgeInner_comm,U.edgeInner_add_right,U.edgeInner_comm G,U.edgeInner_comm G]
  simp only [U.edgeInner_mul_left]

/-- The density linear in the minimizing fields. -/
noncomputable def localBulk (κ : Site d → Fin d → Fin d → ℝ) (p q : Fin d → ℝ)
    (F : Site d → Fin d → ℝ) (ψ : Site d → ℝ) : Site d → Fin d → ℝ :=
  constField p * (F + U.streamOp κ (grad ψ)) + constField q * grad ψ

/-- The current in the energy identity at rate one. -/
noncomputable def localEnergyCurrent (κ : Site d → Fin d → Fin d → ℝ)
    (F j : Site d → Fin d → ℝ) (u ψ : Site d → ℝ) : Site d → Fin d → ℝ :=
  -(edgeAvg u*(F + U.streamOp κ (grad ψ))) - edgeAvg ψ*j -
    U.localStreamCurrent κ F (grad ψ)

/-- Local energy identity for the actual minimizing pair, with an arbitrary vertex test. -/
theorem minimiser_local_energy (i : Fin d) (hsize : ∀ j, 0<U.size j) (hU : 0<U.volume)
    (κ : Site d → Fin d → Fin d → ℝ) (p q : Fin d → ℝ) (η : Site d → ℝ) :
    let Z := U.minimiser hU (fun _ _=>zero_lt_one) κ (p,q)
    let u : Site d → ℝ := U.minimisingPotential hU (fun _ _=>zero_lt_one) κ (p,q)
    let ψ := U.secondMinimisingPotential hU zero_lt_one κ (p,q)
    U.edgeInner (edgeAvg η) (Z.1*Z.1 + grad ψ*grad ψ) =
      U.edgeInner (edgeAvg η) (U.localBulk κ p q Z.1 ψ) +
      U.edgeInner (grad η) (U.localEnergyCurrent κ Z.1 (Z.2-constField q) u ψ) := by
  dsimp only
  let Z := U.minimiser hU (fun _ _=>zero_lt_one) κ (p,q)
  let u : Site d → ℝ := U.minimisingPotential hU (fun _ _=>zero_lt_one) κ (p,q)
  let ψ := U.secondMinimisingPotential hU zero_lt_one κ (p,q)
  let j := Z.2-constField q
  let A := Z.1+U.streamOp κ (grad ψ)
  have hF : Z.1 = constField p + grad u := U.minimiser_fst_eq_potential i hU _ κ (p,q)
  have hj : j∈U.solZero := (U.isAdmissible_minimiser hU (fun _ _=>zero_lt_one) κ (p,q)).2
  have hu : u ∈ U.zeroBoundary := (U.minimisingPotential hU (fun _ _=>zero_lt_one) κ (p,q)).property
  have hηu : η*u∈U.zeroBoundary := by intro x hx; simp [hu x hx]
  have hψ := (U.secondMinimisingPotential_spec hsize hU zero_lt_one κ (p,q)).1
  change ∀ e ∈ U.edges, grad ψ e.1 e.2 = U.residual (fun _ _=>1) κ Z e.1 e.2 at hψ
  have hstream := U.streamOp_congr κ hψ
  have hres : U.residual (fun _ _=>1) κ Z = Z.2-U.streamOp κ Z.1 := by
    simp only [residual,inv_one]
    funext x k
    simp [mulHom_apply]
  rw [hres] at hψ
  have hj' : ∀ e ∈ U.edges, j e.1 e.2 =
      (grad ψ + U.streamOp κ Z.1 - constField q) e.1 e.2 := by
    intro e he
    have hh := hψ e he
    dsimp [j]
    simp only [Pi.sub_apply] at hh ⊢
    linarith only [hh]
  have hE := U.edgeInner_euler (U.energyBil_minimiser hU (fun _ _=>zero_lt_one) κ (p,q)) hηu
  change U.edgeInner (grad (η*u)) (mulHom (fun _ _=>1) Z.1 +
    U.streamOp κ (U.residual (fun _ _=>1) κ Z)) = 0 at hE
  have h1 : mulHom (fun (_ : Site d) (_ : Fin d) => (1:ℝ)) Z.1 = Z.1 := by
    funext x k; simp [mulHom_apply]
  rw [h1] at hE
  have hE' : U.edgeInner (grad (η*u)) A=0 := by
    unfold A
    rwa [hstream]
  rw [U.edgeInner_product_test] at hE'
  have hjE : U.edgeInner (grad (η*ψ)) j=0 := by rw [U.edgeInner_comm]; exact hj.2 _
  rw [U.edgeInner_product_test] at hjE
  have hFu : grad u = Z.1 - constField p := by rw [hF]; abel
  rw [hFu,mul_sub] at hE'
  have hsub (A B C : Site d → Fin d → ℝ) : U.edgeInner (A-B) C =
      U.edgeInner A C - U.edgeInner B C := by
    rw [U.edgeInner_comm,U.edgeInner_sub_right,U.edgeInner_comm C A,U.edgeInner_comm C B]
  rw [hsub] at hE'
  rw [U.edgeInner_congr_right (F:=edgeAvg η*grad ψ) hj',U.edgeInner_sub_right,U.edgeInner_add_right] at hjE
  have hcomm := U.edgeInner_grad_localStreamCurrent κ Z.1 (grad ψ) η
  change U.edgeInner (edgeAvg η*Z.1) (U.streamOp κ (grad ψ)) +
    U.edgeInner (edgeAvg η*grad ψ) (U.streamOp κ Z.1) = _ at hcomm
  change U.edgeInner (edgeAvg η) (Z.1*Z.1 + grad ψ*grad ψ) =
    U.edgeInner (edgeAvg η) (U.localBulk κ p q Z.1 ψ) +
    U.edgeInner (grad η) (U.localEnergyCurrent κ Z.1 j u ψ)
  dsimp only [localBulk,localEnergyCurrent]
  simp only [U.edgeInner_add_right,U.edgeInner_sub_right,U.edgeInner_neg_right]
  dsimp [A] at hE'
  rw [U.edgeInner_add_right] at hE'
  simp only [U.edgeInner_mul_left] at hE' hjE hcomm
  rw [mul_comm (grad ψ) (constField q)] at hjE
  linarith only [hE',hjE,hcomm]

/-- The current in the cross identity for two minimizing pairs. -/
noncomputable def localCrossCurrent (κ : Site d → Fin d → Fin d → ℝ)
    (F G F' G' : Site d → Fin d → ℝ) (u u' : Site d → ℝ) : Site d → Fin d → ℝ :=
  -(edgeAvg u' * G) - edgeAvg u * G' - U.localStreamCurrent κ F F'

/-- The local cross identity for any two actual minimizing pairs. -/
theorem minimiser_local_cross (i : Fin d) (hsize : ∀ j, 0<U.size j) (hU : 0<U.volume)
    (κ : Site d → Fin d → Fin d → ℝ) (p q p' q' : Fin d → ℝ) (η : Site d → ℝ) :
    let Z := U.minimiser hU (fun _ _=>zero_lt_one) κ (p,q)
    let W := U.minimiser hU (fun _ _=>zero_lt_one) κ (p',q')
    let u : Site d → ℝ := U.minimisingPotential hU (fun _ _=>zero_lt_one) κ (p,q)
    let u' : Site d → ℝ := U.minimisingPotential hU (fun _ _=>zero_lt_one) κ (p',q')
    let ψ := U.secondMinimisingPotential hU zero_lt_one κ (p,q)
    let ψ' := U.secondMinimisingPotential hU zero_lt_one κ (p',q')
    U.edgeInner (edgeAvg η) (W.1*grad ψ + Z.1*grad ψ') =
      U.edgeInner (edgeAvg η) (constField p' * Z.2 + constField p * W.2) +
        U.edgeInner (grad η) (U.localCrossCurrent κ Z.1 Z.2 W.1 W.2 u u') := by
  dsimp only
  let Z := U.minimiser hU (fun _ _=>zero_lt_one) κ (p,q)
  let W := U.minimiser hU (fun _ _=>zero_lt_one) κ (p',q')
  let u : Site d → ℝ := U.minimisingPotential hU (fun _ _=>zero_lt_one) κ (p,q)
  let u' : Site d → ℝ := U.minimisingPotential hU (fun _ _=>zero_lt_one) κ (p',q')
  let ψ := U.secondMinimisingPotential hU zero_lt_one κ (p,q)
  let ψ' := U.secondMinimisingPotential hU zero_lt_one κ (p',q')
  have hF : Z.1 = constField p + grad u := U.minimiser_fst_eq_potential i hU _ κ (p,q)
  have hF' : W.1 = constField p' + grad u' := U.minimiser_fst_eq_potential i hU _ κ (p',q')
  have hzero (P : Datum d) (v : Site d → ℝ) (hv : v∈U.zeroBoundary) :
      U.edgeInner (grad v) (U.minimiser hU (fun _ _=>zero_lt_one) κ P).2=0 := by
    let g := (U.minimiser hU (fun _ _=>zero_lt_one) κ P).2
    have hj : g-constField P.2∈U.solZero :=
      (U.isAdmissible_minimiser hU (fun _ _=>zero_lt_one) κ P).2
    have h := hj.2 v
    rw [U.edgeInner_comm,U.edgeInner_sub_right] at h
    have hh : U.edgeInner (grad v) (constField P.2)=0 := by
      rw [U.edgeInner_comm]
      exact U.edgeInner_grad_eq_zero_of_const_along (fun _ _ _=>rfl) hv
    linarith only [h,hh]
  have hu : u∈U.zeroBoundary := (U.minimisingPotential hU (fun _ _=>zero_lt_one) κ (p,q)).property
  have hu' : u'∈U.zeroBoundary := (U.minimisingPotential hU (fun _ _=>zero_lt_one) κ (p',q')).property
  have h1 := hzero (p,q) (η*u') (by intro x hx; simp [hu' x hx])
  have h2 := hzero (p',q') (η*u) (by intro x hx; simp [hu x hx])
  rw [U.edgeInner_product_test] at h1 h2
  change U.edgeInner (edgeAvg η*grad u') Z.2 + U.edgeInner (grad η) (edgeAvg u'*Z.2)=0 at h1
  change U.edgeInner (edgeAvg η*grad u) W.2 + U.edgeInner (grad η) (edgeAvg u*W.2)=0 at h2
  have hψ (P : Datum d) : ∀ e∈U.edges, grad (U.secondMinimisingPotential hU zero_lt_one κ P) e.1 e.2 =
      ((U.minimiser hU (fun _ _=>zero_lt_one) κ P).2-U.streamOp κ
        (U.minimiser hU (fun _ _=>zero_lt_one) κ P).1) e.1 e.2 := by
    have h := (U.secondMinimisingPotential_spec hsize hU zero_lt_one κ P).1
    intro e he
    rw [h e he]
    simp [residual,mulHom_apply]
  have hp : ∀ e∈U.edges, grad ψ e.1 e.2=(Z.2-U.streamOp κ Z.1) e.1 e.2 := hψ (p,q)
  have hp' : ∀ e∈U.edges, grad ψ' e.1 e.2=(W.2-U.streamOp κ W.1) e.1 e.2 := hψ (p',q')
  have hF2 : grad u=Z.1-constField p := by rw [hF]; abel
  have hF2' : grad u'=W.1-constField p' := by rw [hF']; abel
  rw [hF2',mul_sub] at h1
  rw [hF2,mul_sub] at h2
  have hsub (A B C : Site d → Fin d → ℝ) : U.edgeInner (A-B) C =
      U.edgeInner A C - U.edgeInner B C := by
    rw [U.edgeInner_comm,U.edgeInner_sub_right,U.edgeInner_comm C A,U.edgeInner_comm C B]
  rw [hsub] at h1 h2
  have hcomm := U.edgeInner_grad_localStreamCurrent κ Z.1 W.1 η
  change U.edgeInner (edgeAvg η) (W.1*grad ψ + Z.1*grad ψ') =
    U.edgeInner (edgeAvg η) (constField p'*Z.2 + constField p*W.2) +
    U.edgeInner (grad η) (U.localCrossCurrent κ Z.1 Z.2 W.1 W.2 u u')
  unfold localCrossCurrent
  simp only [U.edgeInner_add_right,U.edgeInner_sub_right,U.edgeInner_neg_right]
  rw [← U.edgeInner_mul_left,← U.edgeInner_mul_left]
  rw [U.edgeInner_congr_right (F:=edgeAvg η*W.1) hp,
    U.edgeInner_congr_right (F:=edgeAvg η*Z.1) hp',U.edgeInner_sub_right,U.edgeInner_sub_right]
  change U.edgeInner (edgeAvg η*Z.1) (U.streamOp κ W.1) +
    U.edgeInner (edgeAvg η*W.1) (U.streamOp κ Z.1) = _ at hcomm
  simp only [U.edgeInner_mul_left] at h1 h2 hcomm ⊢
  linarith only [h1,h2,hcomm]

end OrientedLines.Discrete.Box
