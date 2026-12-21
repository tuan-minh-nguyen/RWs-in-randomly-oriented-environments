module

public import OrientedLines.Discrete.PlaquetteOperator

/-! # The local current for the stream commutator -/

@[expose] public section
open Finset
namespace OrientedLines.Discrete.Box

variable {d : ℕ} (U : Box d)

/-- Products at perpendicular edges of the same plaquette. -/
def crossProduct (F G : Site d → Fin d → ℝ) (e e' : Site d × Fin d) : ℝ :=
  F e.1 e.2 * G e'.1 e'.2 + G e.1 e.2 * F e'.1 e'.2

/-- The four contributions of a plaquette to the commutator current. -/
noncomputable def localCurrentNum (κ : Site d → Fin d → Fin d → ℝ)
    (F G : Site d → Fin d → ℝ) (e : Site d × Fin d) : ℝ :=
  ∑ p ∈ U.plaquettes,
    let a := (p.1,p.2.1)
    let a' := (p.1+unit p.2.2,p.2.1)
    let b := (p.1,p.2.2)
    let b' := (p.1+unit p.2.1,p.2.2)
    U.plaquetteWeight p.1 p.2.1 p.2.2*κ p.1 p.2.1 p.2.2/8 *
      ((if e=a then crossProduct F G a b - crossProduct F G a b' else 0) +
       (if e=a' then crossProduct F G a' b - crossProduct F G a' b' else 0) -
       (if e=b then crossProduct F G a b - crossProduct F G a' b else 0) -
       (if e=b' then crossProduct F G a b' - crossProduct F G a' b' else 0))

/-- The current in the local stream commutator identity. -/
noncomputable def localStreamCurrent (κ : Site d → Fin d → Fin d → ℝ)
    (F G : Site d → Fin d → ℝ) (x : Site d) (i : Fin d) : ℝ :=
  U.localCurrentNum κ F G (x,i) / U.edgeWeight x i

/-- Expanding the current pairing by plaquettes. -/
theorem edgeInner_localStreamCurrent (κ : Site d → Fin d → Fin d → ℝ)
    (F G H : Site d → Fin d → ℝ) :
    U.edgeInner H (U.localStreamCurrent κ F G) =
      (∑ p ∈ U.plaquettes,
        let a := (p.1,p.2.1)
        let a' := (p.1+unit p.2.2,p.2.1)
        let b := (p.1,p.2.2)
        let b' := (p.1+unit p.2.1,p.2.2)
        U.plaquetteWeight p.1 p.2.1 p.2.2*κ p.1 p.2.1 p.2.2/8 *
          (H a.1 a.2*(crossProduct F G a b - crossProduct F G a b') +
           H a'.1 a'.2*(crossProduct F G a' b - crossProduct F G a' b') -
           H b.1 b.2*(crossProduct F G a b - crossProduct F G a' b) -
           H b'.1 b'.2*(crossProduct F G a b' - crossProduct F G a' b')))/U.volume := by
  classical
  unfold edgeInner
  congr 1
  have hc : ∀ e ∈ U.edges,
      U.edgeWeight e.1 e.2*H e.1 e.2*U.localStreamCurrent κ F G e.1 e.2 =
        H e.1 e.2*U.localCurrentNum κ F G e := by
    intro e _
    rw [localStreamCurrent,Prod.mk.eta]
    field_simp [(U.edgeWeight_pos e.1 e.2).ne']
  rw [Finset.sum_congr rfl hc]
  simp only [localCurrentNum,Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  let a := (p.1,p.2.1)
  let a' := (p.1+unit p.2.2,p.2.1)
  let b := (p.1,p.2.2)
  let b' := (p.1+unit p.2.1,p.2.2)
  let c := U.plaquetteWeight p.1 p.2.1 p.2.2*κ p.1 p.2.1 p.2.2/8
  have ha : a∈U.edges := U.mem_edges_of_mem_plaquettes_lowerA hp
  have ha' : a'∈U.edges := U.mem_edges_of_mem_plaquettes_upperA hp
  have hb : b∈U.edges := U.mem_edges_of_mem_plaquettes_lowerB hp
  have hb' : b'∈U.edges := U.mem_edges_of_mem_plaquettes_upperB hp
  have he : (∑ e ∈ U.edges, H e.1 e.2*c *
      ((if e=a then crossProduct F G a b - crossProduct F G a b' else 0) +
       (if e=a' then crossProduct F G a' b - crossProduct F G a' b' else 0) -
       (if e=b then crossProduct F G a b - crossProduct F G a' b else 0) -
       (if e=b' then crossProduct F G a b' - crossProduct F G a' b' else 0))) =
      c*(H a.1 a.2*(crossProduct F G a b - crossProduct F G a b') +
        H a'.1 a'.2*(crossProduct F G a' b - crossProduct F G a' b') -
        H b.1 b.2*(crossProduct F G a b - crossProduct F G a' b) -
        H b'.1 b'.2*(crossProduct F G a b' - crossProduct F G a' b')) := by
    simp only [mul_add,mul_sub,mul_ite,mul_zero,Finset.sum_add_distrib,Finset.sum_sub_distrib]
    rw [Finset.sum_ite_eq' U.edges a,Finset.sum_ite_eq' U.edges a',
      Finset.sum_ite_eq' U.edges b,Finset.sum_ite_eq' U.edges b']
    simp only [if_pos ha, if_pos ha',if_pos hb,if_pos hb']
    ring
  exact (Finset.sum_congr rfl fun e _=>by rw [← mul_assoc]).trans he

/-- The local stream commutator is exactly a discrete divergence pairing, for any two fields. -/
theorem edgeInner_grad_localStreamCurrent (κ : Site d → Fin d → Fin d → ℝ)
    (F G : Site d → Fin d → ℝ) (η : Site d → ℝ) :
    U.edgeInner (fun x i => edgeAvg η x i * F x i) (U.streamOp κ G) +
      U.edgeInner (fun x i => edgeAvg η x i * G x i) (U.streamOp κ F) =
        U.edgeInner (grad η) (U.localStreamCurrent κ F G) := by
  classical
  rw [U.edgeInner_streamOp,U.edgeInner_streamOp,U.edgeInner_localStreamCurrent]
  unfold streamForm
  rw [← add_div,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun p hp => ?_
  let a := (p.1,p.2.1)
  let a' := (p.1+unit p.2.2,p.2.1)
  let b := (p.1,p.2.2)
  let b' := (p.1+unit p.2.1,p.2.2)
  let c := U.plaquetteWeight p.1 p.2.1 p.2.2*κ p.1 p.2.1 p.2.2/8
  dsimp [a,a',b,b',c,crossProduct,faceA,faceB,grad,edgeAvg]
  rw [add_right_comm p.1 (unit p.2.1) (unit p.2.2)]
  ring

/-- The two pairs of opposite edges of a plaquette. -/
noncomputable def incidentEdge (p : ↥U.plaquettes) (j : Fin 4) : ↥U.edges :=
  match j.val with
  | 0 => U.lowerA p
  | 1 => U.upperA p
  | 2 => U.lowerB p
  | _ => U.upperB p

private def incidentDirection (p : ↥U.plaquettes) (j : Fin 4) : Fin d :=
  if j.val < 2 then p.val.2.2 else p.val.2.1

private theorem incidentEdge_injective (j : Fin 4) :
    Function.Injective (fun p : ↥U.plaquettes => (U.incidentEdge p j,U.incidentDirection p j)) := by
  fin_cases j
  · exact U.lowerA_injective
  · exact U.upperA_injective
  · exact U.lowerB_injective
  · exact U.upperB_injective

private theorem incidentEdge_weight (p : ↥U.plaquettes) (j : Fin 4) :
    U.plaquetteWeight p.val.1 p.val.2.1 p.val.2.2 ≤
      2*U.edgeWeight (U.incidentEdge p j).val.1 (U.incidentEdge p j).val.2 := by
  fin_cases j
  · exact U.plaquetteWeight_lowerA_le p
  · exact U.plaquetteWeight_upperA_le p
  · exact U.plaquetteWeight_lowerB_le p
  · exact U.plaquetteWeight_upperB_le p

private theorem sum_incident_scaled_sq_le (hU : 0<U.volume) (H : Site d → Fin d → ℝ) (j : Fin 4) :
    (∑ p : ↥U.plaquettes, (U.plaquetteScale p*H (U.incidentEdge p j).val.1 (U.incidentEdge p j).val.2)^2) ≤
      2*(d:ℝ)*U.edgeInner H H := by
  let z := U.weightedEdgeRestrict H
  have h (p : ↥U.plaquettes) :
      (U.plaquetteScale p*H (U.incidentEdge p j).val.1 (U.incidentEdge p j).val.2)^2 ≤
        2*(z.ofLp (U.incidentEdge p j))^2 := by
    have hh := U.sq_scaled_incident_le hU p (U.incidentEdge p j) (U.incidentEdge_weight p j) z
    dsimp [z] at hh
    rw [mul_div_cancel_left₀ _ (U.edgeScale_pos hU _).ne'] at hh
    exact hh
  calc
    _ ≤ ∑ p : ↥U.plaquettes, 2*(z.ofLp (U.incidentEdge p j))^2 := Finset.sum_le_sum fun p _=>h p
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      have hh := U.sum_sq_incident_le _ (U.incidentEdge_injective j) z
      change (∑ p : ↥U.plaquettes,(z.ofLp (U.incidentEdge p j))^2)≤(d:ℝ)*‖z‖^2 at hh
      rw [U.norm_sq_weightedEdgeRestrict] at hh
      linarith only [hh]

private theorem sum_incident_product_le (hU : 0<U.volume)
    (H G : Site d → Fin d → ℝ) (j k : Fin 4) :
    (∑ p : ↥U.plaquettes, (U.plaquetteWeight p.val.1 p.val.2.1 p.val.2.2/U.volume)*
      |H (U.incidentEdge p j).val.1 (U.incidentEdge p j).val.2| *
      |G (U.incidentEdge p k).val.1 (U.incidentEdge p k).val.2|) ≤
        2*(d:ℝ)*Real.sqrt (U.edgeInner H H)*Real.sqrt (U.edgeInner G G) := by
  let X := fun p : ↥U.plaquettes => U.plaquetteScale p*|H (U.incidentEdge p j).val.1 (U.incidentEdge p j).val.2|
  let Y := fun p : ↥U.plaquettes => U.plaquetteScale p*|G (U.incidentEdge p k).val.1 (U.incidentEdge p k).val.2|
  have hX : ∀ p, 0≤X p := fun p => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  have hY : ∀ p, 0≤Y p := fun p => mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  have hXY (p : ↥U.plaquettes) :
      (U.plaquetteWeight p.val.1 p.val.2.1 p.val.2.2/U.volume)*
      |H (U.incidentEdge p j).val.1 (U.incidentEdge p j).val.2| *
      |G (U.incidentEdge p k).val.1 (U.incidentEdge p k).val.2| = X p*Y p := by
    have h : (U.plaquetteScale p)^2 = U.plaquetteWeight p.val.1 p.val.2.1 p.val.2.2/U.volume := by
      unfold plaquetteScale
      exact Real.sq_sqrt (div_nonneg (Finset.prod_nonneg fun _ _=>(U.faceWeight_pos _ _).le) (Nat.cast_nonneg _))
    dsimp [X,Y]
    rw [← h]
    ring
  have h1 : (∑ p, (X p)^2)≤2*(d:ℝ)*U.edgeInner H H := by
    simpa only [X,mul_pow,sq_abs] using U.sum_incident_scaled_sq_le hU H j
  have h2 : (∑ p, (Y p)^2)≤2*(d:ℝ)*U.edgeInner G G := by
    simpa only [Y,mul_pow,sq_abs] using U.sum_incident_scaled_sq_le hU G k
  rw [Finset.sum_congr rfl (fun p _=>hXY p)]
  refine (OrientedLines.sum_mul_le_sqrt_mul_sqrt Finset.univ X Y (fun p _=>hX p) (fun p _=>hY p)).trans ?_
  calc
    _ ≤ Real.sqrt (2*(d:ℝ)*U.edgeInner H H)*Real.sqrt (2*(d:ℝ)*U.edgeInner G G) :=
      mul_le_mul (Real.sqrt_le_sqrt h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    _ = _ := by rw [Real.sqrt_mul (by positivity : 0≤2*(d:ℝ)),Real.sqrt_mul (by positivity : 0≤2*(d:ℝ))]
                calc _ = (Real.sqrt (2*(d:ℝ)))^2*Real.sqrt (U.edgeInner H H)*Real.sqrt (U.edgeInner G G) := by ring
                     _ = _ := by rw [Real.sq_sqrt (by positivity : 0≤2*(d:ℝ))]

/-- A single contribution to the current bound, with both fields at incident edges. -/
private theorem abs_incident_cross_sum_le (hU : 0<U.volume)
    (κ : Site d → Fin d → Fin d → ℝ) (F G H : Site d → Fin d → ℝ)
    {K M : ℝ} (hK : 0≤K) (hM : 0≤M)
    (hκ : ∀ p∈U.plaquettes, |κ p.1 p.2.1 p.2.2|≤K)
    (hF : ∀ e∈U.edges, |F e.1 e.2|≤M) (i j k : Fin 4) :
    |∑ p : ↥U.plaquettes, (U.plaquetteWeight p.val.1 p.val.2.1 p.val.2.2/U.volume)*
      κ p.val.1 p.val.2.1 p.val.2.2 / 8 *
      H (U.incidentEdge p i).val.1 (U.incidentEdge p i).val.2 *
      crossProduct F G (U.incidentEdge p j).val (U.incidentEdge p k).val| ≤
        (d:ℝ)/2*K*M*Real.sqrt (U.edgeInner H H)*Real.sqrt (U.edgeInner G G) := by
  let a := fun p : ↥U.plaquettes => U.plaquetteWeight p.val.1 p.val.2.1 p.val.2.2/U.volume
  let b := fun p : ↥U.plaquettes => |H (U.incidentEdge p i).val.1 (U.incidentEdge p i).val.2|
  let g := fun (t : Fin 4) (p : ↥U.plaquettes) => |G (U.incidentEdge p t).val.1 (U.incidentEdge p t).val.2|
  have ha (p) : 0≤a p := div_nonneg (Finset.prod_nonneg fun _ _=>(U.faceWeight_pos _ _).le) (Nat.cast_nonneg _)
  have hb (p) : 0≤b p := abs_nonneg _
  have hg (t) (p) : 0≤g t p := abs_nonneg _
  have hc (p : ↥U.plaquettes) : |crossProduct F G (U.incidentEdge p j).val (U.incidentEdge p k).val|≤M*(g j p+g k p) := by
    unfold crossProduct
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,mul_add]
    have h1 := mul_le_mul_of_nonneg_right (hF _ (U.incidentEdge p j).property) (hg k p)
    have h2 := mul_le_mul_of_nonneg_left (hF _ (U.incidentEdge p k).property) (hg j p)
    change |F (U.incidentEdge p j).val.1 (U.incidentEdge p j).val.2| * g k p +
      g j p * |F (U.incidentEdge p k).val.1 (U.incidentEdge p k).val.2| ≤ _
    linarith only [h1,h2]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm (p : ↥U.plaquettes) :
      |a p*κ p.val.1 p.val.2.1 p.val.2.2/8 *
        H (U.incidentEdge p i).val.1 (U.incidentEdge p i).val.2 *
        crossProduct F G (U.incidentEdge p j).val (U.incidentEdge p k).val| ≤
          K*M/8*(a p*b p*g j p+a p*b p*g k p) := by
    rw [abs_mul,abs_mul,abs_div,abs_mul,abs_of_nonneg (ha p),abs_of_pos (by norm_num : (0:ℝ)<8)]
    have hh := mul_le_mul_of_nonneg_left (hκ p.val p.property) (ha p)
    have h1 := div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ)≤8)
    have h2 := mul_le_mul_of_nonneg_right h1 (hb p)
    have h3 := mul_le_mul h2 (hc p) (abs_nonneg _) (mul_nonneg (div_nonneg (mul_nonneg (ha p) hK) (by norm_num)) (hb p))
    exact h3.trans_eq (by dsimp [b]; ring)
  refine (Finset.sum_le_sum fun p _=>hterm p).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  have h1 := U.sum_incident_product_le hU H G i j
  have h2 := U.sum_incident_product_le hU H G i k
  change (∑ p,a p*b p*g j p)≤_ at h1
  change (∑ p,a p*b p*g k p)≤_ at h2
  have hh := mul_le_mul_of_nonneg_left (add_le_add h1 h2) (by positivity : 0≤K*M/8)
  exact hh.trans_eq (by ring)

/-- The local current estimate in Section 5.2. -/
theorem localStreamCurrent_norm_le (hU : 0<U.volume)
    (κ : Site d → Fin d → Fin d → ℝ) (F G : Site d → Fin d → ℝ)
    {K M : ℝ} (hK : 0≤K) (hM : 0≤M)
    (hκ : ∀ p∈U.plaquettes, |κ p.1 p.2.1 p.2.2|≤K)
    (hF : ∀ e∈U.edges, |F e.1 e.2|≤M) :
    Real.sqrt (U.edgeInner (U.localStreamCurrent κ F G) (U.localStreamCurrent κ F G)) ≤
      4*(d:ℝ)*K*M*Real.sqrt (U.edgeInner G G) := by
  let H := U.localStreamCurrent κ F G
  let B (i j k : Fin 4) : ℝ := ∑ p : ↥U.plaquettes,
    (U.plaquetteWeight p.val.1 p.val.2.1 p.val.2.2/U.volume)*κ p.val.1 p.val.2.1 p.val.2.2/8 *
    H (U.incidentEdge p i).val.1 (U.incidentEdge p i).val.2 *
    crossProduct F G (U.incidentEdge p j).val (U.incidentEdge p k).val
  have hB (i j k : Fin 4) : |B i j k| ≤
      (d:ℝ)/2*K*M*Real.sqrt (U.edgeInner H H)*Real.sqrt (U.edgeInner G G) :=
    U.abs_incident_cross_sum_le hU κ F G H hK hM hκ hF i j k
  have he : U.edgeInner H H =
      B 0 0 2 - B 0 0 3 + B 1 1 2 - B 1 1 3 -
      B 2 0 2 + B 2 1 2 - B 3 0 3 + B 3 1 3 := by
    conv_lhs => rw [show H=U.localStreamCurrent κ F G from rfl,U.edgeInner_localStreamCurrent]
    rw [Finset.sum_div]
    let f (p : Site d × Fin d × Fin d) : ℝ :=
      let a := (p.1,p.2.1)
      let a' := (p.1+unit p.2.2,p.2.1)
      let b := (p.1,p.2.2)
      let b' := (p.1+unit p.2.1,p.2.2)
      (U.plaquetteWeight p.1 p.2.1 p.2.2*κ p.1 p.2.1 p.2.2/8 *
        (H a.1 a.2*(crossProduct F G a b-crossProduct F G a b') +
         H a'.1 a'.2*(crossProduct F G a' b-crossProduct F G a' b') -
         H b.1 b.2*(crossProduct F G a b-crossProduct F G a' b) -
         H b'.1 b'.2*(crossProduct F G a b'-crossProduct F G a' b')))/U.volume
    change ∑ p ∈ U.plaquettes, f p = _
    rw [Finset.sum_subtype U.plaquettes (fun _=>Iff.rfl) f]
    unfold B
    simp only [← Finset.sum_add_distrib,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun p _=>?_
    dsimp [f,incidentEdge,lowerA,upperA,lowerB,upperB]
    field_simp [show (U.volume:ℝ)≠0 by exact_mod_cast hU.ne']
    <;> ring
  have hle : U.edgeInner H H ≤ 4*(d:ℝ)*K*M*Real.sqrt (U.edgeInner H H)*Real.sqrt (U.edgeInner G G) := by
    have h₁ := abs_le.mp (hB 0 0 2)
    have h₂ := abs_le.mp (hB 0 0 3)
    have h₃ := abs_le.mp (hB 1 1 2)
    have h₄ := abs_le.mp (hB 1 1 3)
    have h₅ := abs_le.mp (hB 2 0 2)
    have h₆ := abs_le.mp (hB 2 1 2)
    have h₇ := abs_le.mp (hB 3 0 3)
    have h₈ := abs_le.mp (hB 3 1 3)
    calc U.edgeInner H H = _ := he
      _ ≤ _ := by linarith only [h₁.2,h₂.1,h₃.2,h₄.1,h₅.1,h₆.2,h₇.1,h₈.2]
  change Real.sqrt (U.edgeInner H H) ≤ _
  by_cases hh : 0 < Real.sqrt (U.edgeInner H H)
  · apply le_of_mul_le_mul_right _ hh
    rw [← pow_two,Real.sq_sqrt (U.edgeInner_self_nonneg H)]
    exact hle.trans_eq (by ring)
  · have hz : Real.sqrt (U.edgeInner H H)=0 := le_antisymm (le_of_not_gt hh) (Real.sqrt_nonneg _)
    rw [hz]
    positivity

end OrientedLines.Discrete.Box
