module

public import OrientedLines.Discrete.FreeDirection
public import OrientedLines.Discrete.GluingIdentity
public import OrientedLines.Discrete.MeanSplit
public import OrientedLines.Discrete.TrialBound
public import OrientedLines.Discrete.Corrector

/-!
# Deterministic trial estimates for the comparison of mean energies

Lemma 4.4 uses the orthogonal projection onto the gradients of each cell.
The finite-cell summation by parts identity, the projection estimate, and
the corrected trial fields are proved below with the cell weights.
-/

@[expose] public section

open OrientedLines.Analysis
namespace OrientedLines.Discrete.Box
variable {d : ℕ} (U : Box d)

/-- The orthogonal projection of the stream of a gradient has a solenoidal remainder. -/
theorem exists_grad_projection (hU : 0 < U.volume) (G : U.edgeSupported) :
    ∃ f : Site d → ℝ, (G : Site d → Fin d → ℝ) - U.restrictEdge (grad f) ∈ U.solZero := by
  obtain ⟨P,hP,horth⟩ := Analysis.exists_mem_sub_mem_orthog (U.suppBil_pos hU) U.gradSub G
  obtain ⟨f,rfl⟩ := hP
  rw [← U.solSub_eq_orthog] at horth
  exact ⟨f,horth⟩

/-- Lemma 4.4, (proj), with the exact weighted cell pairing.
The field v is half the original drift. -/
theorem edgeInner_streamOp_grad_eq_interior (κ : Site d → Fin d → Fin d → ℝ)
    (hκ : ∀ x i j, κ x i j = -κ x j i) (v : Site d → Fin d → ℝ)
    (hv : ∀ x i, v (x + unit i) i = v x i)
    (hc : ∀ x i, (∑ j, (κ x i j - κ (x - unit j) i j)) = -4*v x i)
    (u f : Site d → ℝ) (hu : u ∈ U.zeroBoundary) :
    U.edgeInner (U.streamOp κ (grad u)) (grad f) =
      2 * (∑ x ∈ U.interior, u x * ∑ i, v x i * (f (x + unit i)-f (x-unit i))) / U.volume := by
  rw [U.edgeInner_comm,U.edgeInner_streamOp,U.streamForm_skew,← U.edgeInner_streamOp,U.edgeInner_grad]
  unfold Box.inner
  rw [← neg_div]
  congr 1
  have hsub := U.interior_subset_vertices
  have hsum : (∑ x ∈ U.vertices, U.vertexWeight x * u x * U.adjDiv (U.streamOp κ (grad f)) x) =
      ∑ x ∈ U.interior, U.vertexWeight x * u x * U.adjDiv (U.streamOp κ (grad f)) x := by
    symm
    apply Finset.sum_subset hsub
    intro x _ hx
    rw [hu x hx]
    ring
  rw [hsum,← Finset.sum_neg_distrib,Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx => ?_
  have h := U.adjDiv_alpha_interior hx κ hκ v hv hc 0 f
  simp only [zero_smul,zero_add,zero_div,zero_mul] at h
  rw [U.vertexWeight_interior hx,one_mul]
  have hd : U.adjDiv (U.streamOp κ (grad f)) x =
      -2 * ∑ i, v x i * (f (x+unit i)-f (x-unit i)) := by linarith
  rw [hd]
  ring

/-- The squared centered differences over interior vertices are bounded by four
times the weighted edge energy. -/
theorem sum_interior_centered_sq_le (f : Site d → ℝ) :
    (∑ x ∈ U.interior, ∑ i, (f (x+unit i)-f (x-unit i))^2) ≤
      4 * (∑ e ∈ U.edges, U.edgeWeight e.1 e.2 * grad f e.1 e.2 * grad f e.1 e.2) := by
  classical
  rw [U.sum_edges (fun x i => U.edgeWeight x i * grad f x i * grad f x i),
    Finset.sum_comm,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  have hfwd : (∑ x ∈ U.interior, (grad f x i)^2) ≤
      ∑ x ∈ U.edgeSet i, U.edgeWeight x i * grad f x i * grad f x i := by
    calc
      _ = ∑ x ∈ U.interior, U.edgeWeight x i * grad f x i * grad f x i := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [U.edgeWeight_interior hx]
        ring
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx => U.mem_edgeSet_iff.2 ⟨U.interior_subset_vertices hx,U.add_unit_mem_vertices hx i⟩)
        (fun x _ _ => by rw [mul_assoc,← pow_two]; exact mul_nonneg (U.edgeWeight_pos x i).le (sq_nonneg _))
  have hbwd : (∑ x ∈ U.interior, (grad f (x-unit i) i)^2) ≤
      ∑ x ∈ U.edgeSet i, U.edgeWeight x i * grad f x i * grad f x i := by
    calc
      _ = ∑ x ∈ U.interior, U.edgeWeight (x-unit i) i * grad f (x-unit i) i * grad f (x-unit i) i := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [U.edgeWeight_sub_unit hx]
        ring
      _ = ∑ x ∈ U.interior.image (· - unit i), U.edgeWeight x i * grad f x i * grad f x i := by
        rw [Finset.sum_image]
        intro x _ y _ h
        exact sub_left_injective h
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg
        (fun x hx => by
          obtain ⟨y,hy,rfl⟩ := Finset.mem_image.1 hx
          exact U.mem_edgeSet_iff.2 ⟨U.sub_unit_mem_vertices hy i,by simpa using U.interior_subset_vertices hy⟩)
        (fun x _ _ => by rw [mul_assoc,← pow_two]; exact mul_nonneg (U.edgeWeight_pos x i).le (sq_nonneg _))
  have hterm : (∑ x ∈ U.interior, (f (x+unit i)-f (x-unit i))^2) ≤
      2 * (∑ x ∈ U.interior, (grad f x i)^2) + 2 * (∑ x ∈ U.interior, (grad f (x-unit i) i)^2) := by
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x hx
    unfold grad
    rw [sub_add_cancel]
    nlinarith [sq_nonneg (f (x+unit i)-f x-(f x-f (x-unit i)))]
  linarith


/-- Lemma 4.4, (proj): the orthogonal gradient projection of the stream
of a zero-boundary potential has squared norm at most
(16 |Q|^{-1} ∑_{x∈Q°} ∑_i |v_i(x)u(x)|²). -/
theorem exists_stream_projection_bound (hU : 0 < U.volume)
    (κ : Site d → Fin d → Fin d → ℝ)
    (hκ : ∀ x i j, κ x i j = -κ x j i) (v : Site d → Fin d → ℝ)
    (hv : ∀ x i, v (x + unit i) i = v x i)
    (hc : ∀ x i, (∑ j, (κ x i j - κ (x - unit j) i j)) = -4*v x i)
    (u : Site d → ℝ) (hu : u ∈ U.zeroBoundary) :
    ∃ f : Site d → ℝ,
      U.streamOp κ (grad u) - U.restrictEdge (grad f) ∈ U.solZero ∧
      U.edgeInner (grad f) (grad f) ≤
        16 * (∑ x ∈ U.interior, ∑ i, (u x * v x i)^2) / U.volume := by
  classical
  obtain ⟨f,hf⟩ := U.exists_grad_projection hU
    ⟨U.streamOp κ (grad u),U.streamOp_mem_edgeSupported κ (grad u)⟩
  refine ⟨f,hf,?_⟩
  have heuler := hf.2 f
  change U.edgeInner (U.streamOp κ (grad u) - U.restrictEdge (grad f)) (grad f) = 0 at heuler
  rw [U.edgeInner_sub_left,U.edgeInner_restrictEdge_left,sub_eq_zero] at heuler
  rw [U.edgeInner_streamOp_grad_eq_interior κ hκ v hv hc u f hu] at heuler
  let S := ∑ x ∈ U.interior, ∑ i, (u x * v x i)^2
  let D := ∑ x ∈ U.interior, u x * ∑ i, v x i * (f (x+unit i)-f (x-unit i))
  let E := ∑ e ∈ U.edges, U.edgeWeight e.1 e.2 * grad f e.1 e.2 * grad f e.1 e.2
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hE : 0 ≤ E := by
    apply Finset.sum_nonneg
    intro e he
    rw [mul_assoc,← pow_two]
    exact mul_nonneg (U.edgeWeight_pos e.1 e.2).le (sq_nonneg _)
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq (U.interior ×ˢ (Finset.univ : Finset (Fin d)))
    (fun p => u p.1 * v p.1 p.2)
    (fun p => f (p.1+unit p.2)-f (p.1-unit p.2))
  rw [Finset.sum_product,Finset.sum_product,Finset.sum_product] at hCS
  have hD : (∑ x ∈ U.interior, ∑ i, u x * v x i * (f (x+unit i)-f (x-unit i))) = D := by
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [hD] at hCS
  change D^2 ≤ S * _ at hCS
  have hsq : D^2 ≤ S*(4*E) := hCS.trans (mul_le_mul_of_nonneg_left
    (U.sum_interior_centered_sq_le f) hS)
  have hV : (0:ℝ) < U.volume := by exact_mod_cast hU
  change 2*D/(U.volume:ℝ) = E/(U.volume:ℝ) at heuler
  have hED : E = 2*D := by
    exact (div_left_inj' hV.ne').1 heuler.symm
  have hEsq : E^2 ≤ (16*S)*E := by
    nlinarith [congrArg (fun r : ℝ => r^2) hED]
  have hbound := le_of_sq_le_mul hE (by positivity : 0 ≤ 16*S) hEsq
  change E/(U.volume:ℝ) ≤ 16*S/(U.volume:ℝ)
  exact div_le_div_of_nonneg_right hbound hV.le

end OrientedLines.Discrete.Box
namespace OrientedLines.Discrete.Box
variable {d : ℕ} (U : Box d)

theorem streamOp_add_coeff (κ κ' : Site d → Fin d → Fin d → ℝ) (Q : Site d → Fin d → ℝ) :
    U.streamOp (κ+κ') Q = U.streamOp κ Q + U.streamOp κ' Q := by
  funext x i
  simp only [streamOp,Pi.add_apply,← add_div]
  congr 1
  unfold streamNum
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun p _ => by simp only [Pi.add_apply]; ring

/-- Lemma 4.4, (correct), in the weighted pair representation of the energy. -/
theorem Ypair_correct (κ₀ κ₁ : Site d → Fin d → Fin d → ℝ)
    (F G j P : Site d → Fin d → ℝ) (u : Site d → ℝ) (p q : Fin d → ℝ) :
    U.Ypair (κ₀+κ₁) (F+grad u, G+j+(U.streamOp κ₁ (grad u)-P)) =
      U.Ypair κ₀ (constField p+grad u,constField q+j) +
        (F-constField p,G-U.streamOp κ₁ F-constField q-U.streamOp κ₀ (F-constField p)) -
        (0,P) := by
  refine Prod.ext ?_ ?_
  · change F+grad u = constField p+grad u+(F-constField p)-0
    abel
  · change G+j+(U.streamOp κ₁ (grad u)-P)-U.streamOp (κ₀+κ₁) (F+grad u) =
      (constField q+j-U.streamOp κ₀ (constField p+grad u))+
        (G-U.streamOp κ₁ F-constField q-U.streamOp κ₀ (F-constField p))-P
    rw [U.streamOp_add_coeff,U.streamOp_add,U.streamOp_add,U.streamOp_add,
      ← U.streamHom_apply κ₀ (F-constField p),map_sub]
    simp only [U.streamHom_apply]
    abel

end OrientedLines.Discrete.Box

namespace OrientedLines.Discrete.Partition
variable {d : ℕ} {U : Box d} (P : Partition U)

/-- Local zero-boundary potential and solenoidal corrections to an admissible pair
give an admissible pair after gluing. Its transformed field is the weighted
average of the local transformed fields. -/
theorem exists_gluePair_corrected (hU : 0 < U.volume) (σ : Site d → Fin d → ℝ)
    (κ : Site d → Fin d → Fin d → ℝ) {p q : Fin d → ℝ} {z : EdgePair d}
    (hz : U.IsAdmissible p q z) (u : P.Index → Site d → ℝ)
    (hu : ∀ k, u k ∈ (P.cell k).zeroBoundary) (j : P.Index → Site d → Fin d → ℝ)
    (hj : ∀ k, j k ∈ (P.cell k).solZero) :
    let zc : P.Index → EdgePair d := fun k => (z.1+grad (u k),z.2+j k)
    ∃ w : EdgePair d, U.IsAdmissible p q w ∧
      ∀ y : EdgePair d, ∑ k : P.Index, P.cellFraction k *
          (P.cell k).pairForm σ ((P.cell k).Ypair κ (zc k)) y =
        U.pairForm σ (U.Ypair κ w) y := by
  classical
  dsimp only
  let w : EdgePair d := (z.1+grad (P.glue u),z.2+P.glueEdge j)
  have hadm : U.IsAdmissible p q w := by
    constructor
    · change z.1+grad (P.glue u)-constField p ∈ U.potZero
      rw [show z.1+grad (P.glue u)-constField p = (z.1-constField p)+grad (P.glue u) by abel]
      exact U.potZero.add_mem hz.1 (P.grad_glue_mem_potZero hu)
    · change z.2+P.glueEdge j-constField q ∈ U.solZero
      rw [show z.2+P.glueEdge j-constField q = (z.2-constField q)+P.glueEdge j by abel]
      exact U.solZero.add_mem hz.2 (P.glueEdge_mem_solZero hj)
  refine ⟨w,hadm,fun y => ?_⟩
  let zc : P.Index → EdgePair d := fun k => (z.1+grad (u k),z.2+j k)
  change ∑ k : P.Index, P.cellFraction k * (P.cell k).pairForm σ ((P.cell k).Ypair κ (zc k)) y = _
  rw [P.sum_cells_pairForm_left]
  have hfst : ∀ k, ∀ e ∈ (P.cell k).edges, (zc k).1 e.1 e.2 = w.1 e.1 e.2 := by
    intro k e he
    change z.1 e.1 e.2 + grad (u k) e.1 e.2 = z.1 e.1 e.2 + grad (P.glue u) e.1 e.2
    rw [P.grad_glue_eq_of_mem_edges hu he]
  have hstream (k : P.Index) : (P.cell k).streamOp κ (zc k).1 = (P.cell k).streamOp κ w.1 :=
    (P.cell k).streamOp_congr κ (hfst k)
  apply U.pairForm_congr σ
  · intro e he
    exact P.glueEdge_eq_of_forall hfst he
  · intro e he
    have hdecomp : (fun k => ((P.cell k).Ypair κ (zc k)).2) =
        fun k => (zc k).2 - (P.cell k).streamOp κ w.1 := by
      funext k
      change (zc k).2 - (P.cell k).streamOp κ (zc k).1 = _
      rw [hstream]
    rw [hdecomp,P.glueEdge_sub,← P.streamOp_glue hU κ w.1]
    have hz' : (fun k => (zc k).2) = fun k => z.2+j k := rfl
    rw [hz',P.glueEdge_add]
    change P.glueEdge (fun _ => z.2) e.1 e.2 + P.glueEdge j e.1 e.2 -
      U.streamOp κ w.1 e.1 e.2 = z.2 e.1 e.2 + P.glueEdge j e.1 e.2 - U.streamOp κ w.1 e.1 e.2
    rw [P.glueEdge_const z.2 he]

/-- The corrected trial energy on the whole cell is bounded by the weighted
sum of local corrected trial energies (Lemma 4.4, (trial)). -/
theorem coarseForm_le_sum_corrected (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 ≤ σ x i)
    (κ : Site d → Fin d → Fin d → ℝ) {p q : Fin d → ℝ} {z : EdgePair d}
    (hz : U.IsAdmissible p q z) (u : P.Index → Site d → ℝ)
    (hu : ∀ k, u k ∈ (P.cell k).zeroBoundary) (j : P.Index → Site d → Fin d → ℝ)
    (hj : ∀ k, j k ∈ (P.cell k).solZero) :
    U.coarseForm σ κ p q ≤ ∑ k : P.Index, P.cellFraction k *
      (P.cell k).energy σ κ (z.1+grad (u k),z.2+j k) := by
  obtain ⟨w,hw,hglue⟩ := P.exists_gluePair_corrected hU σ κ hz u hu j hj
  let Y := U.Ypair κ w
  let A := fun k : P.Index => (P.cell k).Ypair κ (z.1+grad (u k),z.2+j k)
  have hnonneg : 0 ≤ ∑ k : P.Index, P.cellFraction k * (P.cell k).pairForm σ (A k-Y) (A k-Y) := by
    apply Finset.sum_nonneg
    intro k hk
    apply mul_nonneg (by unfold cellFraction; positivity)
    exact add_nonneg ((P.cell k).edgeInner_mulHom_self_nonneg hσ _) 
      ((P.cell k).edgeInner_mulHom_self_nonneg (fun x i => inv_nonneg.2 (hσ x i)) _)
  have hterm (k : P.Index) : (P.cell k).pairForm σ (A k-Y) (A k-Y) =
      (P.cell k).pairForm σ (A k) (A k) - 2*(P.cell k).pairForm σ (A k) Y +
        (P.cell k).pairForm σ Y Y := by
    rw [Box.pairForm_sub_left,Box.pairForm_sub_right,Box.pairForm_sub_right,
      (P.cell k).pairForm_comm σ Y (A k)]
    ring
  have hsum : ∑ k : P.Index, P.cellFraction k * (P.cell k).pairForm σ (A k-Y) (A k-Y) =
      (∑ k : P.Index, P.cellFraction k * (P.cell k).pairForm σ (A k) (A k)) -
        2 * (∑ k : P.Index, P.cellFraction k * (P.cell k).pairForm σ (A k) Y) +
        ∑ k : P.Index, P.cellFraction k * (P.cell k).pairForm σ Y Y := by
    rw [Finset.mul_sum,← Finset.sum_sub_distrib,← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by rw [hterm]; ring
  rw [hsum] at hnonneg
  specialize hglue Y
  change ∑ k : P.Index, P.cellFraction k * (P.cell k).pairForm σ (A k) Y = U.pairForm σ Y Y at hglue
  rw [hglue, P.sum_cells_pairForm σ Y Y] at hnonneg
  have hb : U.pairForm σ Y Y ≤ ∑ k : P.Index, P.cellFraction k * (P.cell k).pairForm σ (A k) (A k) := by linarith
  rw [← U.energy_eq_pairForm] at hb
  exact (U.minEnergy_le hσ κ hw).trans hb
end OrientedLines.Discrete.Partition
namespace OrientedLines.Discrete.Partition
variable {d : ℕ} {U : Box d} (P : Partition U)

/-- The minimizing fields at the finer cutoff, evaluated at the local means
of the coarse pair, give the trial in Lemma 4.4. We retain both error fields
of (correct), including the estimate on the gradient projection. -/
theorem exists_meanComp_trial (hU : 0 < U.volume) (ν : ℝ) (hν : 0 < ν)
    (κ₀ κ₁ : Site d → Fin d → Fin d → ℝ)
    (hκ : ∀ x i j, κ₁ x i j = -κ₁ x j i) (v : Site d → Fin d → ℝ)
    (hv : ∀ x i, v (x + unit i) i = v x i)
    (hc : ∀ x i, (∑ j, (κ₁ x i j-κ₁ (x-unit j) i j)) = -4*v x i)
    {p q : Fin d → ℝ} {z : EdgePair d} (hz : U.IsAdmissible p q z) :
    let σ := fun (_ : Site d) (_ : Fin d) => ν
    let pQ := fun k : P.Index => (P.cell k).edgeMean z.1
    let qQ := fun k : P.Index => (P.cell k).edgeMean (z.2-(P.cell k).streamOp κ₁ z.1)
    let Z := fun k : P.Index =>
      (P.cell k).minimiser (P.cell_volume_pos k) (fun _ _ => hν) κ₀ (pQ k,qQ k)
    let Y := fun k : P.Index => (P.cell k).Ypair κ₀ (Z k)
    let E := fun k : P.Index => (z.1-constField (pQ k),
      z.2-(P.cell k).streamOp κ₁ z.1-constField (qQ k)-
        (P.cell k).streamOp κ₀ (z.1-constField (pQ k)))
    ∃ u f : P.Index → Site d → ℝ,
      (∀ k, u k ∈ (P.cell k).zeroBoundary ∧
        (Z k).1 = constField (pQ k) + grad (u k) ∧
        (P.cell k).edgeInner (grad (f k)) (grad (f k)) ≤
          16*(∑ x ∈ (P.cell k).interior,∑ i, (u k x*v x i)^2)/(P.cell k).volume) ∧
      (let D := fun k : P.Index => ((0 : Site d → Fin d → ℝ),
          (P.cell k).restrictEdge (grad (f k)))
       U.coarseForm σ (κ₀+κ₁) p q ≤
        ∑ k : P.Index, P.cellFraction k * (P.cell k).pairForm σ
          (Y k+E k-D k) (Y k+E k-D k)) := by
  classical
  dsimp only
  let σ := fun (_ : Site d) (_ : Fin d) => ν
  let pQ := fun k : P.Index => (P.cell k).edgeMean z.1
  let qQ := fun k : P.Index => (P.cell k).edgeMean (z.2-(P.cell k).streamOp κ₁ z.1)
  let Z := fun k : P.Index =>
      (P.cell k).minimiser (P.cell_volume_pos k) (fun _ _ => hν) κ₀ (pQ k,qQ k)
  let Y := fun k : P.Index => (P.cell k).Ypair κ₀ (Z k)
  let E := fun k : P.Index => (z.1-constField (pQ k),
      z.2-(P.cell k).streamOp κ₁ z.1-constField (qQ k)-
        (P.cell k).streamOp κ₀ (z.1-constField (pQ k)))
  have hZ (k : P.Index) : (P.cell k).IsAdmissible (pQ k) (qQ k) (Z k) :=
    (P.cell k).isAdmissible_minimiser (P.cell_volume_pos k) (fun _ _ => hν) κ₀ (pQ k,qQ k)
  have hpot (k : P.Index) := (hZ k).1
  choose u hu hgrad using fun k => (P.cell k).mem_potZero.1 (hpot k)
  have hZfst (k : P.Index) : (Z k).1 = constField (pQ k)+grad (u k) := by
    rw [hgrad]
    abel
  let j := fun k : P.Index => (Z k).2-constField (qQ k)
  have hj (k : P.Index) : j k ∈ (P.cell k).solZero := (hZ k).2
  choose f hf hbound using fun k => (P.cell k).exists_stream_projection_bound
    (P.cell_volume_pos k) κ₁ hκ v hv hc (u k) (hu k)
  refine ⟨u,f,fun k => ⟨hu k,hZfst k,hbound k⟩,?_⟩
  let D := fun k : P.Index => ((0 : Site d → Fin d → ℝ),(P.cell k).restrictEdge (grad (f k)))
  change U.coarseForm σ (κ₀+κ₁) p q ≤
    ∑ k : P.Index, P.cellFraction k * (P.cell k).pairForm σ (Y k+E k-D k) (Y k+E k-D k)
  let jc := fun k : P.Index => j k + ((P.cell k).streamOp κ₁ (grad (u k)) -
      (P.cell k).restrictEdge (grad (f k)))
  have hjc (k : P.Index) : jc k ∈ (P.cell k).solZero := (P.cell k).solZero.add_mem (hj k) (hf k)
  refine (P.coarseForm_le_sum_corrected hU (fun _ _ => hν.le) (κ₀+κ₁) hz u hu jc hjc).trans (le_of_eq ?_)
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Box.energy_eq_pairForm]
  have hcorrect := (P.cell k).Ypair_correct κ₀ κ₁ z.1 z.2 (j k)
    ((P.cell k).restrictEdge (grad (f k))) (u k) (pQ k) (qQ k)
  have hZeq : Z k = (constField (pQ k)+grad (u k),constField (qQ k)+j k) := by
    exact Prod.ext (hZfst k) (by dsimp [j]; abel)
  have hy : (P.cell k).Ypair (κ₀+κ₁) (z.1+grad (u k),z.2+jc k) = Y k+E k-D k := by
    dsimp [jc,Y,E,D]
    rw [hZeq,← hcorrect]
    congr 1
    exact Prod.ext rfl (by abel)
  rw [hy]

end OrientedLines.Discrete.Partition

namespace OrientedLines.Discrete.Box
variable {d : ℕ} (U : Box d)

/-- Young's inequality in the weighted edge pairing. -/
theorem edgeInner_add_self_young (η : ℝ) (hη : 0 < η)
    (F G : Site d → Fin d → ℝ) :
    U.edgeInner (F+G) (F+G) ≤
      (1+η)*U.edgeInner F F+(1+η⁻¹)*U.edgeInner G G := by
  have h := U.edgeInner_self_nonneg (η • F-G)
  rw [U.edgeInner_sub_left,U.edgeInner_sub_right,U.edgeInner_sub_right,
    U.edgeInner_smul_left,U.edgeInner_smul_right,U.edgeInner_smul_left,
    U.edgeInner_smul_right,U.edgeInner_comm G F] at h
  have ht := mul_nonneg (inv_nonneg.mpr hη.le) h
  rw [mul_sub,mul_sub,mul_sub] at ht
  have hne : η ≠ 0 := ne_of_gt hη
  have h' : 0 ≤ η*U.edgeInner F F - 2*U.edgeInner F G+η⁻¹*U.edgeInner G G := by
    have he : η⁻¹*(η*(η*U.edgeInner F F))-η⁻¹*(η*U.edgeInner F G)-
        (η⁻¹*(η*U.edgeInner F G)-η⁻¹*U.edgeInner G G) =
        η*U.edgeInner F F-2*U.edgeInner F G+η⁻¹*U.edgeInner G G := by
      field_simp
      ring
    rw [he] at ht
    exact ht
  rw [U.edgeInner_add_left,U.edgeInner_add_right,U.edgeInner_add_right,U.edgeInner_comm G F]
  linarith

/-- Square of the difference of the two scaled components, for constant
symmetric part ν. -/
noncomputable def pairGap (ν : ℝ) (Y : EdgePair d) : ℝ :=
  U.edgeInner (Real.sqrt ν • Y.1-(Real.sqrt ν)⁻¹ • Y.2)
    (Real.sqrt ν • Y.1-(Real.sqrt ν)⁻¹ • Y.2)

theorem pairGap_eq (ν : ℝ) (hν : 0 < ν) (Y : EdgePair d) :
    U.pairGap ν Y = U.pairForm (fun _ _ => ν) Y Y-2*U.edgeInner Y.1 Y.2 := by
  have hs : Real.sqrt ν ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hν)
  have hs2 := Real.sq_sqrt hν.le
  rw [pairGap,U.edgeInner_sub_left,U.edgeInner_sub_right,U.edgeInner_sub_right,
    U.edgeInner_smul_left,U.edgeInner_smul_left,U.edgeInner_smul_left,U.edgeInner_smul_left,
    U.edgeInner_smul_right,U.edgeInner_smul_right,U.edgeInner_smul_right,U.edgeInner_smul_right,
    U.edgeInner_comm Y.2 Y.1,pairForm,U.edgeInner_mulHom_const,U.edgeInner_mulHom_const]
  conv_rhs => rw [← hs2]
  field_simp
  ring

/-- For an admissible trial, the duality gap is bounded by its squared
difference of scaled components. -/
theorem coarseForm_sub_dot_le_pairGap (hsize : ∀ i, 0 < U.size i)
    (ν : ℝ) (hν : 0 < ν) (κ : Site d → Fin d → Fin d → ℝ)
    {p q : Fin d → ℝ} {z : EdgePair d} (hz : U.IsAdmissible p q z) :
    U.coarseForm (fun _ _ => ν) κ p q-2*(∑ i,p i*q i) ≤ U.pairGap ν (U.Ypair κ z) := by
  rw [U.pairGap_eq ν hν,← U.energy_eq_pairForm]
  have hc : U.edgeInner (U.Ypair κ z).1 (U.Ypair κ z).2 = ∑ i,p i*q i :=
    U.edgeInner_fst_residual hsize κ hz
  rw [hc]
  exact sub_le_sub_right (U.minEnergy_le (fun _ _ => hν.le) κ hz) _

/-- For the constrained minimizer, the duality gap is exactly the squared
difference of scaled components. -/
theorem coarseForm_sub_dot_eq_pairGap (hsize : ∀ i, 0 < U.size i) (hU : 0 < U.volume)
    (ν : ℝ) (hν : 0 < ν) (κ : Site d → Fin d → Fin d → ℝ) (p q : Fin d → ℝ) :
    U.coarseForm (fun _ _ => ν) κ p q-2*(∑ i,p i*q i) =
      U.pairGap ν (U.Ypair κ (U.minimiser hU (fun _ _ => hν) κ (p,q))) := by
  rw [U.pairGap_eq ν hν,← U.energy_eq_pairForm]
  have hz := U.isAdmissible_minimiser hU (fun _ _ => hν) κ (p,q)
  rw [show U.edgeInner (U.Ypair κ (U.minimiser hU (fun _ _ => hν) κ (p,q))).1
      (U.Ypair κ (U.minimiser hU (fun _ _ => hν) κ (p,q))).2 = ∑ i,p i*q i from
    U.edgeInner_fst_residual hsize κ hz]
  congr 1
  exact U.coarseForm_eq_of_isMin (fun _ _ => hν.le) hz
    (fun _ hz => U.energy_minimiser_le hU (fun _ _ => hν) κ (p,q) hz)

/-- The pointwise Young bound at the end of Lemma 4.4, with the cell weights
and the two error pairs. -/
theorem pairGap_correct_le (ν : ℝ) (hν : 0 < ν) (η : ℝ) (hη : 0 < η)
    (Y E D : EdgePair d) :
    U.pairGap ν (Y+E-D) ≤ (1+η)*U.pairGap ν Y+
      4*(1+η⁻¹)*(U.pairForm (fun _ _ => ν) E E+U.pairForm (fun _ _ => ν) D D) := by
  let F := fun Z : EdgePair d => Real.sqrt ν • Z.1-(Real.sqrt ν)⁻¹ • Z.2
  have hF : F (Y+E-D) = F Y+(F E-F D) := by
    dsimp [F]
    simp only [smul_add,smul_sub]
    abel
  have hQ (Z : EdgePair d) : U.edgeInner (F Z) (F Z) ≤
      2*U.pairForm (fun _ _ => ν) Z Z := by
    refine (U.edgeInner_sub_self_le _ _).trans_eq ?_
    rw [U.edgeInner_smul_left,U.edgeInner_smul_right,U.edgeInner_smul_left,U.edgeInner_smul_right,
      pairForm,U.edgeInner_mulHom_const,U.edgeInner_mulHom_const]
    have hs : Real.sqrt ν ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hν)
    conv_rhs => rw [← Real.sq_sqrt hν.le]
    field_simp
  change U.edgeInner (F (Y+E-D)) (F (Y+E-D)) ≤ _
  rw [hF]
  refine (U.edgeInner_add_self_young η hη _ _).trans ?_
  have hErr := (U.edgeInner_sub_self_le (F E) (F D)).trans
    (add_le_add (mul_le_mul_of_nonneg_left (hQ E) (by norm_num))
      (mul_le_mul_of_nonneg_left (hQ D) (by norm_num)))
  change U.edgeInner (F E-F D) (F E-F D) ≤ 2*(2*U.pairForm _ E E)+2*(2*U.pairForm _ D D) at hErr
  have h := mul_le_mul_of_nonneg_left hErr (show 0 ≤ 1+η⁻¹ by positivity)
  change _ ≤ (1+η)*U.edgeInner (F Y) (F Y)+_ 
  linarith only [h]

/-- The single-cell corrected trial for (initJ), before averaging over the
coarse and fine random fields. The fine datum is shifted by the mean of
the added stream on the constant gradient. -/
theorem exists_initialGap_trial (hsize : ∀ i, 0 < U.size i) (hU : 0 < U.volume)
    (ν η : ℝ) (hν : 0 < ν) (hη : 0 < η)
    (κ₀ κ₁ : Site d → Fin d → Fin d → ℝ)
    (hκ : ∀ x i j, κ₁ x i j = -κ₁ x j i) (v : Site d → Fin d → ℝ)
    (hv : ∀ x i, v (x + unit i) i = v x i)
    (hc : ∀ x i, (∑ j, (κ₁ x i j-κ₁ (x-unit j) i j)) = -4*v x i)
    (p q : Fin d → ℝ) :
    let σ := fun (_ : Site d) (_ : Fin d) => ν
    let q₀ := U.edgeMean (constField q-U.streamOp κ₁ (constField p))
    let Z := U.minimiser hU (fun _ _ => hν) κ₀ (p,q₀)
    let E : EdgePair d := (0,constField q-U.streamOp κ₁ (constField p)-constField q₀)
    ∃ u f : Site d → ℝ,
      u ∈ U.zeroBoundary ∧ Z.1 = constField p+grad u ∧
      U.edgeInner (grad f) (grad f) ≤
        16*(∑ x ∈ U.interior, ∑ i, (u x*v x i)^2)/U.volume ∧
      (let D : EdgePair d := (0,U.restrictEdge (grad f))
       U.coarseForm σ (κ₀+κ₁) p q-2*(∑ i,p i*q i) ≤
        (1+η)*(U.coarseForm σ κ₀ p q₀-2*(∑ i,p i*q₀ i))+
          4*(1+η⁻¹)*(U.pairForm σ E E+U.pairForm σ D D)) := by
  dsimp only
  let σ := fun (_ : Site d) (_ : Fin d) => ν
  let q₀ := U.edgeMean (constField q-U.streamOp κ₁ (constField p))
  let Z := U.minimiser hU (fun _ _ => hν) κ₀ (p,q₀)
  let E : EdgePair d := (0,constField q-U.streamOp κ₁ (constField p)-constField q₀)
  have hz := U.isAdmissible_minimiser hU (fun _ _ => hν) κ₀ (p,q₀)
  obtain ⟨u,hu,hgu⟩ := U.mem_potZero.1 hz.1
  have hZfst : Z.1 = constField p+grad u := by rw [hgu]; abel
  obtain ⟨f,hf,hbound⟩ := U.exists_stream_projection_bound hU κ₁ hκ v hv hc u hu
  refine ⟨u,f,hu,hZfst,hbound,?_⟩
  let D : EdgePair d := (0,U.restrictEdge (grad f))
  let j := Z.2-constField q₀
  let j' := j+(U.streamOp κ₁ (grad u)-U.restrictEdge (grad f))
  have hj : j ∈ U.solZero := hz.2
  have hj' : j' ∈ U.solZero := U.solZero.add_mem hj hf
  let w : EdgePair d := (constField p+grad u,constField q+j')
  have hw : U.IsAdmissible p q w := by
    constructor
    · change constField p+grad u-constField p ∈ U.potZero
      rw [add_sub_cancel_left]
      exact U.grad_mem_potZero hu
    · change constField q+j'-constField q ∈ U.solZero
      rwa [add_sub_cancel_left]
  have hZeq : Z = (constField p+grad u,constField q₀+j) :=
    Prod.ext hZfst (by dsimp [j]; abel)
  have hY : U.Ypair (κ₀+κ₁) w = U.Ypair κ₀ Z+E-D := by
    have h := U.Ypair_correct κ₀ κ₁ (constField p) (constField q) j
      (U.restrictEdge (grad f)) u p q₀
    rw [← hZeq] at h
    have hz0 : U.streamOp κ₀ 0 = 0 := by rw [← U.streamHom_apply κ₀,map_zero]
    simp only [sub_self,hz0,sub_zero] at h
    convert h using 1
    · congr 1
      exact Prod.ext rfl (by dsimp [w,j']; abel)
  change U.coarseForm σ (κ₀+κ₁) p q-2*(∑ i,p i*q i) ≤
    (1+η)*(U.coarseForm σ κ₀ p q₀-2*(∑ i,p i*q₀ i))+
      4*(1+η⁻¹)*(U.pairForm σ E E+U.pairForm σ D D)
  calc
    _ ≤ U.pairGap ν (U.Ypair (κ₀+κ₁) w) := U.coarseForm_sub_dot_le_pairGap hsize ν hν _ hw
    _ ≤ _ := by
      rw [hY,U.coarseForm_sub_dot_eq_pairGap hsize hU ν hν κ₀ p q₀]
      exact U.pairGap_correct_le ν hν η hη _ _ _

end OrientedLines.Discrete.Box
namespace OrientedLines.Discrete.Box
variable {d : ℕ} (U : Box d)

/-- The shift of the fine flux datum by a constant gradient does not change
the mixed gradient-flux scalar product. -/
theorem dot_edgeMean_sub_stream (hsize : ∀ i, 0 < U.size i)
    (κ : Site d → Fin d → Fin d → ℝ) (p q : Fin d → ℝ) :
    (∑ i,p i*U.edgeMean (constField q-U.streamOp κ (constField p)) i) =
      ∑ i,p i*q i := by
  have h := U.edgeInner_streamOp_self κ (constField p)
  rw [U.edgeInner_comm,U.edgeInner_constField] at h
  have he : (∑ i,p i*U.edgeMean (constField q-U.streamOp κ (constField p)) i) =
      (∑ i,p i*q i)-(∑ i,p i*U.edgeMean (U.streamOp κ (constField p)) i) := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i hi
    rw [U.edgeMean_sub,U.edgeMean_of_const (F := constField q) (c := q i) hsize i (fun _ => rfl)]
    ring
  rw [he]
  have hh : ∑ i, p i*U.edgeMean (U.streamOp κ (constField p)) i = 0 := by
    simpa only [mul_comm] using h
  rw [hh,sub_zero]
end OrientedLines.Discrete.Box
