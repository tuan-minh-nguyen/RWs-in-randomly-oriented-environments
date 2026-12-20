module

public import OrientedLines.Discrete.AdjointContraction
public import OrientedLines.Discrete.JStar
public import OrientedLines.Discrete.CoarseMatrix
public import OrientedLines.Discrete.GluingIdentity

/-! # Adjoint response and mean flux

For Step 2 of Proposition 4.1, we identify the normalized corrector
response with the matrix defect, compare corrector gradients using
the variational gluing identity, and prove the deterministic
mean-flux and energy bounds before taking expectations.
-/

@[expose] public section

namespace OrientedLines.Discrete.Box
open Finset Matrix
variable {d : ℕ} (U : Box d)

theorem adjointFlux_eq_neg_aOpT (ν : ℝ) (κ : Site d→Fin d→Fin d→ℝ) (h : Site d→ℝ) :
    U.adjointFlux ν κ h= -U.aOpT (fun _ _=>ν) κ (grad h) := by
  rw [adjointFlux,aOpT,mulHom_const]
  abel

theorem edgeMean_congr {F G : Site d→Fin d→ℝ} (i : Fin d)
    (h : ∀ e∈U.edges,F e.1 e.2=G e.1 e.2) : U.edgeMean F i=U.edgeMean G i := by
  unfold edgeMean
  congr 1
  refine Finset.sum_congr rfl fun x hx=>?_
  rw [h (x,i) (U.mem_edges.mpr (U.mem_edgeSet_iff.mp hx))]

/-- The flux and gradient means of a corrector, before normalization (fluxder). -/
theorem edgeMean_adjointFlux_corrector (hsize : ∀ i,0<U.size i) {ν : ℝ} (hν : 0<ν)
    (κ : Site d→Fin d→Fin d→ℝ) {p q : Fin d→ℝ} {Z : EdgePair d}
    (hadm : U.IsAdmissible p q Z) (h : Site d→ℝ)
    (hz : ∀ e∈U.edges,grad h e.1 e.2=(U.residual (fun _ _=>ν) κ Z-Z.1) e.1 e.2)
    (i : Fin d) :
    U.edgeMean (U.adjointFlux ν κ h) i=U.edgeMean (U.blockPair (fun _ _=>ν) κ Z).1 i-q i ∧
    U.edgeMean (grad h) i=U.edgeMean (U.blockPair (fun _ _=>ν) κ Z).2 i-p i := by
  have hm := U.edgeMean_of_isAdmissible hsize hadm i
  have hJ : ∀ e∈U.edges,U.adjointFlux ν κ h e.1 e.2=
      ((U.blockPair (fun _ _=>ν) κ Z).1-Z.2) e.1 e.2 := by
    intro e he
    rw [U.adjointFlux_eq_neg_aOpT,Pi.neg_apply,Pi.neg_apply,U.aOpT_corrector (fun _ _=>hν) hz he]
    unfold blockPair
    simp only [Pi.sub_apply]
    ring
  constructor
  · rw [U.edgeMean_congr i hJ,U.edgeMean_sub,hm.2]
  · rw [U.edgeMean_congr i hz,U.edgeMean_sub,hm.1]
    rfl

/-- The mean of the block response is the matrix-vector product, not just a
quadratic-form identity. -/
theorem coarseMatrix_mulVec_eq_edgeMean (hU : 0<U.volume) {ν : ℝ} (hν : 0<ν)
    (κ : Site d→Fin d→Fin d→ℝ) (P : Fin d ⊕ Fin d→ℝ) :
    U.coarseMatrix hU (fun _ _=>hν) κ *ᵥ P=
      Sum.elim
        (U.edgeMean (U.blockPair (fun _ _=>ν) κ (U.minimiser hU (fun _ _=>hν) κ (datumEquiv d P))).1)
        (U.edgeMean (U.blockPair (fun _ _=>ν) κ (U.minimiser hU (fun _ _=>hν) κ (datumEquiv d P))).2) := by
  classical
  let A := U.coarseMatrix hU (fun _ _=>hν) κ
  let Z := U.minimiser hU (fun _ _=>hν) κ (datumEquiv d P)
  let Q : (Fin d ⊕ Fin d) → (Fin d ⊕ Fin d → ℝ) := fun j => Pi.single j 1
  have hbil (j : Fin d ⊕ Fin d) : Q j ⬝ᵥ (A *ᵥ P)=
      U.coarseBil hU (fun _ _=>hν) κ (datumEquiv d P) (datumEquiv d (Q j)) := by
    rw [show A=U.coarseMatrix hU (fun _ _=>hν) κ from rfl,← Matrix.toBilin'_apply',
      U.toBilin'_coarseMatrix hU (fun _ _=>hν) κ]
    change U.coarseBil hU (fun _ _=>hν) κ (datumEquiv d (Q j)) (datumEquiv d P)=_
    exact U.coarseBil_comm hU (fun _ _=>hν) κ _ _
  funext j
  have hh := hbil j
  rw [U.coarseBil_eq_edgeMean hU (fun _ _=>hν) κ] at hh
  change Q j ⬝ᵥ (A *ᵥ P)=
    (∑ i,(datumEquiv d (Q j)).1 i*U.edgeMean (U.blockPair (fun _ _=>ν) κ Z).1 i)+
      ∑ i,(datumEquiv d (Q j)).2 i*U.edgeMean (U.blockPair (fun _ _=>ν) κ Z).2 i at hh
  rcases j with j|j
  · have h₁ : (datumEquiv d (Q (Sum.inl j))).1=Pi.single j 1 := by
      funext i; by_cases hi : i=j <;> simp [datumEquiv,Q,hi]
    have h₂ : (datumEquiv d (Q (Sum.inl j))).2=0 := by funext i; simp [datumEquiv,Q]
    rw [h₁,h₂] at hh
    simpa [Q,dotProduct,Pi.single_apply] using hh
  · have h₁ : (datumEquiv d (Q (Sum.inr j))).1=0 := by funext i; simp [datumEquiv,Q]
    have h₂ : (datumEquiv d (Q (Sum.inr j))).2=Pi.single j 1 := by
      funext i; by_cases hi : i=j <;> simp [datumEquiv,Q,hi]
    rw [h₁,h₂] at hh
    simpa [Q,dotProduct,Pi.single_apply] using hh

end OrientedLines.Discrete.Box

namespace OrientedLines.Discrete.Box
open Finset Matrix
variable {d : ℕ} (U : Box d)

/-- The diagonal entries of the inverse square root of the reference form. -/
noncomputable def normalizationWeight (s : Fin d→ℝ) : Fin d ⊕ Fin d→ℝ :=
    Sum.elim (fun i=>(Real.sqrt (s i))⁻¹) (fun i=>Real.sqrt (s i))

/-- The normalized coarse matrix M_U = A₁⁻¹ᐟ² A(U) A₁⁻¹ᐟ². -/
noncomputable def normalizedCoarseMatrix (hU : 0<U.volume) {ν : ℝ} (hν : 0<ν)
    (κ : Site d→Fin d→Fin d→ℝ) (s : Fin d→ℝ) : Matrix (Fin d ⊕ Fin d) (Fin d ⊕ Fin d) ℝ :=
    Matrix.diagonal (normalizationWeight s) * U.coarseMatrix hU (fun _ _=>hν) κ *
      Matrix.diagonal (normalizationWeight s)

/-- Equation (fluxder) for the actual normalized coarse matrix.
The input is the repeated vector (p,p). -/
theorem normalizedCoarseMatrix_sub_one_mulVec_corrector
    (hsize : ∀ i,0<U.size i) (hU : 0<U.volume) {ν : ℝ} (hν : 0<ν)
    (κ : Site d→Fin d→Fin d→ℝ) (s : Fin d→ℝ) (hs : ∀ i,0<s i)
    (p : Fin d→ℝ) (h : Site d→ℝ)
    (hz : let Z := U.minimiser hU (fun _ _=>hν) κ (datumEquiv d (normalizationWeight s*Sum.elim p p))
      ∀ e∈U.edges,grad h e.1 e.2=(U.residual (fun _ _=>ν) κ Z-Z.1) e.1 e.2) :
    (U.normalizedCoarseMatrix hU hν κ s-1) *ᵥ Sum.elim p p=
      Sum.elim (fun i=>(Real.sqrt (s i))⁻¹*U.edgeMean (U.adjointFlux ν κ h) i)
        (fun i=>Real.sqrt (s i)*U.edgeMean (grad h) i) := by
  classical
  let x := Sum.elim p p
  let P := normalizationWeight s*x
  let Z := U.minimiser hU (fun _ _=>hν) κ (datumEquiv d P)
  have hmean (i : Fin d) := U.edgeMean_adjointFlux_corrector hsize hν κ
    (U.isAdmissible_minimiser hU (fun _ _=>hν) κ (datumEquiv d P)) h hz i
  have hd (v w : Fin d ⊕ Fin d→ℝ) : Matrix.diagonal v *ᵥ w=v*w := by
    funext j; exact Matrix.mulVec_diagonal v w j
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,normalizedCoarseMatrix,← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec,hd,hd]
  change normalizationWeight s*(U.coarseMatrix hU (fun _ _=>hν) κ *ᵥ P)-x=_
  rw [U.coarseMatrix_mulVec_eq_edgeMean hU hν κ P]
  funext j
  rcases j with i|i
  · have hi := (hmean i).1
    change U.edgeMean (U.adjointFlux ν κ h) i=U.edgeMean (U.blockPair (fun _ _=>ν) κ Z).1 i-
      Real.sqrt (s i)*p i at hi
    change (Real.sqrt (s i))⁻¹*U.edgeMean (U.blockPair (fun _ _=>ν) κ Z).1 i-p i=
      (Real.sqrt (s i))⁻¹*U.edgeMean (U.adjointFlux ν κ h) i
    rw [hi]
    field_simp [Real.sqrt_ne_zero'.mpr (hs i)]
  · have hi := (hmean i).2
    change U.edgeMean (grad h) i=U.edgeMean (U.blockPair (fun _ _=>ν) κ Z).2 i-
      (Real.sqrt (s i))⁻¹*p i at hi
    change Real.sqrt (s i)*U.edgeMean (U.blockPair (fun _ _=>ν) κ Z).2 i-p i=
      Real.sqrt (s i)*U.edgeMean (grad h) i
    rw [hi]
    field_simp [Real.sqrt_ne_zero'.mpr (hs i)]

end OrientedLines.Discrete.Box

namespace OrientedLines.Discrete.Box
open Finset
variable {d : ℕ} (U B : Box d)

/-- The first inequality of (adjoint.energy.comparison). The total defect is
the actual defect in the gluing identity, in the pairForm representation. -/
theorem adjoint_grad_comparison (hBU : B.edges⊆U.edges) {ν : ℝ} (hν : 0<ν)
    (κ : Site d→Fin d→Fin d→ℝ) (Z W : EdgePair d) (z w : Site d→ℝ)
    (hz : ∀ e∈U.edges,grad z e.1 e.2=(U.residual (fun _ _=>ν) κ Z-Z.1) e.1 e.2)
    (hw : ∀ e∈B.edges,grad w e.1 e.2=(B.residual (fun _ _=>ν) κ W-W.1) e.1 e.2) :
    ν*B.edgeInner (grad z-grad w) (grad z-grad w)≤
      2*B.pairForm (fun _ _=>ν) (U.Ypair κ Z-B.Ypair κ W) (U.Ypair κ Z-B.Ypair κ W) := by
  let F := Z.1-W.1
  let R := U.residual (fun _ _=>ν) κ Z-B.residual (fun _ _=>ν) κ W
  have he : ∀ e∈B.edges,(grad z-grad w) e.1 e.2=(R-F) e.1 e.2 := by
    intro e hE
    simp only [Pi.sub_apply,F,R,hz e (hBU hE),hw e hE]
    ring
  rw [B.edgeInner_congr_left he,B.edgeInner_congr_right he]
  have hb := B.edgeInner_sub_self_le R F
  have hY : (U.Ypair κ Z-B.Ypair κ W).2=ν • R := by
    funext x i
    simp only [Ypair,residual,Prod.snd_sub,mulHom_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,R]
    field_simp [hν.ne']
  have hF : (U.Ypair κ Z-B.Ypair κ W).1=F := rfl
  rw [pairForm,hF,hY,B.edgeInner_mulHom_const,B.edgeInner_mulHom_const,
    B.edgeInner_smul_left,B.edgeInner_smul_right]
  have hh := mul_le_mul_of_nonneg_left hb hν.le
  have hcancel : ν⁻¹*(ν*(ν*B.edgeInner R R))=ν*B.edgeInner R R := by field_simp
  rw [hcancel]
  linarith

/-- The adjoint equation is linear, including the cell stream operator. -/
theorem adjointFlux_sub (ν : ℝ) (κ : Site d→Fin d→Fin d→ℝ) (z w : Site d→ℝ) :
    B.adjointFlux ν κ (z-w)=B.adjointFlux ν κ z-B.adjointFlux ν κ w := by
  have hg : grad (z-w)=grad z-grad w := by
    simpa using map_sub (gradHom (d:=d)) z w
  rw [adjointFlux,adjointFlux,adjointFlux,hg,smul_sub,sub_eq_add_neg (grad z),B.streamOp_add,
    ← neg_one_smul ℝ (grad w),B.streamOp_smul]
  simp only [neg_one_smul]
  abel

/-- The local mean-flux comparison, on cells with the coarse upper bound. -/
theorem adjointFlux_mean_comparison (hsize : ∀ i,0<B.size i) (hB : 0<B.volume)
    {ν C : ℝ} (hν : 0<ν) (hC : 0<C)
    (κ : Site d→Fin d→Fin d→ℝ) (s : Fin d→ℝ) (hs : ∀ i,0<s i)
    (hupper : ∀ p q : Fin d→ℝ,B.coarseForm (fun _ _=>ν) κ p q≤
      C*(∑ i,(s i*p i^2+(s i)⁻¹*q i^2)))
    (z w : Site d→ℝ)
    (hz : ∀ x∈B.interior,B.adjDiv (B.adjointFlux ν κ z) x=0)
    (hw : ∀ x∈B.interior,B.adjDiv (B.adjointFlux ν κ w) x=0) :
    (∑ i,(s i)⁻¹*(B.edgeMean (B.adjointFlux ν κ z) i)^2)≤
      4*C*ν*B.edgeInner (grad z-grad w) (grad z-grad w)+
        2*∑ i,(s i)⁻¹*(B.edgeMean (B.adjointFlux ν κ w) i)^2 := by
  have hh : ∀ x∈B.interior,B.adjDiv (B.adjointFlux ν κ (z-w)) x=0 := by
    intro x hx
    rw [B.adjointFlux_sub ν κ z w,B.adjDiv_sub,hz x hx,hw x hx,sub_self]
  have hb := B.adjointFlux_mean_bound hsize hB hν hC κ s hs hupper (z-w) hh
  have hg : grad (z-w)=grad z-grad w := by simpa using map_sub (gradHom (d:=d)) z w
  rw [hg,B.adjointFlux_sub ν κ z w] at hb
  have hflux : (∑ i,(s i)⁻¹*(B.edgeMean (B.adjointFlux ν κ z-B.adjointFlux ν κ w) i)^2)≤
      2*C*ν*B.edgeInner (grad z-grad w) (grad z-grad w) :=
    (Finset.sum_le_sum fun i _=>le_add_of_nonneg_left (mul_nonneg (hs i).le (sq_nonneg _))).trans hb
  simp_rw [B.edgeMean_sub] at hflux
  calc
    _ ≤ ∑ i,(2*((s i)⁻¹*((B.edgeMean (B.adjointFlux ν κ z) i-B.edgeMean (B.adjointFlux ν κ w) i)^2))+
        2*((s i)⁻¹*(B.edgeMean (B.adjointFlux ν κ w) i)^2)) := by
      apply Finset.sum_le_sum
      intro i _
      have he : (B.edgeMean (B.adjointFlux ν κ z) i)^2≤
          2*(B.edgeMean (B.adjointFlux ν κ z) i-B.edgeMean (B.adjointFlux ν κ w) i)^2+
          2*(B.edgeMean (B.adjointFlux ν κ w) i)^2 := by
        nlinarith [sq_nonneg (B.edgeMean (B.adjointFlux ν κ z) i-2*B.edgeMean (B.adjointFlux ν κ w) i)]
      nlinarith only [mul_le_mul_of_nonneg_left he (inv_nonneg.mpr (hs i).le)]
    _ = 2*(∑ i,(s i)⁻¹*((B.edgeMean (B.adjointFlux ν κ z) i-B.edgeMean (B.adjointFlux ν κ w) i)^2))+
        2*∑ i,(s i)⁻¹*(B.edgeMean (B.adjointFlux ν κ w) i)^2 := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.mul_sum]
    _ ≤ _ := by linarith only [hflux]

end OrientedLines.Discrete.Box

namespace OrientedLines.Discrete.Box
open Finset Matrix
open scoped Matrix
variable {d : ℕ} (U : Box d)

/-- A corrector exists for the actual minimising pair, is adjoint-harmonic,
and its gradient energy is the defect from the reference pairing. -/
theorem exists_adjoint_corrector (hsize : ∀ i,0<U.size i) (hU : 0<U.volume)
    {ν : ℝ} (hν : 0<ν) (κ : Site d→Fin d→Fin d→ℝ) (P : Datum d) :
    ∃ z : Site d→ℝ,
      (∀ e∈U.edges,grad z e.1 e.2=(U.residual (fun _ _=>ν) κ
        (U.minimiser hU (fun _ _=>hν) κ P)-(U.minimiser hU (fun _ _=>hν) κ P).1) e.1 e.2)∧
      (∀ x∈U.interior,U.adjDiv (U.adjointFlux ν κ z) x=0)∧
      ν*U.edgeInner (grad z) (grad z)=U.coarseForm (fun _ _=>ν) κ P.1 P.2-2*∑ i,P.1 i*P.2 i := by
  let Z := U.minimiser hU (fun _ _=>hν) κ P
  have ha := U.isAdmissible_minimiser hU (fun _ _=>hν) κ P
  have hm : ∀ W : EdgePair d,U.IsAdmissible P.1 P.2 W→U.energy (fun _ _=>ν) κ Z≤U.energy (fun _ _=>ν) κ W :=
    fun W hW=>U.energy_minimiser_le hU (fun _ _=>hν) κ P hW
  have he := U.energyBil_minimiser hU (fun _ _=>hν) κ P
  obtain ⟨z,hz⟩ := U.exists_corrector hU ha he
  have hJ := U.isAdmissibleJ_corrector hU (fun _ _=>hν) ha he hz
  refine ⟨z,hz,?_,?_⟩
  · intro x hx
    rw [U.adjointFlux_eq_neg_aOpT,← zero_sub,U.adjDiv_sub,hJ x hx]
    simp [Box.adjDiv]
  · have henergy := U.edgeInner_gradCorrector hsize (fun _ _=>hν) κ ha hm
    rw [U.edgeInner_mulHom_const] at henergy
    rw [U.edgeInner_congr_left hz,U.edgeInner_congr_right hz]
    exact henergy

theorem normalizedCoarseMatrix_corrector_energy
    (hsize : ∀ i,0<U.size i) (hU : 0<U.volume) {ν : ℝ} (hν : 0<ν)
    (κ : Site d→Fin d→Fin d→ℝ) (s p : Fin d→ℝ) (hs : ∀ i,0<s i) (z : Site d→ℝ)
    (hz : let P := datumEquiv d (normalizationWeight s*Sum.elim p p)
          let Z := U.minimiser hU (fun _ _=>hν) κ P
          ∀ e∈U.edges,grad z e.1 e.2=(U.residual (fun _ _=>ν) κ Z-Z.1) e.1 e.2) :
    ν*U.edgeInner (grad z) (grad z)=
      (Sum.elim p p) ⬝ᵥ ((U.normalizedCoarseMatrix hU hν κ s-1) *ᵥ (Sum.elim p p)) := by
  classical
  let x := Sum.elim p p
  let P := datumEquiv d (normalizationWeight s*x)
  let Z := U.minimiser hU (fun _ _=>hν) κ P
  have ha := U.isAdmissible_minimiser hU (fun _ _=>hν) κ P
  have hm : ∀ W : EdgePair d,U.IsAdmissible P.1 P.2 W→U.energy (fun _ _=>ν) κ Z≤U.energy (fun _ _=>ν) κ W :=
    fun W hW=>U.energy_minimiser_le hU (fun _ _=>hν) κ P hW
  have he := U.edgeInner_gradCorrector hsize (fun _ _=>hν) κ ha hm
  rw [U.edgeInner_mulHom_const] at he
  change _=U.coarseForm (fun _ _=>ν) κ P.1 P.2-2*∑ i,P.1 i*P.2 i at he
  rw [U.edgeInner_congr_left hz,U.edgeInner_congr_right hz,he]
  have hpair : (∑ i,P.1 i*P.2 i)=∑ i,p i^2 := by
    apply Finset.sum_congr rfl
    intro i _
    change ((Real.sqrt (s i))⁻¹*p i)*(Real.sqrt (s i)*p i)=p i^2
    field_simp [Real.sqrt_ne_zero'.mpr (hs i)]
  rw [hpair,← U.dotProduct_coarseMatrix hU (fun _ _=>hν) κ (normalizationWeight s*x)]
  change _=x ⬝ᵥ ((U.normalizedCoarseMatrix hU hν κ s-1) *ᵥ x)
  have hd (v w : Fin d ⊕ Fin d→ℝ) : Matrix.diagonal v *ᵥ w=v*w := by
    funext j; exact Matrix.mulVec_diagonal v w j
  rw [Matrix.sub_mulVec,Matrix.one_mulVec,dotProduct_sub,normalizedCoarseMatrix,
    ← Matrix.mulVec_mulVec,← Matrix.mulVec_mulVec,hd,hd]
  have hx : x ⬝ᵥ x=2*∑ i,p i^2 := by
    unfold dotProduct
    rw [Fintype.sum_sum_type]
    dsimp [x]
    simp only [← sq]
    ring
  rw [hx]
  congr 1
  unfold dotProduct
  exact Finset.sum_congr rfl fun i _=>by simp only [Pi.mul_apply]; ring

/-- The squared norm of the mean flux is bounded by the normalized matrix
defect at the repeated datum, hence by the squared Euclidean operator norm. -/
theorem meanFlux_sq_le_matrix_defect (hsize : ∀ i,0<U.size i) (hU : 0<U.volume)
    {ν : ℝ} (hν : 0<ν) (κ : Site d→Fin d→Fin d→ℝ) (s p : Fin d→ℝ) (hs : ∀ i,0<s i)
    (z : Site d→ℝ)
    (hz : let Z := U.minimiser hU (fun _ _=>hν) κ (datumEquiv d (normalizationWeight s*Sum.elim p p))
      ∀ e∈U.edges,grad z e.1 e.2=(U.residual (fun _ _=>ν) κ Z-Z.1) e.1 e.2) :
    (∑ i,(s i)⁻¹*(U.edgeMean (U.adjointFlux ν κ z) i)^2)≤
      2*(∑ i,p i^2)*‖(U.normalizedCoarseMatrix hU hν κ s-1).toEuclideanLin.toContinuousLinearMap‖^2 := by
  classical
  let M := U.normalizedCoarseMatrix hU hν κ s-1
  let x := Sum.elim p p
  let T := M.toEuclideanLin.toContinuousLinearMap
  let v : EuclideanSpace ℝ (Fin d ⊕ Fin d) := WithLp.toLp 2 x
  have he := U.normalizedCoarseMatrix_sub_one_mulVec_corrector hsize hU hν κ s hs p z hz
  change M *ᵥ x=_ at he
  have hleft : (∑ i,(s i)⁻¹*(U.edgeMean (U.adjointFlux ν κ z) i)^2)≤
      ∑ j : Fin d ⊕ Fin d,((M *ᵥ x) j)^2 := by
    rw [he,Fintype.sum_sum_type]
    have hs' : (∑ i,(s i)⁻¹*(U.edgeMean (U.adjointFlux ν κ z) i)^2)=
        ∑ i,((Real.sqrt (s i))⁻¹*U.edgeMean (U.adjointFlux ν κ z) i)^2 := by
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_pow,inv_pow,Real.sq_sqrt (hs i).le]
    rw [hs']
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _=>sq_nonneg _)
  have hT := T.le_opNorm v
  have hT' : ‖T v‖^2≤‖T‖^2*‖v‖^2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hT 2
  rw [EuclideanSpace.norm_sq_eq,EuclideanSpace.norm_sq_eq] at hT'
  have hTx : ∀ j,(T v) j=(M *ᵥ x) j := fun _=>rfl
  simp_rw [hTx,Real.norm_eq_abs,sq_abs] at hT'
  have hx : (∑ j : Fin d ⊕ Fin d,(v j)^2)=2*∑ i,p i^2 := by
    rw [Fintype.sum_sum_type]
    dsimp [v,x]
    ring
  rw [hx] at hT'
  exact hleft.trans (hT'.trans_eq (by dsimp [T,M]; ring))

end OrientedLines.Discrete.Box

namespace OrientedLines.Discrete.Partition
open Finset
variable {d : ℕ} {U : Box d} (P : Partition U)

theorem sum_cellFraction (hsize : ∀ i,0<U.size i) :
    (∑ k : P.Index,P.cellFraction k)=1 := by
  have he (B : Box d) (hs : ∀ i,0<B.size i) : B.inner 1 1=1 := by
    have hv : (B.volume:ℝ)≠0 := by exact_mod_cast (B.volume_pos_iff.mpr hs).ne'
    simp [Box.inner,B.sum_vertexWeight_vertices hs,hv]
  have h := P.sum_cells_inner 1 1
  simp_rw [he _ (P.cell_size_pos _),he U hsize,mul_one] at h
  exact h

/-- A uniform normalized quadratic upper bound on the cells is inherited
by their union, by the variational gluing identity. -/
theorem coarseForm_upper_of_cells (hsize : ∀ i,0<U.size i) (hU : 0<U.volume)
    {ν C : ℝ} (hν : 0<ν) (κ : Site d→Fin d→Fin d→ℝ) (s : Fin d→ℝ)
    (hupper : ∀ k (p q : Fin d→ℝ),(P.cell k).coarseForm (fun _ _=>ν) κ p q≤
      C*(∑ i,(s i*p i^2+(s i)⁻¹*q i^2)))
    (p q : Fin d→ℝ) :
    U.coarseForm (fun _ _=>ν) κ p q≤C*(∑ i,(s i*p i^2+(s i)⁻¹*q i^2)) := by
  let Z := U.minimiser hU (fun _ _=>hν) κ (p,q)
  let W := fun k : P.Index=>(P.cell k).minimiser (P.cell_volume_pos k) (fun _ _=>hν) κ (p,q)
  have ha := U.isAdmissible_minimiser hU (fun _ _=>hν) κ (p,q)
  have hm : ∀ Z',U.IsAdmissible p q Z'→U.energy (fun _ _=>ν) κ Z≤U.energy (fun _ _=>ν) κ Z' :=
    fun _ h=>U.energy_minimiser_le hU (fun _ _=>hν) κ (p,q) h
  have hac (k : P.Index) := (P.cell k).isAdmissible_minimiser (P.cell_volume_pos k) (fun _ _=>hν) κ (p,q)
  have hmc (k : P.Index) : ∀ W',(P.cell k).IsAdmissible p q W'→
      (P.cell k).energy (fun _ _=>ν) κ (W k)≤(P.cell k).energy (fun _ _=>ν) κ W' :=
    fun _ h=>(P.cell k).energy_minimiser_le (P.cell_volume_pos k) (fun _ _=>hν) κ (p,q) h
  refine (P.coarseForm_le_sum_coarseForm hU (fun _ _=>hν) κ ha hm hac hmc).trans ?_
  calc
    _ ≤ ∑ k : P.Index,P.cellFraction k*(C*(∑ i,(s i*p i^2+(s i)⁻¹*q i^2))) :=
      Finset.sum_le_sum fun k _=>mul_le_mul_of_nonneg_left (hupper k p q)
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    _ = _ := by rw [← Finset.sum_mul,P.sum_cellFraction hsize,one_mul]

/-- The first inequality of (adjoint.energy.comparison), summed over the
partition and expressed in the actual coarse form defect. -/
theorem sum_adjoint_grad_comparison (hU : 0<U.volume) {ν : ℝ} (hν : 0<ν)
    (κ : Site d→Fin d→Fin d→ℝ) (p q : Fin d→ℝ)
    (z : Site d→ℝ) (w : P.Index→Site d→ℝ)
    (hz : let Z := U.minimiser hU (fun _ _=>hν) κ (p,q)
      ∀ e∈U.edges,grad z e.1 e.2=(U.residual (fun _ _=>ν) κ Z-Z.1) e.1 e.2)
    (hw : ∀ k : P.Index,let B := P.cell k
      let W := B.minimiser (P.cell_volume_pos k) (fun _ _=>hν) κ (p,q)
      ∀ e∈B.edges,grad (w k) e.1 e.2=(B.residual (fun _ _=>ν) κ W-W.1) e.1 e.2) :
    (∑ k : P.Index,P.cellFraction k*(ν*(P.cell k).edgeInner (grad z-grad (w k)) (grad z-grad (w k))))≤
      2*((∑ k : P.Index,P.cellFraction k*(P.cell k).coarseForm (fun _ _=>ν) κ p q)-
        U.coarseForm (fun _ _=>ν) κ p q) := by
  let Z := U.minimiser hU (fun _ _=>hν) κ (p,q)
  let W := fun k : P.Index=>(P.cell k).minimiser (P.cell_volume_pos k) (fun _ _=>hν) κ (p,q)
  have ha := U.isAdmissible_minimiser hU (fun _ _=>hν) κ (p,q)
  have hm : ∀ Z',U.IsAdmissible p q Z'→U.energy (fun _ _=>ν) κ Z≤U.energy (fun _ _=>ν) κ Z' :=
    fun _ h=>U.energy_minimiser_le hU (fun _ _=>hν) κ (p,q) h
  have hac (k : P.Index) := (P.cell k).isAdmissible_minimiser (P.cell_volume_pos k) (fun _ _=>hν) κ (p,q)
  have hmc (k : P.Index) : ∀ W',(P.cell k).IsAdmissible p q W'→
      (P.cell k).energy (fun _ _=>ν) κ (W k)≤(P.cell k).energy (fun _ _=>ν) κ W' :=
    fun _ h=>(P.cell k).energy_minimiser_le (P.cell_volume_pos k) (fun _ _=>hν) κ (p,q) h
  rw [P.coarseForm_sum_sub_coarseForm hU (fun _ _=>hν) κ ha hm hac hmc,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have hc := U.adjoint_grad_comparison (P.cell k) (P.cell_edges_subset k) hν κ Z (W k) z (w k) hz (hw k)
  let A := U.Ypair κ Z
  let B := (P.cell k).Ypair κ (W k)
  have hsym : (P.cell k).pairForm (fun _ _=>ν) (A-B) (A-B)=
      (P.cell k).pairForm (fun _ _=>ν) (B-A) (B-A) := by
    rw [Box.pairForm_sub_left,Box.pairForm_sub_left,Box.pairForm_sub_right,Box.pairForm_sub_right,
      Box.pairForm_sub_right,Box.pairForm_sub_right]
    ring
  change _≤2*(P.cellFraction k*(P.cell k).pairForm (fun _ _=>ν) (B-A) (B-A))
  rw [← hsym]
  have hfrac : 0≤P.cellFraction k := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hh := mul_le_mul_of_nonneg_left hc hfrac
  nlinarith only [hh]

end OrientedLines.Discrete.Partition

namespace OrientedLines.Discrete.Box
open Finset Matrix
variable {d : ℕ} (U : Box d)

theorem adjointFlux_harmonic_of_corrector (hU : 0<U.volume) {ν : ℝ} (hν : 0<ν)
    (κ : Site d→Fin d→Fin d→ℝ) (P : Datum d) (z : Site d→ℝ)
    (hz : let Z := U.minimiser hU (fun _ _=>hν) κ P
      ∀ e∈U.edges,grad z e.1 e.2=(U.residual (fun _ _=>ν) κ Z-Z.1) e.1 e.2) :
    ∀ x∈U.interior,U.adjDiv (U.adjointFlux ν κ z) x=0 := by
  have ha := U.isAdmissible_minimiser hU (fun _ _=>hν) κ P
  have he := U.energyBil_minimiser hU (fun _ _=>hν) κ P
  have hJ := U.isAdmissibleJ_corrector hU (fun _ _=>hν) ha he hz
  intro x hx
  rw [U.adjointFlux_eq_neg_aOpT,← zero_sub,U.adjDiv_sub,hJ x hx]
  simp [Box.adjDiv]

end OrientedLines.Discrete.Box

namespace OrientedLines.Discrete.Partition
open Finset Matrix
open scoped Matrix
variable {d : ℕ} {U : Box d} (P : Partition U)

/-- The pointwise estimate used for (fluxmean), on the event where the
normalized coarse forms are at most C times the reference form. -/
theorem sum_adjointFlux_mean_sq_le (hU : 0<U.volume) {ν C : ℝ} (hν : 0<ν) (hC : 0<C)
    (κ : Site d→Fin d→Fin d→ℝ) (hκ : ∀ x i j,κ x i j= -κ x j i)
    (s p : Fin d→ℝ) (hs : ∀ i,0<s i)
    (hupper : ∀ k (p q : Fin d→ℝ),(P.cell k).coarseForm (fun _ _=>ν) κ p q≤
      C*(∑ i,(s i*p i^2+(s i)⁻¹*q i^2)))
    (z : Site d→ℝ) (w : P.Index→Site d→ℝ)
    (hz : let Z := U.minimiser hU (fun _ _=>hν) κ (datumEquiv d (Box.normalizationWeight s*Sum.elim p p))
      ∀ e∈U.edges,grad z e.1 e.2=(U.residual (fun _ _=>ν) κ Z-Z.1) e.1 e.2)
    (hw : ∀ k : P.Index,let B := P.cell k
      let W := B.minimiser (P.cell_volume_pos k) (fun _ _=>hν) κ (datumEquiv d (Box.normalizationWeight s*Sum.elim p p))
      ∀ e∈B.edges,grad (w k) e.1 e.2=(B.residual (fun _ _=>ν) κ W-W.1) e.1 e.2) :
    (∑ k : P.Index,P.cellFraction k*(∑ i,(s i)⁻¹*((P.cell k).edgeMean ((P.cell k).adjointFlux ν κ z) i)^2))≤
      8*C*((∑ k : P.Index,P.cellFraction k*(P.cell k).coarseForm (fun _ _=>ν) κ
        (datumEquiv d (Box.normalizationWeight s*Sum.elim p p)).1 (datumEquiv d (Box.normalizationWeight s*Sum.elim p p)).2)-
        U.coarseForm (fun _ _=>ν) κ
          (datumEquiv d (Box.normalizationWeight s*Sum.elim p p)).1 (datumEquiv d (Box.normalizationWeight s*Sum.elim p p)).2)+
        4*(∑ i,p i^2)*(∑ k : P.Index,P.cellFraction k*
          ‖((P.cell k).normalizedCoarseMatrix (P.cell_volume_pos k) hν κ s-1).toEuclideanLin.toContinuousLinearMap‖^2) := by
  let X := datumEquiv d (Box.normalizationWeight s*Sum.elim p p)
  let E := fun k : P.Index=>ν*(P.cell k).edgeInner (grad z-grad (w k)) (grad z-grad (w k))
  let D := fun k : P.Index=>‖((P.cell k).normalizedCoarseMatrix (P.cell_volume_pos k) hν κ s-1).toEuclideanLin.toContinuousLinearMap‖^2
  have hzJ := U.adjointFlux_harmonic_of_corrector hU hν κ X z hz
  have hbound (k : P.Index) :
      (∑ i,(s i)⁻¹*((P.cell k).edgeMean ((P.cell k).adjointFlux ν κ z) i)^2)≤
        4*C*E k+4*(∑ i,p i^2)*D k := by
    have hsub : ∀ x∈(P.cell k).interior,(P.cell k).adjDiv ((P.cell k).adjointFlux ν κ z) x=0 := by
      intro x hx
      rw [U.adjDiv_adjointFlux_subcell (P.cell k) hκ (P.cell_vertices_subset k) ν z hx]
      exact hzJ x (U.interior_subset_of_vertices_subset _ (P.cell_vertices_subset k) hx)
    have hwJ := (P.cell k).adjointFlux_harmonic_of_corrector (P.cell_volume_pos k) hν κ X (w k) (hw k)
    have hb := (P.cell k).adjointFlux_mean_comparison (P.cell_size_pos k) (P.cell_volume_pos k)
      hν hC κ s hs (hupper k) z (w k) hsub hwJ
    have hc := (P.cell k).meanFlux_sq_le_matrix_defect (P.cell_size_pos k) (P.cell_volume_pos k)
      hν κ s p hs (w k) (hw k)
    dsimp [E,D]
    nlinarith only [hb,hc]
  have hsum := P.sum_adjoint_grad_comparison hU hν κ X.1 X.2 z w hz hw
  change (∑ k : P.Index,P.cellFraction k*E k)≤_ at hsum
  calc
    _ ≤ ∑ k : P.Index,P.cellFraction k*(4*C*E k+4*(∑ i,p i^2)*D k) :=
      Finset.sum_le_sum fun k _=>mul_le_mul_of_nonneg_left (hbound k)
        (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    _ = 4*C*(∑ k : P.Index,P.cellFraction k*E k)+
        4*(∑ i,p i^2)*(∑ k : P.Index,P.cellFraction k*D k) := by
      rw [Finset.mul_sum (a:=4*C),Finset.mul_sum (a:=4*(∑ i,p i^2)),← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _=>by ring
    _ ≤ _ := by
      have hh := mul_le_mul_of_nonneg_left hsum (show 0≤4*C by positivity)
      dsimp [D,X] at hh ⊢
      linarith only [hh]

end OrientedLines.Discrete.Partition

namespace OrientedLines.Discrete.Box
open Finset Matrix
open scoped RealInnerProductSpace Matrix
variable {d : ℕ} (U : Box d)

/-- Pointwise energy bound in Step 2, directly from the Euclidean operator norm. -/
theorem normalizedCorrector_energy_le_opNorm (hsize : ∀ i,0<U.size i) (hU : 0<U.volume)
    {ν : ℝ} (hν : 0<ν) (κ : Site d→Fin d→Fin d→ℝ) (s p : Fin d→ℝ) (hs : ∀ i,0<s i)
    (z : Site d→ℝ)
    (hz : let P := datumEquiv d (normalizationWeight s*Sum.elim p p)
          let Z := U.minimiser hU (fun _ _=>hν) κ P
          ∀ e∈U.edges,grad z e.1 e.2=(U.residual (fun _ _=>ν) κ Z-Z.1) e.1 e.2) :
    ν*U.edgeInner (grad z) (grad z)≤
      2*(∑ i,p i^2)*‖(U.normalizedCoarseMatrix hU hν κ s-1).toEuclideanLin.toContinuousLinearMap‖ := by
  classical
  rw [U.normalizedCoarseMatrix_corrector_energy hsize hU hν κ s p hs z hz]
  let M := U.normalizedCoarseMatrix hU hν κ s-1
  let T := M.toEuclideanLin.toContinuousLinearMap
  let x := Sum.elim p p
  let v : EuclideanSpace ℝ (Fin d ⊕ Fin d) := WithLp.toLp 2 x
  have hh := (real_inner_le_norm (T v) v).trans
    (mul_le_mul_of_nonneg_right (T.le_opNorm v) (norm_nonneg _))
  have he : ⟪T v,v⟫=x ⬝ᵥ (M *ᵥ x) := by rw [PiLp.inner_apply]; rfl
  rw [he,mul_assoc,← pow_two,EuclideanSpace.norm_sq_eq] at hh
  simp only [Real.norm_eq_abs,sq_abs] at hh
  have hx : (∑ j : Fin d ⊕ Fin d,(v j)^2)=2*∑ i,p i^2 := by
    rw [Fintype.sum_sum_type]
    dsimp [v,x]
    ring
  rw [hx] at hh
  exact hh.trans_eq (by dsimp [T,M]; ring)

end OrientedLines.Discrete.Box

namespace OrientedLines.Discrete.Partition
open Finset Matrix
open scoped Matrix
variable {d : ℕ} {U : Box d} (P : Partition U)

/-- The deterministic bound before (adjoint.second.moment). -/
theorem normalizedCorrector_energy_le_cells
    (hsize : ∀ i,0<U.size i) (hU : 0<U.volume) {ν : ℝ} (hν : 0<ν)
    (κ : Site d→Fin d→Fin d→ℝ) (s p : Fin d→ℝ) (hs : ∀ i,0<s i)
    (z : Site d→ℝ) (w : P.Index→Site d→ℝ)
    (hz : let Z := U.minimiser hU (fun _ _=>hν) κ (datumEquiv d (Box.normalizationWeight s*Sum.elim p p))
      ∀ e∈U.edges,grad z e.1 e.2=(U.residual (fun _ _=>ν) κ Z-Z.1) e.1 e.2)
    (hw : ∀ k : P.Index,let B := P.cell k
      let W := B.minimiser (P.cell_volume_pos k) (fun _ _=>hν) κ (datumEquiv d (Box.normalizationWeight s*Sum.elim p p))
      ∀ e∈B.edges,grad (w k) e.1 e.2=(B.residual (fun _ _=>ν) κ W-W.1) e.1 e.2) :
    ν*U.edgeInner (grad z) (grad z)≤
      2*(∑ i,p i^2)*(∑ k : P.Index,P.cellFraction k*
        ‖((P.cell k).normalizedCoarseMatrix (P.cell_volume_pos k) hν κ s-1).toEuclideanLin.toContinuousLinearMap‖) := by
  let X := datumEquiv d (Box.normalizationWeight s*Sum.elim p p)
  let Z := U.minimiser hU (fun _ _=>hν) κ X
  let W := fun k : P.Index=>(P.cell k).minimiser (P.cell_volume_pos k) (fun _ _=>hν) κ X
  have ha := U.isAdmissible_minimiser hU (fun _ _=>hν) κ X
  have hm : ∀ Z',U.IsAdmissible X.1 X.2 Z'→U.energy (fun _ _=>ν) κ Z≤U.energy (fun _ _=>ν) κ Z' :=
    fun _ h=>U.energy_minimiser_le hU (fun _ _=>hν) κ X h
  have hac (k : P.Index) := (P.cell k).isAdmissible_minimiser (P.cell_volume_pos k) (fun _ _=>hν) κ X
  have hmc (k : P.Index) : ∀ W',(P.cell k).IsAdmissible X.1 X.2 W'→
      (P.cell k).energy (fun _ _=>ν) κ (W k)≤(P.cell k).energy (fun _ _=>ν) κ W' :=
    fun _ h=>(P.cell k).energy_minimiser_le (P.cell_volume_pos k) (fun _ _=>hν) κ X h
  have hb := P.coarseForm_le_sum_coarseForm hU (fun _ _=>hν) κ ha hm hac hmc
  have he := U.edgeInner_gradCorrector hsize (fun _ _=>hν) κ ha hm
  rw [U.edgeInner_mulHom_const] at he
  have hE : ν*U.edgeInner (grad z) (grad z)=U.coarseForm (fun _ _=>ν) κ X.1 X.2-2*∑ i,X.1 i*X.2 i := by
    rw [U.edgeInner_congr_left hz,U.edgeInner_congr_right hz]
    exact he
  have hEc (k : P.Index) : ν*(P.cell k).edgeInner (grad (w k)) (grad (w k))=
      (P.cell k).coarseForm (fun _ _=>ν) κ X.1 X.2-2*∑ i,X.1 i*X.2 i := by
    have hh := (P.cell k).edgeInner_gradCorrector (P.cell_size_pos k) (fun _ _=>hν) κ (hac k) (hmc k)
    rw [Box.edgeInner_mulHom_const] at hh
    rw [Box.edgeInner_congr_left _ (hw k),Box.edgeInner_congr_right _ (hw k)]
    exact hh
  have hmono : ν*U.edgeInner (grad z) (grad z)≤∑ k : P.Index,P.cellFraction k*
      (ν*(P.cell k).edgeInner (grad (w k)) (grad (w k))) := by
    rw [hE]
    simp_rw [hEc,mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,P.sum_cellFraction hsize,one_mul]
    exact sub_le_sub_right hb _
  refine hmono.trans ?_
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro k _
  have hh := mul_le_mul_of_nonneg_left
    ((P.cell k).normalizedCorrector_energy_le_opNorm (P.cell_size_pos k) (P.cell_volume_pos k) hν κ s p hs (w k) (hw k))
    (show 0≤P.cellFraction k from div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  nlinarith only [hh]

end OrientedLines.Discrete.Partition
