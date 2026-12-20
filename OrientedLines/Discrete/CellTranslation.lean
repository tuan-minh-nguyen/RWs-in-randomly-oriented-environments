module

public import OrientedLines.Discrete.AdjointExpectedContraction
public import OrientedLines.Discrete.Symmetry

/-! # Translation covariance of the coarse matrix, the second moment and the adjoint energy. -/

@[expose] public section

namespace OrientedLines.Discrete
variable {d : ℕ}

def siteShift (a : Site d) : Site d ≃ Site d where
  toFun x := x+a
  invFun x := x-a
  left_inv x := add_sub_cancel_right x a
  right_inv x := sub_add_cancel x a

noncomputable def edgeShift (a : Site d) : (Site d→Fin d→ℝ) ≃ₗ[ℝ] (Site d→Fin d→ℝ) where
  toFun F x i := F (siteShift a x) i
  invFun F x i := F ((siteShift a).symm x) i
  left_inv F := by funext x i; simp
  right_inv F := by funext x i; simp
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem edgeShift_grad (a : Site d) (h : Site d→ℝ) :
    edgeShift a (grad h)=grad (h ∘ siteShift a) := by
  funext x i
  change h ((x+a)+unit i)-h (x+a)=h ((x+unit i)+a)-h (x+a)
  rw [add_right_comm]

namespace Box
variable (U : Box d) (a : Site d)

def shifted : Box d where
  corner := U.corner+a
  size := U.size

theorem shifted_volume : (U.shifted a).volume=U.volume := rfl

theorem mem_vertices_shift_iff (x : Site d) :
    siteShift a x∈(U.shifted a).vertices↔x∈U.vertices := by
  rw [mem_vertices,mem_vertices]
  simp only [siteShift,Equiv.coe_fn_mk,shifted,Pi.add_apply]
  exact forall_congr' fun i=>by omega

theorem mem_interior_shift_iff (x : Site d) :
    siteShift a x∈(U.shifted a).interior↔x∈U.interior := by
  rw [mem_interior,mem_interior]
  simp only [siteShift,Equiv.coe_fn_mk,shifted,Pi.add_apply]
  exact forall_congr' fun i=>by omega

theorem mem_edges_shift_iff (x : Site d) (i : Fin d) :
    (siteShift a x,i)∈(U.shifted a).edges↔(x,i)∈U.edges := by
  rw [mem_edges,mem_edges,U.mem_vertices_shift_iff]
  have h : siteShift a x+unit i=siteShift a (x+unit i) := by change x+a+unit i=x+unit i+a; abel
  rw [h,U.mem_vertices_shift_iff]

theorem mem_plaquettes_shift_iff (x : Site d) (i j : Fin d) :
    (siteShift a x,i,j)∈(U.shifted a).plaquettes↔(x,i,j)∈U.plaquettes := by
  rw [mem_plaquettes,mem_plaquettes]
  have h (y : Site d) (k : Fin d) : siteShift a y+unit k=siteShift a (y+unit k) := by
    change y+a+unit k=y+unit k+a; abel
  simp only [h, U.mem_vertices_shift_iff]

theorem faceWeight_shift (x : Site d) (i : Fin d) :
    (U.shifted a).faceWeight (siteShift a x) i=U.faceWeight x i := by
  unfold faceWeight
  simp only [siteShift,Equiv.coe_fn_mk,shifted,Pi.add_apply]
  have h : x i+a i=U.corner i+a i ∨ x i+a i=U.corner i+a i+U.size i ↔
      x i=U.corner i ∨ x i=U.corner i+U.size i := by omega
  simp only [h]

theorem edgeWeight_shift (x : Site d) (i : Fin d) :
    (U.shifted a).edgeWeight (siteShift a x) i=U.edgeWeight x i := by
  unfold edgeWeight
  exact Finset.prod_congr rfl fun j _=>U.faceWeight_shift a x j

theorem plaquetteWeight_shift (x : Site d) (i j : Fin d) :
    (U.shifted a).plaquetteWeight (siteShift a x) i j=U.plaquetteWeight x i j := by
  unfold plaquetteWeight
  exact Finset.prod_congr rfl fun k _=>U.faceWeight_shift a x k

theorem edgeInner_edgeShift (F G : Site d→Fin d→ℝ) :
    U.edgeInner (edgeShift a F) (edgeShift a G)=(U.shifted a).edgeInner F G := by
  unfold edgeInner
  rw [U.shifted_volume]
  congr 1
  apply Finset.sum_equiv (Equiv.prodCongr (siteShift a) (Equiv.refl (Fin d)))
  · rintro ⟨x,i⟩
    exact (U.mem_edges_shift_iff a x i).symm
  · rintro ⟨x,i⟩ _
    change U.edgeWeight x i*F (siteShift a x) i*G (siteShift a x) i=
      (U.shifted a).edgeWeight (siteShift a x) i*F (siteShift a x) i*G (siteShift a x) i
    rw [U.edgeWeight_shift]

theorem zeroBoundary_shift_iff (f : Site d→ℝ) :
    f∈(U.shifted a).zeroBoundary↔f∘siteShift a∈U.zeroBoundary := by
  constructor
  · intro hf x hx
    exact hf _ (fun h=>hx ((U.mem_interior_shift_iff a x).mp h))
  · intro hf x hx
    let y := (siteShift a).symm x
    have hy : y∉U.interior := fun h=>hx (by rw [← (siteShift a).apply_symm_apply x]; exact (U.mem_interior_shift_iff a y).mpr h)
    have hh := hf y hy
    simpa [Function.comp_apply,y] using hh

theorem potZero_shift_iff (F : Site d→Fin d→ℝ) :
    F∈(U.shifted a).potZero↔edgeShift a F∈U.potZero := by
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := (U.shifted a).mem_potZero.mp h
    rw [edgeShift_grad]
    exact U.grad_mem_potZero ((U.zeroBoundary_shift_iff a u).mp hu)
  · intro h
    obtain ⟨u,hu,he⟩ := U.mem_potZero.mp h
    let f := u∘(siteShift a).symm
    have hf : f∘siteShift a=u := by funext x; simp [f,Function.comp_apply]
    refine (U.shifted a).mem_potZero.mpr ⟨f,(U.zeroBoundary_shift_iff a f).mpr (by rwa [hf]),?_⟩
    apply (edgeShift a).injective
    rw [edgeShift_grad,hf,he]

theorem solZero_shift_iff (F : Site d→Fin d→ℝ) :
    F∈(U.shifted a).solZero↔edgeShift a F∈U.solZero := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro x i hx
      exact h.1 _ _ (fun hh=>hx ((U.mem_edges_shift_iff a x i).mp hh))
    · intro f
      let h₀ := f∘(siteShift a).symm
      have he : edgeShift a (grad h₀)=grad f := by
        rw [edgeShift_grad]
        congr 1
        funext x
        simp [h₀,Function.comp_apply]
      rw [←he,U.edgeInner_edgeShift]
      exact h.2 _
  · intro h
    refine ⟨?_,?_⟩
    · intro x i hx
      let y := (siteShift a).symm x
      have hy : (y,i)∉U.edges := fun hh=>hx (by rw [← (siteShift a).apply_symm_apply x]; exact (U.mem_edges_shift_iff a y i).mpr hh)
      have hh := h.1 y i hy
      change F (siteShift a y) i=0 at hh
      simpa [y] using hh
    · intro f
      rw [← U.edgeInner_edgeShift a F (grad f),edgeShift_grad]
      exact h.2 _

theorem streamForm_shift (κ : Site d→Fin d→Fin d→ℝ) (F G : Site d→Fin d→ℝ) :
    U.streamForm (fun x i j=>κ (siteShift a x) i j) (edgeShift a F) (edgeShift a G)=
      (U.shifted a).streamForm κ F G := by
  unfold streamForm
  rw [U.shifted_volume]
  congr 1
  apply Finset.sum_equiv (Equiv.prodCongr (siteShift a) (Equiv.refl (Fin d×Fin d)))
  · rintro ⟨x,i,j⟩
    exact (U.mem_plaquettes_shift_iff a x i j).symm
  · rintro ⟨x,i,j⟩ _
    change U.plaquetteWeight x i j * κ (siteShift a x) i j *
      (faceA (edgeShift a F) x i j*faceB (edgeShift a G) x i j-
       faceB (edgeShift a F) x i j*faceA (edgeShift a G) x i j)=
      (U.shifted a).plaquetteWeight (siteShift a x) i j*κ (siteShift a x) i j*
        (faceA F (siteShift a x) i j*faceB G (siteShift a x) i j-
          faceB F (siteShift a x) i j*faceA G (siteShift a x) i j)
    rw [U.plaquetteWeight_shift]
    have ha (H : Site d→Fin d→ℝ) : faceA (edgeShift a H) x i j=faceA H (siteShift a x) i j := by
      change (H (x+a) i+H (x+unit j+a) i)/2=(H (x+a) i+H (x+a+unit j) i)/2
      rw [add_right_comm x]
    have hb (H : Site d→Fin d→ℝ) : faceB (edgeShift a H) x i j=faceB H (siteShift a x) i j := by
      change (H (x+a) j+H (x+unit i+a) j)/2=(H (x+a) j+H (x+a+unit i) j)/2
      rw [add_right_comm x]
    rw [ha,ha,hb,hb]

theorem streamOp_shift (hU : 0<U.volume) (κ : Site d→Fin d→Fin d→ℝ) (F : Site d→Fin d→ℝ) :
    edgeShift a ((U.shifted a).streamOp κ F)=U.streamOp (fun x i j=>κ (siteShift a x) i j) (edgeShift a F) := by
  apply U.streamOp_unique hU
  · intro x i hx
    exact (U.shifted a).streamOp_mem_edgeSupported κ F _ _ (fun hh=>hx ((U.mem_edges_shift_iff a x i).mp hh))
  · intro G
    obtain ⟨G',rfl⟩ := (edgeShift a).surjective G
    rw [U.edgeInner_edgeShift,(U.shifted a).edgeInner_streamOp,U.streamForm_shift]

/-- Translating the box changes only the base points of the coefficients,
with no change in the variational data. -/
theorem coarseForm_shift (hU : 0<U.volume) (ν : ℝ)
    (κ : Site d→Fin d→Fin d→ℝ) (P : Datum d) :
    (U.shifted a).coarseForm (fun _ _=>ν) κ P.1 P.2=
      U.coarseForm (fun _ _=>ν) (fun x i j=>κ (siteShift a x) i j) P.1 P.2 := by
  apply (U.shifted a).coarseForm_eq_of_equiv U (P:=P) (P':=P)
    (LinearEquiv.prodCongr (edgeShift a) (edgeShift a))
  · intro z
    simp only [IsAdmissible,LinearEquiv.prodCongr_apply]
    have hp : edgeShift a (constField P.1)=constField P.1 := rfl
    have hq : edgeShift a (constField P.2)=constField P.2 := rfl
    have hp' : edgeShift a z.1-constField P.1=edgeShift a (z.1-constField P.1) := by rw [map_sub,hp]
    have hq' : edgeShift a z.2-constField P.2=edgeShift a (z.2-constField P.2) := by rw [map_sub,hq]
    rw [hp',hq',←U.potZero_shift_iff,←U.solZero_shift_iff]
  · intro z
    rw [energy_eq,energy_eq]
    simp only [LinearEquiv.prodCongr_apply]
    rw [mulHom_const,mulHom_const,mulHom_const,mulHom_const,
      ←U.streamOp_shift a hU,←map_sub,←map_smul,←map_smul,U.edgeInner_edgeShift,U.edgeInner_edgeShift]

theorem coarseMatrix_shift (hU : 0<U.volume) {ν : ℝ} (hν : 0<ν)
    (κ : Site d→Fin d→Fin d→ℝ) :
    (U.shifted a).coarseMatrix (show 0<(U.shifted a).volume from hU) (fun _ _=>hν) κ=
      U.coarseMatrix hU (fun _ _=>hν) (fun x i j=>κ (siteShift a x) i j) := by
  ext i j
  rw [coarseMatrix,coarseMatrix,LinearMap.BilinForm.toMatrix'_apply,LinearMap.BilinForm.toMatrix'_apply]
  change (U.shifted a).coarseBil (show 0<(U.shifted a).volume from hU) (fun _ _=>hν) κ
      (datumEquiv d (Pi.single i 1)) (datumEquiv d (Pi.single j 1))=
    U.coarseBil hU (fun _ _=>hν) (fun x i j=>κ (siteShift a x) i j)
      (datumEquiv d (Pi.single i 1)) (datumEquiv d (Pi.single j 1))
  rw [(U.shifted a).coarseBil_polarization,U.coarseBil_polarization]
  rw [U.coarseForm_shift a hU,U.coarseForm_shift a hU,U.coarseForm_shift a hU]

theorem normalizedCoarseMatrix_shift (hU : 0<U.volume) {ν : ℝ} (hν : 0<ν)
    (κ : Site d→Fin d→Fin d→ℝ) (s : Fin d→ℝ) :
    (U.shifted a).normalizedCoarseMatrix (show 0<(U.shifted a).volume from hU) hν κ s=
      U.normalizedCoarseMatrix hU hν (fun x i j=>κ (siteShift a x) i j) s := by
  unfold normalizedCoarseMatrix
  rw [U.coarseMatrix_shift a hU hν κ]

open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Stationarity of the coarse form, for a measure-preserving translation
of the coefficient field. -/
theorem integral_coarseForm_shift_eq (hU : 0<U.volume) (ν : ℝ)
    (κ : Ω→Site d→Fin d→Fin d→ℝ) (τ : Ω≃ᵐ Ω)
    (hτ : MeasurePreserving τ μ μ)
    (hκ : ∀ ω x i j,κ ω (siteShift a x) i j=κ (τ ω) x i j)
    (P : Datum d) :
    (∫ ω,(U.shifted a).coarseForm (fun _ _=>ν) (κ ω) P.1 P.2 ∂μ)=
      ∫ ω,U.coarseForm (fun _ _=>ν) (κ ω) P.1 P.2 ∂μ := by
  have he (ω : Ω) : (U.shifted a).coarseForm (fun _ _=>ν) (κ ω) P.1 P.2=
    U.coarseForm (fun _ _=>ν) (κ (τ ω)) P.1 P.2 := by
    rw [U.coarseForm_shift a hU]
    congr 1
    funext x i j
    exact hκ ω x i j
  simp_rw [he]
  exact hτ.integral_comp' (fun ω=>U.coarseForm (fun _ _=>ν) (κ ω) P.1 P.2)

/-- The normalized matrix second moment is identical on translated cells. -/
theorem integral_normalizedCoarseMatrix_shift_eq (hU : 0<U.volume) {ν : ℝ} (hν : 0<ν)
    (κ : Ω→Site d→Fin d→Fin d→ℝ) (τ : Ω≃ᵐ Ω)
    (hτ : MeasurePreserving τ μ μ)
    (hκ : ∀ ω x i j,κ ω (siteShift a x) i j=κ (τ ω) x i j)
    (s : Fin d→ℝ) :
    (∫ ω,‖((U.shifted a).normalizedCoarseMatrix (show 0<(U.shifted a).volume from hU)
      hν (κ ω) s-1).toEuclideanLin.toContinuousLinearMap‖^2 ∂μ)=
      ∫ ω,‖(U.normalizedCoarseMatrix hU hν (κ ω) s-1).toEuclideanLin.toContinuousLinearMap‖^2 ∂μ := by
  have he (ω : Ω) : (U.shifted a).normalizedCoarseMatrix (show 0<(U.shifted a).volume from hU)
      hν (κ ω) s=U.normalizedCoarseMatrix hU hν (κ (τ ω)) s := by
    rw [U.normalizedCoarseMatrix_shift a hU hν]
    congr 1
    funext x i j
    exact hκ ω x i j
  simp_rw [he]
  exact hτ.integral_comp' (fun ω=>‖(U.normalizedCoarseMatrix hU hν (κ ω) s-1).toEuclideanLin.toContinuousLinearMap‖^2)

theorem integral_corrector_energy_shift_eq [IsProbabilityMeasure μ]
    (hsize : ∀ i,0<U.size i) (hU : 0<U.volume) {ν : ℝ} (hν : 0<ν)
    (κ : Ω→Site d→Fin d→Fin d→ℝ) (τ : Ω≃ᵐ Ω)
    (hτ : MeasurePreserving τ μ μ)
    (hκ : ∀ ω x i j,κ ω (siteShift a x) i j=κ (τ ω) x i j)
    (P : Datum d) (z w : Ω→Site d→ℝ)
    (hz : ∀ ω,let Z := U.minimiser hU (fun _ _=>hν) (κ ω) P
      ∀ e∈U.edges,grad (z ω) e.1 e.2=(U.residual (fun _ _=>ν) (κ ω) Z-Z.1) e.1 e.2)
    (hw : ∀ ω,let V := U.shifted a
      let W := V.minimiser (show 0<V.volume from hU) (fun _ _=>hν) (κ ω) P
      ∀ e∈V.edges,grad (w ω) e.1 e.2=(V.residual (fun _ _=>ν) (κ ω) W-W.1) e.1 e.2) :
    (∫ ω,ν*(U.shifted a).edgeInner (grad (w ω)) (grad (w ω)) ∂μ)=
      ∫ ω,ν*U.edgeInner (grad (z ω)) (grad (z ω)) ∂μ := by
  have he (ω : Ω) : ν*(U.shifted a).edgeInner (grad (w ω)) (grad (w ω))=
      ν*U.edgeInner (grad (z (τ ω))) (grad (z (τ ω))) := by
    rw [(U.shifted a).corrector_energy_eq_coarseDefect (fun i=>hsize i) (show 0<(U.shifted a).volume from hU) hν (κ ω) P (w ω) (hw ω),
      U.corrector_energy_eq_coarseDefect hsize hU hν (κ (τ ω)) P (z (τ ω)) (hz (τ ω)),
      U.coarseForm_shift a hU]
    congr 1
    congr 1
    funext x i j
    exact hκ ω x i j
  simp_rw [he]
  exact hτ.integral_comp' (fun ω=>ν*U.edgeInner (grad (z ω)) (grad (z ω)))

/-- Two cells of equal side lengths differ by a translation. -/
theorem shifted_eq_of_size_eq (V : Box d) (hsize : U.size=V.size) :
    U.shifted (V.corner-U.corner)=V := by
  cases U
  cases V
  simp_all [shifted,add_sub_cancel]

theorem integral_normalizedCoarseMatrix_eq_of_size_eq
    (V : Box d) (hU : 0<U.volume) (hV : 0<V.volume) (hUV : U.size=V.size)
    {ν : ℝ} (hν : 0<ν) (κ : Ω→Site d→Fin d→Fin d→ℝ)
    (τ : Site d→Ω≃ᵐ Ω) (hτ : ∀ a,MeasurePreserving (τ a) μ μ)
    (hκ : ∀ a ω x i j,κ ω (siteShift a x) i j=κ (τ a ω) x i j)
    (s : Fin d→ℝ) :
    (∫ ω,‖(V.normalizedCoarseMatrix hV hν (κ ω) s-1).toEuclideanLin.toContinuousLinearMap‖^2 ∂μ)=
      ∫ ω,‖(U.normalizedCoarseMatrix hU hν (κ ω) s-1).toEuclideanLin.toContinuousLinearMap‖^2 ∂μ := by
  generalize ht : V.corner-U.corner=t
  have he : U.shifted t=V := by rw [←ht]; exact U.shifted_eq_of_size_eq V hUV
  clear ht
  subst V
  exact U.integral_normalizedCoarseMatrix_shift_eq t hU hν κ (τ t) (hτ t) (hκ t) s

/-- Stationarity transports the square integrability of the normalized
matrix defect, as well as its numerical second moment. -/
theorem memLp_normalizedCoarseMatrix_sub_one_norm_two_of_size_eq
    (V : Box d) (hU : 0<U.volume) (hV : 0<V.volume) (hUV : U.size=V.size)
    {ν : ℝ} (hν : 0<ν) (κ : Ω→Site d→Fin d→Fin d→ℝ)
    (τ : Site d→Ω≃ᵐ Ω) (hτ : ∀ a,MeasurePreserving (τ a) μ μ)
    (hκ : ∀ a ω x i j,κ ω (siteShift a x) i j=κ (τ a ω) x i j)
    (s : Fin d→ℝ)
    (hD : MemLp (fun ω=>‖(U.normalizedCoarseMatrix hU hν (κ ω) s-1).toEuclideanLin.toContinuousLinearMap‖) 2 μ) :
    MemLp (fun ω=>‖(V.normalizedCoarseMatrix hV hν (κ ω) s-1).toEuclideanLin.toContinuousLinearMap‖) 2 μ := by
  generalize ht : V.corner-U.corner=t
  have he : U.shifted t=V := by rw [←ht]; exact U.shifted_eq_of_size_eq V hUV
  clear ht
  subst V
  have hh := hD.comp_measurePreserving (hτ t)
  have hm (ω : Ω) : (U.shifted t).normalizedCoarseMatrix (show 0<(U.shifted t).volume from hU)
      hν (κ ω) s=U.normalizedCoarseMatrix hU hν (κ (τ t ω)) s := by
    rw [U.normalizedCoarseMatrix_shift t hU hν]
    congr 1
    funext x i j
    exact hκ t ω x i j
  simp_rw [hm]
  exact hh

theorem integral_corrector_energy_eq_of_size_eq [IsProbabilityMeasure μ]
    (V : Box d) (hsize : ∀ i,0<U.size i) (hU : 0<U.volume) (hV : 0<V.volume)
    (hUV : U.size=V.size) {ν : ℝ} (hν : 0<ν)
    (κ : Ω→Site d→Fin d→Fin d→ℝ)
    (τ : Site d→Ω≃ᵐ Ω) (hτ : ∀ a,MeasurePreserving (τ a) μ μ)
    (hκ : ∀ a ω x i j,κ ω (siteShift a x) i j=κ (τ a ω) x i j)
    (P : Datum d) (z w : Ω→Site d→ℝ)
    (hz : ∀ ω,let Z := U.minimiser hU (fun _ _=>hν) (κ ω) P
      ∀ e∈U.edges,grad (z ω) e.1 e.2=(U.residual (fun _ _=>ν) (κ ω) Z-Z.1) e.1 e.2)
    (hw : ∀ ω,let W := V.minimiser hV (fun _ _=>hν) (κ ω) P
      ∀ e∈V.edges,grad (w ω) e.1 e.2=(V.residual (fun _ _=>ν) (κ ω) W-W.1) e.1 e.2) :
    (∫ ω,ν*V.edgeInner (grad (w ω)) (grad (w ω)) ∂μ)=
      ∫ ω,ν*U.edgeInner (grad (z ω)) (grad (z ω)) ∂μ := by
  generalize ht : V.corner-U.corner=t
  have he : U.shifted t=V := by rw [←ht]; exact U.shifted_eq_of_size_eq V hUV
  clear ht
  subst V
  exact U.integral_corrector_energy_shift_eq t hsize hU hν κ (τ t) (hτ t) (hκ t) P z w hz hw

end Box
end OrientedLines.Discrete
