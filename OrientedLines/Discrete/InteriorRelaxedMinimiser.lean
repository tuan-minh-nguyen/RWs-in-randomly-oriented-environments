module

public import OrientedLines.Discrete.RelaxedEnergy
public import OrientedLines.Discrete.PairBound
public import OrientedLines.Discrete.MaximumPrinciple

/-!
# The interior-divergence relaxation in Lemma 4.3

Dropping the boundary divergence and mean constraints gives a larger
finite-dimensional space of fluxes. We construct the actual relaxed
minimiser and prove its energy defect against the two constrained
responses, including the mixed pairing.
-/

@[expose] public section
open Finset
namespace OrientedLines.Discrete.Box

variable {d : ℕ} (U : Box d)

/-- Cell fluxes whose weighted divergence vanishes only in the interior. -/
def solInterior : Submodule ℝ (Site d → Fin d → ℝ) where
  carrier := {G | G ∈ U.edgeSupported ∧ ∀ f ∈ U.potZero, U.edgeInner G f = 0}
  add_mem' hG hH :=
    ⟨U.edgeSupported.add_mem hG.1 hH.1, fun f hf => by
      rw [U.edgeInner_add_left,hG.2 f hf,hH.2 f hf,add_zero]⟩
  zero_mem' := ⟨U.edgeSupported.zero_mem,fun f _ => U.edgeInner_zero_left f⟩
  smul_mem' c _ hG :=
    ⟨U.edgeSupported.smul_mem c hG.1,fun f hf => by
      rw [U.edgeInner_smul_left,hG.2 f hf,mul_zero]⟩

theorem mem_solInterior {G : Site d → Fin d → ℝ} :
    G ∈ U.solInterior ↔ G ∈ U.edgeSupported ∧ ∀ f ∈ U.potZero, U.edgeInner G f = 0 := Iff.rfl

theorem solInterior_le_edgeSupported : U.solInterior ≤ U.edgeSupported :=
  fun _ h => h.1

theorem solZero_le_solInterior : U.solZero ≤ U.solInterior := by
  intro G hG
  refine ⟨hG.1,?_⟩
  rintro _ ⟨f,hf,rfl⟩
  exact hG.2 f

theorem mem_solInterior_iff_adjDiv (hU : 0 < U.volume) {G : Site d → Fin d → ℝ} :
    G ∈ U.solInterior ↔ G ∈ U.edgeSupported ∧ ∀ x ∈ U.interior, U.adjDiv G x = 0 := by
  constructor
  · intro h
    refine ⟨h.1,fun x hx => U.adjDiv_eq_zero_of_forall_zeroBoundary hU ?_ hx⟩
    intro f hf
    exact h.2 _ (U.grad_mem_potZero hf)
  · rintro ⟨hG,hdiv⟩
    refine ⟨hG,?_⟩
    rintro _ ⟨f,hf,rfl⟩
    change U.edgeInner G (grad f) = 0
    rw [U.edgeInner_comm,U.edgeInner_grad]
    unfold Box.inner
    rw [Finset.sum_eq_zero,zero_div]
    intro x _
    by_cases hx : x ∈ U.interior
    · rw [hdiv x hx,mul_zero]
    · rw [hf x hx,mul_zero,zero_mul]

noncomputable instance : FiniteDimensional ℝ U.solInterior :=
  FiniteDimensional.of_injective
    (Submodule.inclusion U.solInterior_le_edgeSupported) (Submodule.inclusion_injective _)

/-- A relaxed response with prescribed affine potential and no flux mean constraint. -/
def IsInteriorRelaxed (p : Fin d → ℝ) (z : EdgePair d) : Prop :=
  z.1 - constField p ∈ U.potZero ∧ z.2 ∈ U.solInterior

theorem isInteriorRelaxed_of_isAdmissible {p : Fin d → ℝ} {z : EdgePair d}
    (hz : U.IsAdmissible p 0 z) : U.IsInteriorRelaxed p z := by
  have he : z.2 - constField (0 : Fin d → ℝ) = z.2 := by funext x i; simp [constField]
  exact ⟨hz.1,U.solZero_le_solInterior (he ▸ hz.2)⟩

private theorem energy_pos_of_supported (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    (κ : Site d → Fin d → Fin d → ℝ) (z : EdgePair d)
    (hF : z.1 ∈ U.edgeSupported) (hG : z.2 ∈ U.edgeSupported) (hz : z ≠ 0) :
    0 < U.energy σ κ z := by
  apply lt_of_le_of_ne (U.energy_nonneg (fun x i => (hσ x i).le) κ z)
  intro h
  symm at h
  rw [energy_eq] at h
  have hf := U.edgeInner_mulHom_self_nonneg (fun x i => (hσ x i).le) z.1
  have hg := U.edgeInner_mulHom_self_nonneg (fun x i => inv_nonneg.2 (hσ x i).le)
    (z.2 - U.streamOp κ z.1)
  have h₁ : z.1 = 0 := by
    have hzero : U.edgeInner z.1 (mulHom σ z.1) = 0 := by linarith only [h,hf,hg]
    funext x i
    by_cases he : (x,i) ∈ U.edges
    · exact U.eq_zero_of_edgeInner_mulHom_self hU hσ hzero he
    · exact hF x i he
  have hstream : U.streamOp κ z.1 = 0 := by
    have hh : U.streamHom κ z.1 = 0 := by rw [h₁,map_zero]
    exact hh
  rw [hstream,sub_zero] at h hg
  have h₂ : z.2 = 0 := by
    have hzero : U.edgeInner z.2 (mulHom (fun x i => (σ x i)⁻¹) z.2) = 0 := by
      linarith only [h,hf,hg]
    funext x i
    by_cases he : (x,i) ∈ U.edges
    · exact U.eq_zero_of_edgeInner_mulHom_self hU (fun x i => inv_pos.2 (hσ x i)) hzero he
    · exact hG x i he
  exact hz (Prod.ext h₁ h₂)

/-- The interior-divergence relaxation has a unique minimiser. -/
theorem existsUnique_interiorRelaxed_min (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    (κ : Site d → Fin d → Fin d → ℝ) (p : Fin d → ℝ) :
    ∃! z : EdgePair d, U.IsInteriorRelaxed p z ∧
      ∀ z', U.IsInteriorRelaxed p z' → U.energy σ κ z ≤ U.energy σ κ z' := by
  let V := U.potZero × U.solInterior
  let i : V →ₗ[ℝ] EdgePair d := LinearMap.prodMap U.potZero.subtype U.solInterior.subtype
  let z₀ : EdgePair d := (constField p,0)
  have hi : Function.Injective i := fun x y hxy =>
    Prod.ext (Subtype.ext (congrArg Prod.fst hxy)) (Subtype.ext (congrArg Prod.snd hxy))
  have hadm (z : EdgePair d) : U.IsInteriorRelaxed p z ↔ ∃ w : V, z = z₀ + i w := by
    constructor
    · rintro ⟨h₁,h₂⟩
      refine ⟨(⟨z.1-constField p,h₁⟩,⟨z.2,h₂⟩), Prod.ext ?_ ?_⟩
      · change z.1 = constField p + (z.1-constField p)
        abel
      · change z.2 = 0 + z.2
        rw [zero_add]
    · rintro ⟨w,rfl⟩
      change constField p + (w.1 : Site d → Fin d → ℝ) - constField p ∈ U.potZero ∧
        0 + (w.2 : Site d → Fin d → ℝ) ∈ U.solInterior
      rw [add_sub_cancel_left,zero_add]
      exact ⟨w.1.2,w.2.2⟩
  let B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ := (U.energyBil σ κ).compl₁₂ i i
  let L : V →ₗ[ℝ] ℝ := (U.energyBil σ κ z₀).comp i
  have hsymm (v w : V) : B v w = B w v := U.energyBil_comm σ κ _ _
  have hpos (w : V) (hw : w ≠ 0) : 0 < B w w :=
    energy_pos_of_supported U hU hσ κ (i w) (U.potZero_le_edgeSupported w.1.2)
      (U.solInterior_le_edgeSupported w.2.2) (fun h => hw (hi (h.trans (map_zero i).symm)))
  have hquad (w : V) : U.energy σ κ (z₀+i w) = Analysis.quadratic B L w + U.energy σ κ z₀ := by
    unfold energy Analysis.quadratic B L
    simp only [map_add,LinearMap.add_apply, LinearMap.comp_apply,LinearMap.compl₁₂_apply]
    rw [U.energyBil_comm σ κ (i w) z₀]
    ring
  obtain ⟨w₀,hw⟩ := Analysis.exists_forall_apply_eq hpos L
  refine ⟨z₀+i w₀,⟨(hadm _).2 ⟨w₀,rfl⟩,?_⟩,?_⟩
  · intro z hz
    obtain ⟨w,rfl⟩ := (hadm _).1 hz
    simp only [hquad]
    linarith only [Analysis.quadratic_le hsymm hpos hw w]
  · intro z hz
    obtain ⟨w,rfl⟩ := (hadm _).1 hz.1
    have hh := hz.2 _ ((hadm _).2 ⟨w₀,rfl⟩)
    simp only [hquad] at hh
    have he := Analysis.eq_of_quadratic_le hsymm hpos hw (le_of_add_le_add_right hh)
    rw [he]

/-- The exact cross pairing with a constrained pure-flux response.
Only the interior divergence condition is needed for the relaxed flux. -/
theorem crossForm_interiorRelaxed (h : ∀ j, 0 < U.size j)
    (κ : Site d → Fin d → Fin d → ℝ) {p q : Fin d → ℝ} {z w : EdgePair d}
    (hz : U.IsInteriorRelaxed p z) (hw : U.IsAdmissible 0 q w) :
    U.crossForm κ z w = ∑ i, p i * q i := by
  have hw₁ : w.1 ∈ U.potZero := by
    have he : w.1 - constField (0 : Fin d → ℝ) = w.1 := by funext x i; simp [constField]
    exact he ▸ hw.1
  rw [U.crossForm_eq, hz.2.2 _ hw₁,add_zero]
  have hz₁ : z.1 = constField p + (z.1-constField p) := by abel
  have hw₂ : w.2 = constField q + (w.2-constField q) := by abel
  rw [hz₁,hw₂,U.edgeInner_add_left,U.edgeInner_add_right,U.edgeInner_add_right,
    U.edgeInner_eq_zero_of_mem_potZero_of_mem_solZero hz.1 hw.2]
  have h₁ : U.edgeInner (constField p) (constField q) = ∑ i, p i * q i := by
    rw [U.edgeInner_comm,U.edgeInner_constField]
    exact Finset.sum_congr rfl fun i _ => by
      rw [U.edgeMean_of_const (F := constField q) (c := q i) h i (fun _ => rfl),mul_comm]
  have h₂ : U.edgeInner (constField p) (w.2-constField q) = 0 := by
    rw [U.edgeInner_comm,U.edgeInner_constField]
    exact Finset.sum_eq_zero fun i _ => by rw [U.edgeMean_eq_zero_of_mem_solZero hw.2 i,mul_zero]
  have h₃ : U.edgeInner (z.1-constField p) (constField q) = 0 := by
    rw [U.edgeInner_constField]
    exact Finset.sum_eq_zero fun i _ => by rw [U.edgeMean_eq_zero_of_mem_potZero hz.1 i,mul_zero]
  rw [h₁,h₂,h₃]
  ring

/-- The energy defect (relaxen) for the actual relaxed admissible class.
For the normalized pure responses in Lemma 4.3 the data pair to one. -/
theorem interiorRelaxed_defect (h : ∀ j, 0 < U.size j)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ)
    {p q : Fin d → ℝ} {z zbar w : EdgePair d}
    (hz : U.IsAdmissible p 0 z) (hbar : U.IsInteriorRelaxed p zbar)
    (hmin : ∀ z', U.IsInteriorRelaxed p z' → U.energy σ κ zbar ≤ U.energy σ κ z')
    (hw : U.IsAdmissible 0 q w) :
    U.energy σ κ (z-zbar) ≤ U.energy σ κ z + U.energy σ κ w - 2 * ∑ i, p i*q i := by
  have hz' := U.isInteriorRelaxed_of_isAdmissible hz
  have hD : (z-zbar).1 ∈ U.potZero := by
    have he : (z-zbar).1 = (z.1-constField p)-(zbar.1-constField p) := by
      change z.1-zbar.1 = _
      abel
    rw [he]
    exact U.potZero.sub_mem hz'.1 hbar.1
  refine U.energyBil_sub_le hσ κ (fun t => hmin _ ?_) ?_
  · exact ⟨by
      change zbar.1 + t • (z-zbar).1 - constField p ∈ U.potZero
      rw [show zbar.1 + t • (z-zbar).1 - constField p =
        (zbar.1-constField p)+t • (z-zbar).1 by abel]
      exact U.potZero.add_mem hbar.1 (U.potZero.smul_mem _ hD),
      U.solInterior.add_mem hbar.2 (U.solInterior.smul_mem _
        (U.solInterior.sub_mem hz'.2 hbar.2))⟩
  · rw [← U.crossForm_interiorRelaxed h κ hbar hw]
    exact U.two_crossForm_le_energy_add hσ κ _ _

private theorem edgeInner_self_zero_supported (hU : 0 < U.volume)
    {G : Site d → Fin d → ℝ} (hG : G ∈ U.edgeSupported) (h : U.edgeInner G G = 0) : G = 0 := by
  have hmul : mulHom (fun (_ : Site d) (_ : Fin d) => (1:ℝ)) G = G := by
    funext x i
    simp
  have hi : U.edgeInner G (mulHom (fun _ _ => (1:ℝ)) G) = 0 := by rw [hmul]; exact h
  funext x i
  by_cases he : (x,i) ∈ U.edges
  · exact U.eq_zero_of_edgeInner_mulHom_self hU (fun _ _ => zero_lt_one) hi he
  · exact hG x i he

/-- On the supported fields, orthogonality to the relaxed fluxes is exactly
the zero-boundary potential constraint. -/
theorem mem_potZero_of_orthogonal_solInterior (hU : 0 < U.volume)
    {G : Site d → Fin d → ℝ} (hG : G ∈ U.edgeSupported)
    (hO : ∀ j ∈ U.solInterior, U.edgeInner G j = 0) : G ∈ U.potZero := by
  let B : U.potZero →ₗ[ℝ] U.potZero →ₗ[ℝ] ℝ :=
    U.edgeInnerBil.compl₁₂ U.potZero.subtype U.potZero.subtype
  let L : U.potZero →ₗ[ℝ] ℝ := -(U.edgeInnerBil G).comp U.potZero.subtype
  have hb (w : U.potZero) (hw : w ≠ 0) : 0 < B w w := by
    change 0 < U.edgeInner (w : Site d → Fin d → ℝ) w
    have hmul : mulHom (fun (_ : Site d) (_ : Fin d) => (1:ℝ)) (w : Site d → Fin d → ℝ) = w := by
      funext x i; simp
    have hn := U.edgeInner_mulHom_self_nonneg (fun _ _ => (zero_le_one : (0:ℝ) ≤ 1)) w
    rw [hmul] at hn
    exact lt_of_le_of_ne hn fun h =>
      hw (Subtype.ext (U.edgeInner_self_zero_supported hU (U.potZero_le_edgeSupported w.2) h.symm))
  obtain ⟨v,hv⟩ := Analysis.exists_forall_apply_eq hb L
  let j := G - (v : Site d → Fin d → ℝ)
  have hj : j ∈ U.solInterior := by
    refine ⟨U.edgeSupported.sub_mem hG (U.potZero_le_edgeSupported v.2),?_⟩
    intro f hf
    have he := hv ⟨f,hf⟩
    change U.edgeInner (v : Site d → Fin d → ℝ) f - U.edgeInner G f = 0 at he
    rw [show U.edgeInner j f = U.edgeInner G f - U.edgeInner (v : Site d → Fin d → ℝ) f from
      U.edgeInner_sub_left _ _ _]
    linarith only [he]
  have he : j = 0 := U.edgeInner_self_zero_supported hU hj.1 (by
    dsimp only [j]
    rw [U.edgeInner_sub_left]
    have h := hO j hj
    change U.edgeInner G (G-(v : Site d → Fin d → ℝ)) = 0 at h
    have hh := hj.2 v.1 v.2
    rw [U.edgeInner_comm] at hh
    change U.edgeInner (v : Site d → Fin d → ℝ) (G-(v : Site d → Fin d → ℝ)) = 0 at hh
    rw [h,hh,sub_zero])
  exact (sub_eq_zero.1 he).symm ▸ v.2

private theorem interior_relaxed_euler (U : Box d) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ)
    {p : Fin d → ℝ} {z : EdgePair d} (hz : U.IsInteriorRelaxed p z)
    (hmin : ∀ z', U.IsInteriorRelaxed p z' → U.energy σ κ z ≤ U.energy σ κ z')
    {v : EdgePair d} (hF : v.1 ∈ U.potZero) (hG : v.2 ∈ U.solInterior) :
    U.energyBil σ κ z v = 0 := by
  apply U.energyBil_eq_zero_of_isMin_line hσ κ
  intro t
  apply hmin
  refine ⟨?_,U.solInterior.add_mem hz.2 (U.solInterior.smul_mem _ hG)⟩
  change z.1 + t • v.1 - constField p ∈ U.potZero
  rw [show z.1+t • v.1-constField p = (z.1-constField p)+t • v.1 by abel]
  exact U.potZero.add_mem hz.1 (U.potZero.smul_mem _ hF)

/-- The residual of the relaxed minimiser is a zero-boundary gradient.
This is the relaxed flux Euler equation used before the manuscript
splits the response into the two scalar equations. -/
theorem interior_relaxed_residual_potential (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ)
    {p : Fin d → ℝ} {z : EdgePair d} (hz : U.IsInteriorRelaxed p z)
    (hmin : ∀ z', U.IsInteriorRelaxed p z' → U.energy σ κ z ≤ U.energy σ κ z') :
    mulHom (fun x i => (σ x i)⁻¹) (U.residualHom κ z) ∈ U.potZero := by
  apply U.mem_potZero_of_orthogonal_solInterior hU
  · have hs : U.residualHom κ z ∈ U.edgeSupported :=
      U.edgeSupported.sub_mem hz.2.1 (U.streamOp_mem_edgeSupported κ z.1)
    intro x i hx
    rw [mulHom_apply,hs x i hx,mul_zero]
  · intro v hv
    have h := U.interior_relaxed_euler hσ κ hz hmin
      (v := ((0 : Site d → Fin d → ℝ),v)) U.potZero.zero_mem hv
    rw [energyBil_apply] at h
    have hz₀ : U.streamOp κ (0 : Site d → Fin d → ℝ) = 0 := (U.streamHom κ).map_zero
    rw [map_zero,U.edgeInner_zero_right,hz₀,sub_zero,zero_add] at h
    rw [U.edgeInner_comm,U.edgeInner_mulHom_comm]
    exact h

/-- The two scalar weak equations underlying the maximum-principle step
of Lemma 4.3. The gradients are those of the affine potential plus or
minus the relaxed residual potential. -/
theorem interior_relaxed_scalar_equations (hU : 0 < U.volume) {ν : ℝ} (hν : 0 < ν)
    (κ : Site d → Fin d → Fin d → ℝ) {p : Fin d → ℝ} {z : EdgePair d}
    (hz : U.IsInteriorRelaxed p z)
    (hmin : ∀ z', U.IsInteriorRelaxed p z' →
      U.energy (fun _ _ => ν) κ z ≤ U.energy (fun _ _ => ν) κ z') :
    ∃ psi ∈ U.zeroBoundary,
      grad psi = ν⁻¹ • U.residualHom κ z ∧
      ∀ v ∈ U.potZero,
        U.edgeInner (ν • (z.1 + grad psi) + U.streamOp κ (z.1 + grad psi)) v = 0 ∧
        U.edgeInner (ν • (z.1 - grad psi) - U.streamOp κ (z.1 - grad psi)) v = 0 := by
  let W := ν⁻¹ • U.residualHom κ z
  have hW : W ∈ U.potZero := U.interior_relaxed_residual_potential hU
    (fun _ _ => hν) κ hz hmin
  obtain ⟨ψ,hψ,hgrad⟩ := U.mem_potZero.1 hW
  refine ⟨ψ,hψ,hgrad,?_⟩
  intro v hv
  rw [hgrad]
  have hγ : ν • W + U.streamOp κ z.1 = z.2 := by
    change ν • (ν⁻¹ • ((z.2 : Site d → Fin d → ℝ) - U.streamOp κ z.1)) + _ = _
    rw [smul_smul,mul_inv_cancel₀ hν.ne',one_smul,sub_add_cancel]
  have hflux : U.edgeInner (ν • W + U.streamOp κ z.1) v = 0 :=
    hγ.symm ▸ hz.2.2 v hv
  have hr := U.interior_relaxed_euler (fun _ _ => hν) κ hz hmin
    (v := (v,(0 : Site d → Fin d → ℝ))) hv U.solInterior.zero_mem
  rw [energyBil_apply] at hr
  change U.edgeInner z.1 (ν • v) +
      U.edgeInner (U.residualHom κ z) (ν⁻¹ • (0 - U.streamOp κ v)) = 0 at hr
  have hskew : U.edgeInner (U.streamOp κ W) v + U.edgeInner W (U.streamOp κ v) = 0 := by
    rw [U.edgeInner_comm (U.streamOp κ W) v,U.edgeInner_streamOp,
      U.edgeInner_streamOp,U.streamForm_skew κ v]
    ring
  rw [U.edgeInner_smul_right,U.edgeInner_smul_right,zero_sub,
    show U.edgeInner (U.residualHom κ z) (-U.streamOp κ v) =
      - U.edgeInner (U.residualHom κ z) (U.streamOp κ v) by
        rw [← neg_one_smul ℝ (U.streamOp κ v),U.edgeInner_smul_right,neg_one_mul],
    mul_neg,U.edgeInner_comm z.1 v,← U.edgeInner_smul_left ν] at hr
  have hfirst : U.edgeInner (ν • z.1 + U.streamOp κ W) v = 0 := by
    rw [U.edgeInner_add_left,U.edgeInner_smul_left]
    have he : U.edgeInner W (U.streamOp κ v) =
        ν⁻¹ * U.edgeInner (U.residualHom κ z) (U.streamOp κ v) :=
      U.edgeInner_smul_left _ _ _
    rw [he] at hskew
    rw [U.edgeInner_smul_left,U.edgeInner_comm v z.1] at hr
    linarith only [hr,hskew]
  have hp : ν • (z.1+W) + U.streamOp κ (z.1+W) =
      (ν • z.1 + U.streamOp κ W) + (ν • W + U.streamOp κ z.1) := by
    rw [smul_add,U.streamOp_add]
    abel
  have hm : ν • (z.1-W) - U.streamOp κ (z.1-W) =
      (ν • z.1 + U.streamOp κ W) - (ν • W + U.streamOp κ z.1) := by
    rw [smul_sub,show U.streamOp κ (z.1-W) = U.streamOp κ z.1 - U.streamOp κ W from
      (U.streamHom κ).map_sub _ _]
    abel
  rw [hp,hm,U.edgeInner_add_left,U.edgeInner_sub_left,hfirst,hflux,add_zero,sub_zero]
  exact ⟨rfl,rfl⟩

private theorem edgeInner_mulHom_add_self_le {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 ≤ σ x i) (f g : Site d → Fin d → ℝ) :
    U.edgeInner (f+g) (mulHom σ (f+g)) ≤
      2 * U.edgeInner f (mulHom σ f) + 2 * U.edgeInner g (mulHom σ g) := by
  have h := U.edgeInner_mulHom_self_nonneg hσ (f-g)
  simp only [map_add, map_sub, U.edgeInner_add_left, U.edgeInner_add_right,
    U.edgeInner_sub_left, U.edgeInner_sub_right] at h ⊢
  linarith only [h]

/-- The precise pure-flux potential comparison in Lemma 4.3. This is
the deterministic gradient estimate with factor four before averaging. -/
theorem interiorRelaxed_pureFlux_defect (h : ∀ j, 0 < U.size j)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ)
    {p q : Fin d → ℝ} {z zbar w : EdgePair d}
    (hz : U.IsAdmissible p 0 z) (hbar : U.IsInteriorRelaxed p zbar)
    (hmin : ∀ z', U.IsInteriorRelaxed p z' →
      U.energy σ κ zbar ≤ U.energy σ κ z')
    (hw : U.IsAdmissible 0 q w) :
    let f := w.1 - mulHom (fun x i => (σ x i)⁻¹) (U.residualHom κ zbar)
    U.edgeInner f (mulHom σ f) ≤
      4 * (U.energy σ κ z + U.energy σ κ w - 2 * ∑ i, p i*q i) := by
  let τ := fun x i => (σ x i)⁻¹
  let A := w.1 - mulHom τ (U.residualHom κ z)
  let B := mulHom τ (U.residualHom κ z) - mulHom τ (U.residualHom κ zbar)
  let gap := U.energy σ κ z + U.energy σ κ w - 2 * ∑ i, p i*q i
  have hA : U.edgeInner A (mulHom σ A) ≤ gap := by
    have he := U.pairDefect_eq hσ κ w z
    have hc : U.crossForm κ w z = ∑ i, p i*q i := by
      rw [U.crossForm_eq, U.edgeInner_comm w.1 z.2, U.edgeInner_comm w.2 z.1, add_comm,
        ← U.crossForm_eq]
      exact U.crossForm_of_isAdmissible h κ hz hw
    rw [hc] at he
    unfold pairDefect at he
    have hn := U.edgeInner_mulHom_self_nonneg (fun x i => inv_nonneg.2 (hσ x i).le)
      (U.residualHom κ w - mulHom σ z.1)
    change U.edgeInner A (mulHom σ A) +
      U.edgeInner (U.residualHom κ w - mulHom σ z.1)
        (mulHom τ (U.residualHom κ w - mulHom σ z.1)) = _ at he
    dsimp only [gap]
    linarith only [he,hn]
  have hB : U.edgeInner B (mulHom σ B) ≤ gap := by
    have hd := U.interiorRelaxed_defect h hσ κ hz hbar hmin hw
    have he : B = mulHom τ (U.residualHom κ (z-zbar)) := by
      unfold B
      rw [map_sub,map_sub]
    rw [he,mulHom_mulHom_inv hσ (U.residualHom κ (z-zbar)), U.edgeInner_comm]
    have hn := U.edgeInner_mulHom_self_nonneg (fun x i => (hσ x i).le) (z-zbar).1
    rw [energy_eq] at hd
    simp only [residualHom_apply]
    dsimp only [gap,τ]
    linarith only [hd,hn]
  have he : w.1 - mulHom τ (U.residualHom κ zbar) = A+B := by
    dsimp only [A,B]; abel
  change U.edgeInner (w.1 - mulHom τ (U.residualHom κ zbar))
      (mulHom σ (w.1 - mulHom τ (U.residualHom κ zbar))) ≤ 4*gap
  rw [he]
  exact (U.edgeInner_mulHom_add_self_le (fun x i => (hσ x i).le) A B).trans
    (by linarith only [hA,hB])

/-- Affine boundary data anchored at the lower corner of the cell. -/
def relaxedAffineData (p : Fin d → ℝ) (x : Site d) : ℝ :=
  ∑ j, p j * ((x j : ℝ) - (U.corner j : ℝ))

theorem grad_relaxedAffineData (p : Fin d → ℝ) :
    grad (U.relaxedAffineData p) = constField p := by
  funext x i
  unfold grad relaxedAffineData constField
  rw [← Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · simp only [Pi.add_apply, Int.cast_add, unit_self, Int.cast_one]
    ring
  · intro j _ hj
    simp only [Pi.add_apply, unit_of_ne hj, add_zero,sub_self]

/-- The scalar responses in Lemma 4.3 satisfy exact weighted divergence
equations at each interior vertex, with the stated affine boundary data. -/
theorem interior_relaxed_scalar_dirichlet (hU : 0 < U.volume) {ν : ℝ} (hν : 0 < ν)
    (κ : Site d → Fin d → Fin d → ℝ) {p : Fin d → ℝ} {z : EdgePair d}
    (hz : U.IsInteriorRelaxed p z)
    (hmin : ∀ z', U.IsInteriorRelaxed p z' →
      U.energy (fun _ _ => ν) κ z ≤ U.energy (fun _ _ => ν) κ z') :
    ∃ u ∈ U.zeroBoundary, ∃ ψ ∈ U.zeroBoundary,
      z.1 = constField p + grad u ∧ grad ψ = ν⁻¹ • U.residualHom κ z ∧
      ∀ x ∈ U.interior,
        let hp := U.relaxedAffineData p + u + ψ
        let hm := U.relaxedAffineData p + u - ψ
        U.adjDiv (ν • grad hp + U.streamOp κ (grad hp)) x = 0 ∧
        U.adjDiv (ν • grad hm - U.streamOp κ (grad hm)) x = 0 := by
  obtain ⟨u,hu,he⟩ := U.mem_potZero.1 hz.1
  have hf : z.1 = constField p + grad u := by rw [he]; abel
  obtain ⟨ψ,hψ,hψ',hweak⟩ := U.interior_relaxed_scalar_equations hU hν κ hz hmin
  refine ⟨u,hu,ψ,hψ,hf,hψ',fun x hx => ?_⟩
  simp only [grad_add, show grad (U.relaxedAffineData p + u - ψ) =
    grad (U.relaxedAffineData p + u) - grad ψ from gradHom.map_sub _ _,
    U.grad_relaxedAffineData,← hf]
  constructor
  · apply U.adjDiv_eq_zero_of_forall_zeroBoundary hU _ hx
    exact fun f hf => (hweak (grad f) (U.grad_mem_potZero hf)).1
  · apply U.adjDiv_eq_zero_of_forall_zeroBoundary hU _ hx
    exact fun f hf => (hweak (grad f) (U.grad_mem_potZero hf)).2

end OrientedLines.Discrete.Box

namespace OrientedLines.Discrete

/-- A finite-cell harmonic response stays in the range of its prescribed
boundary data. The same comparison works for the forward and adjoint
rates, provided the interior can reach the boundary. -/
theorem mem_Icc_of_dirichlet_boundary_mem_Icc {V : Type*} [Fintype V] [Nonempty V]
    {c : V → V → ℝ} {A : Finset V} {f : V → ℝ} {a b : ℝ}
    (hc : ∀ u v, 0 ≤ c u v) (hL : ∀ x ∈ A, jumpGenerator c f x = 0)
    (hbd : ∀ x, x ∉ A → f x ∈ Set.Icc a b)
    (hreach : ∀ x ∈ A, ∃ y, y ∉ A ∧ Reaches c A x y) (x : V) :
    f x ∈ Set.Icc a b := by
  have upper {g : V → ℝ} {B : ℝ}
      (hL' : ∀ y ∈ A, jumpGenerator c g y = 0)
      (hB : ∀ y, y ∉ A → g y ≤ B) : ∀ y, g y ≤ B := by
    obtain ⟨z,hz⟩ := Finite.exists_max g
    have h : g z ≤ B := by
      by_cases hm : z ∈ A
      · obtain ⟨y,hy,hr⟩ := hreach z hm
        rw [← eq_of_reaches hc hL' hz hr rfl]
        exact hB y hy
      · exact hB z hm
    exact fun y => (hz y).trans h
  have high := upper hL (fun y hy => (hbd y hy).2) x
  have low := upper (g := fun y => -f y) (B := -a)
    (fun y hy => by rw [jumpGenerator_neg,hL y hy,neg_zero])
    (fun y hy => neg_le_neg (hbd y hy).1) x
  exact ⟨by linarith only [low],high⟩

end OrientedLines.Discrete
