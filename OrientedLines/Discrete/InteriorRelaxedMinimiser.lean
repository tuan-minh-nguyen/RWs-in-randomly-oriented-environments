module

public import OrientedLines.Discrete.RelaxedEnergy
public import OrientedLines.Discrete.PairBound
public import OrientedLines.Discrete.MaximumPrinciple
public import OrientedLines.Discrete.FreeDirection
public import OrientedLines.Discrete.Poincare
public import OrientedLines.Discrete.TrialBound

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

/-- The maximum principle on a finite lattice cell with a strictly positive forward rate. -/
theorem le_of_cell_generator_eq_zero (i₀ : Fin d)
    {a b : Site d → Fin d → ℝ} {f : Site d → ℝ} {B : ℝ}
    (ha : ∀ x ∈ U.interior, ∀ i, 0 ≤ a x i)
    (hb : ∀ x ∈ U.interior, ∀ i, 0 ≤ b x i)
    (hpos : ∀ x ∈ U.interior, 0 < a x i₀)
    (hL : ∀ x ∈ U.interior,
      (∑ i, (a x i * (f (x + unit i) - f x) +
        b x i * (f (x - unit i) - f x))) = 0)
    (hB : ∀ x ∈ U.vertices, x ∉ U.interior → f x ≤ B)
    {x : Site d} (hx : x ∈ U.vertices) : f x ≤ B := by
  classical
  obtain ⟨z,hz,hmax⟩ := Finset.exists_max_image U.vertices f ⟨x,hx⟩
  let s := U.vertices.filter (fun y => f y = f z)
  obtain ⟨y,hy,hymax⟩ := Finset.exists_max_image s (fun y => y i₀)
    ⟨z,Finset.mem_filter.mpr ⟨hz,rfl⟩⟩
  have hyv := (Finset.mem_filter.mp hy).1
  have hyf := (Finset.mem_filter.mp hy).2
  have hbd : y ∉ U.interior := by
    intro hi
    have hplus (i : Fin d) : a y i * (f (y + unit i) - f y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (ha y hi i)
        (sub_nonpos.mpr (by rw [hyf]; exact hmax _ (U.add_unit_mem_vertices hi i)))
    have hminus (i : Fin d) : b y i * (f (y - unit i) - f y) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (hb y hi i)
        (sub_nonpos.mpr (by rw [hyf]; exact hmax _ (U.sub_unit_mem_vertices hi i)))
    have hsum := (Finset.sum_eq_zero_iff_of_nonpos
      (s := Finset.univ)
      (fun i _ => add_nonpos (hplus i) (hminus i))).mp (hL y hi) i₀ (Finset.mem_univ _)
    have hzero : a y i₀ * (f (y + unit i₀) - f y) = 0 := by
      linarith [hplus i₀,hminus i₀]
    have heq : f (y + unit i₀) = f y :=
      sub_eq_zero.mp ((mul_eq_zero.mp hzero).resolve_left (ne_of_gt (hpos y hi)))
    have hn : y + unit i₀ ∈ s :=
      Finset.mem_filter.mpr ⟨U.add_unit_mem_vertices hi i₀, heq.trans hyf⟩
    have h := hymax _ hn
    simp only [Pi.add_apply,unit_self] at h
    omega
  exact (hmax x hx).trans (hyf ▸ hB y hyv hbd)

theorem abs_le_of_cell_generator_eq_zero (i₀ : Fin d)
    {a b : Site d → Fin d → ℝ} {f : Site d → ℝ} {B : ℝ}
    (ha : ∀ x ∈ U.interior, ∀ i, 0 ≤ a x i)
    (hb : ∀ x ∈ U.interior, ∀ i, 0 ≤ b x i)
    (hpos : ∀ x ∈ U.interior, 0 < a x i₀)
    (hL : ∀ x ∈ U.interior,
      (∑ i, (a x i * (f (x + unit i) - f x) +
        b x i * (f (x - unit i) - f x))) = 0)
    (hB : ∀ x ∈ U.vertices, x ∉ U.interior → |f x| ≤ B)
    {x : Site d} (hx : x ∈ U.vertices) : |f x| ≤ B := by
  have hupper := U.le_of_cell_generator_eq_zero i₀ ha hb hpos hL
    (fun y hy hy' => (abs_le.mp (hB y hy hy')).2) hx
  have hlower := U.le_of_cell_generator_eq_zero i₀ (f := fun y => -f y) ha hb hpos
    (fun y hy => by
      calc
        _ = -(∑ i, (a y i * (f (y + unit i) - f y) +
            b y i * (f (y - unit i) - f y))) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun i _ => by ring
        _ = 0 := by rw [hL y hy, neg_zero])
    (fun y hy hy' => by linarith [(abs_le.mp (hB y hy hy')).1]) hx
  exact abs_le.mpr ⟨by linarith, hupper⟩

private theorem streamOp_neg_coeff (κ : Site d → Fin d → Fin d → ℝ)
    (Q : Site d → Fin d → ℝ) :
    U.streamOp (-κ) Q = -U.streamOp κ Q := by
  funext x i
  simp only [streamOp, streamNum, Pi.neg_apply, mul_neg, neg_mul,
    Finset.sum_neg_distrib, neg_div]

theorem cell_generator_eq_zero_of_div_eq_zero
    (κ : Site d → Fin d → Fin d → ℝ) (hκ : ∀ z i j, κ z i j = -κ z j i)
    (v : Site d → Fin d → ℝ) (hv : ∀ z i, v (z + unit i) i = v z i)
    (hcurl : ∀ z i, (∑ j, (κ z i j - κ (z - unit j) i j)) = -4 * v z i)
    (ν : ℝ) (f : Site d → ℝ)
    (hL : ∀ x ∈ U.interior, U.adjDiv (ν • grad f + U.streamOp κ (grad f)) x = 0) :
    ∀ x ∈ U.interior,
      (∑ i, ((ν / 2 + v x i) * (f (x + unit i) - f x) +
        (ν / 2 - v x i) * (f (x - unit i) - f x))) = 0 := by
  intro x hx
  have h := U.adjDiv_alpha_interior hx κ hκ v hv hcurl ν f
  rw [hL x hx,mul_zero] at h
  rw [Finset.mul_sum, ← Finset.sum_add_distrib] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem abs_relaxedAffineData_le (p : Fin d → ℝ)
    {x : Site d} (hx : x ∈ U.vertices) :
    |U.relaxedAffineData p x| ≤ ∑ j, |p j| * (U.size j : ℝ) := by
  unfold relaxedAffineData
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  obtain ⟨hl,hu⟩ := U.mem_vertices.mp hx j
  have hl' : (U.corner j : ℝ) ≤ (x j : ℝ) := by exact_mod_cast hl
  have hu' : (x j : ℝ) ≤ (U.corner j : ℝ) + (U.size j : ℝ) := by exact_mod_cast hu
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr hl')]
  exact mul_le_mul_of_nonneg_left (by linarith only [hu']) (abs_nonneg _)

/-- Affine data in directions with zero drift can be subtracted from a scalar solution. -/
theorem cell_generator_sub_affine (ν : ℝ) (v : Site d → Fin d → ℝ)
    (p₀ : Fin d → ℝ) (f : Site d → ℝ)
    (hfree : ∀ x ∈ U.interior, ∀ j, v x j * p₀ j = 0)
    (hL : ∀ x ∈ U.interior,
      (∑ i, ((ν / 2 + v x i) * (f (x + unit i) - f x) +
        (ν / 2 - v x i) * (f (x - unit i) - f x))) = 0) :
    ∀ x ∈ U.interior,
      (∑ i, ((ν / 2 + v x i) *
        ((f - U.relaxedAffineData p₀) (x + unit i) - (f - U.relaxedAffineData p₀) x) +
        (ν / 2 - v x i) *
        ((f - U.relaxedAffineData p₀) (x - unit i) - (f - U.relaxedAffineData p₀) x))) = 0 := by
  intro x hx
  rw [← hL x hx]
  apply Finset.sum_congr rfl
  intro i _
  have hp : U.relaxedAffineData p₀ (x + unit i) - U.relaxedAffineData p₀ x = p₀ i :=
    congrFun (congrFun (U.grad_relaxedAffineData p₀) x) i
  have hm : U.relaxedAffineData p₀ (x - unit i) - U.relaxedAffineData p₀ x = -p₀ i := by
    have h := congrFun (congrFun (U.grad_relaxedAffineData p₀) (x - unit i)) i
    change U.relaxedAffineData p₀ (x - unit i + unit i) -
      U.relaxedAffineData p₀ (x - unit i) = p₀ i at h
    rw [sub_add_cancel] at h
    linarith only [h]
  simp only [Pi.sub_apply]
  have h := hfree x hx i
  nlinarith only [hp,hm,h, congrArg (fun a => (ν / 2 + v x i)*a) hp,
    congrArg (fun a => (ν / 2 - v x i)*a) hm]

/-- Bounds for the two relaxed potentials on the bounded-drift event of Lemma 4.3. -/
theorem interior_relaxed_potential_bounds (i₀ : Fin d)
    (hU : 0 < U.volume) {ν : ℝ} (hν : 0 < ν)
    (κ : Site d → Fin d → Fin d → ℝ) (hκ : ∀ z i j, κ z i j = -κ z j i)
    (v : Site d → Fin d → ℝ) (hv : ∀ z i, v (z + unit i) i = v z i)
    (hcurl : ∀ z i, (∑ j, (κ z i j - κ (z - unit j) i j)) = -4 * v z i)
    (hvbound : ∀ x ∈ U.interior, ∀ i, |v x i| < ν / 2)
    {p : Fin d → ℝ} (p₀ : Fin d → ℝ)
    (hfree : ∀ x ∈ U.interior, ∀ j, v x j * p₀ j = 0) {z : EdgePair d}
    (hz : U.IsInteriorRelaxed p z)
    (hmin : ∀ z', U.IsInteriorRelaxed p z' →
      U.energy (fun _ _ => ν) κ z ≤ U.energy (fun _ _ => ν) κ z') :
    ∃ u ∈ U.zeroBoundary, ∃ ψ ∈ U.zeroBoundary,
      z.1 = constField p + grad u ∧ grad ψ = ν⁻¹ • U.residualHom κ z ∧
      ∀ x ∈ U.vertices,
        |u x| ≤ 2 * (∑ j, |p j - p₀ j| * (U.size j : ℝ)) ∧
        |ψ x| ≤ ∑ j, |p j - p₀ j| * (U.size j : ℝ) := by
  let B := ∑ j, |p j - p₀ j| * (U.size j : ℝ)
  have hB : ∀ x ∈ U.vertices, |U.relaxedAffineData (p - p₀) x| ≤ B :=
    fun _ hx => U.abs_relaxedAffineData_le (p - p₀) hx
  obtain ⟨u,hu,ψ,hψ,hf,hgrad,hdir⟩ := U.interior_relaxed_scalar_dirichlet hU hν κ hz hmin
  let hp := U.relaxedAffineData p + u + ψ
  let hm := U.relaxedAffineData p + u - ψ
  have hLp := U.cell_generator_eq_zero_of_div_eq_zero κ hκ v hv hcurl ν hp
    (fun x hx => (hdir x hx).1)
  have hκ' : ∀ z i j, (-κ) z i j = -(-κ) z j i := by
    intro z i j
    simp only [Pi.neg_apply, neg_neg]
    rw [hκ z i j, neg_neg]
  have hv' : ∀ z i, (-v) (z + unit i) i = (-v) z i := by
    intro z i
    simp only [Pi.neg_apply,hv]
  have hcurl' : ∀ z i, (∑ j, ((-κ) z i j - (-κ) (z - unit j) i j)) = -4 * (-v) z i := by
    intro z i
    calc
      _ = -(∑ j, (κ z i j - κ (z - unit j) i j)) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun j _ => by simp only [Pi.neg_apply]; ring
      _ = _ := by rw [hcurl]; simp only [Pi.neg_apply]; ring
  have hLm := U.cell_generator_eq_zero_of_div_eq_zero (-κ) hκ' (-v) hv' hcurl' ν hm
    (fun x hx => by
      rw [U.streamOp_neg_coeff, ← sub_eq_add_neg]
      exact (hdir x hx).2)
  have hAeq : U.relaxedAffineData (p - p₀) =
      U.relaxedAffineData p - U.relaxedAffineData p₀ := by
    funext x
    simp only [relaxedAffineData,Pi.sub_apply,← Finset.sum_sub_distrib,sub_mul]
  have hpEq : hp - U.relaxedAffineData p₀ =
      U.relaxedAffineData (p - p₀) + u + ψ := by
    rw [hAeq]; dsimp [hp]; abel
  have hmEq : hm - U.relaxedAffineData p₀ =
      U.relaxedAffineData (p - p₀) + u - ψ := by
    rw [hAeq]; dsimp [hm]; abel
  have hLp' := U.cell_generator_sub_affine ν v p₀ hp hfree hLp
  have hLm' := U.cell_generator_sub_affine ν (-v) p₀ hm
    (fun x hx j => by simp only [Pi.neg_apply,neg_mul,hfree x hx j,neg_zero]) hLm
  rw [hpEq] at hLp'
  rw [hmEq] at hLm'
  have hpa : ∀ x ∈ U.interior, ∀ i, 0 < ν / 2 + v x i := by
    intro x hx i
    linarith [(abs_lt.mp (hvbound x hx i)).1]
  have hpb : ∀ x ∈ U.interior, ∀ i, 0 < ν / 2 - v x i := by
    intro x hx i
    linarith [(abs_lt.mp (hvbound x hx i)).2]
  have hbdp : ∀ x ∈ U.vertices, x ∉ U.interior → |(U.relaxedAffineData (p - p₀) + u + ψ) x| ≤ B := by
    intro x hx hx'
    simpa [U.mem_zeroBoundary.mp hu x hx', U.mem_zeroBoundary.mp hψ x hx'] using hB x hx
  have hbdm : ∀ x ∈ U.vertices, x ∉ U.interior → |(U.relaxedAffineData (p - p₀) + u - ψ) x| ≤ B := by
    intro x hx hx'
    simpa [U.mem_zeroBoundary.mp hu x hx', U.mem_zeroBoundary.mp hψ x hx'] using hB x hx
  refine ⟨u,hu,ψ,hψ,hf,hgrad,fun x hx => ?_⟩
  have hpB := U.abs_le_of_cell_generator_eq_zero i₀
    (fun y hy i => (hpa y hy i).le) (fun y hy i => (hpb y hy i).le)
    (fun y hy => hpa y hy i₀) hLp' hbdp hx
  have hmB := U.abs_le_of_cell_generator_eq_zero i₀
    (a := fun y i => ν / 2 - v y i) (b := fun y i => ν / 2 + v y i)
    (fun y hy i => (hpb y hy i).le) (fun y hy i => (hpa y hy i).le)
    (fun y hy => hpb y hy i₀)
    (by simpa only [Pi.neg_apply,← sub_eq_add_neg,sub_neg_eq_add] using hLm') hbdm hx
  change |u x| ≤ 2 * B ∧ |ψ x| ≤ B
  have hp' := abs_le.mp hpB
  have hm' := abs_le.mp hmB
  have hA := abs_le.mp (hB x hx)
  simp only [Pi.add_apply,Pi.sub_apply] at hp' hm'
  exact ⟨abs_le.mpr ⟨by linarith [hp'.1,hm'.1,hA.2],by linarith [hp'.2,hm'.2,hA.1]⟩,
    abs_le.mpr ⟨by linarith [hp'.1,hm'.2],by linarith [hp'.2,hm'.1]⟩⟩

/-- Two pointwise potential comparisons after applying the normalized cell
Poincaré inequality to the energy defects in Lemma 4.3. -/
theorem interiorRelaxed_potential_difference_bounds (i : Fin d)
    (hsize : ∀ j, 0 < U.size j) {ν : ℝ} (hν : 0 < ν)
    (κ : Site d → Fin d → Fin d → ℝ)
    {p q : Fin d → ℝ} {z zbar w : EdgePair d}
    (hz : U.IsAdmissible p 0 z) (hbar : U.IsInteriorRelaxed p zbar)
    (hmin : ∀ z', U.IsInteriorRelaxed p z' →
      U.energy (fun _ _ => ν) κ zbar ≤ U.energy (fun _ _ => ν) κ z')
    (hw : U.IsAdmissible 0 q w)
    {uZ ubar uW ψbar : Site d → ℝ}
    (huZ : uZ ∈ U.zeroBoundary) (hUbar : ubar ∈ U.zeroBoundary)
    (huW : uW ∈ U.zeroBoundary) (hψbar : ψbar ∈ U.zeroBoundary)
    (hZ : z.1 = constField p + grad uZ)
    (hZbar : zbar.1 = constField p + grad ubar)
    (hW : w.1 = grad uW)
    (hψ : grad ψbar = ν⁻¹ • U.residualHom κ zbar) :
    let D := U.energy (fun _ _ => ν) κ z + U.energy (fun _ _ => ν) κ w -
      2 * ∑ j, p j * q j
    ν * U.inner (uZ - ubar) (uZ - ubar) ≤
      (U.size i : ℝ) * (U.size i + 1) * D ∧
    ν * U.inner (uW - ψbar) (uW - ψbar) ≤
      4 * ((U.size i : ℝ) * (U.size i + 1)) * D := by
  let σ : Site d → Fin d → ℝ := fun _ _ => ν
  let D := U.energy σ κ z + U.energy σ κ w - 2 * ∑ j, p j * q j
  have hgrad : grad (uZ-ubar) = (z-zbar).1 := by
    change gradHom (uZ-ubar) = z.1-zbar.1
    rw [map_sub,gradHom_apply,gradHom_apply,hZ,hZbar]
    abel
  have hg : ν * U.edgeInner (grad (uZ-ubar)) (grad (uZ-ubar)) ≤ D := by
    have hd := U.interiorRelaxed_defect hsize (fun _ _ => hν) κ hz hbar hmin hw
    rw [U.energy_eq] at hd
    change U.edgeInner (z-zbar).1 (mulHom σ (z-zbar).1) + _ ≤ D at hd
    have hn := U.edgeInner_mulHom_self_nonneg (fun (_ : Site d) (_ : Fin d) => inv_nonneg.mpr hν.le)
      ((z-zbar).2 - U.streamOp κ (z-zbar).1)
    rw [hgrad]
    have he := U.edgeInner_mulHom_const ν (z-zbar).1 (z-zbar).1
    change U.edgeInner (z-zbar).1 (mulHom σ (z-zbar).1) = _ at he
    linarith only [hd,hn,he]
  have hgradW : grad (uW-ψbar) = w.1 - mulHom (fun _ _ => ν⁻¹) (U.residualHom κ zbar) := by
    change gradHom (uW-ψbar) = _
    rw [map_sub,gradHom_apply,gradHom_apply,← hW,hψ,mulHom_const]
  have hgW : ν * U.edgeInner (grad (uW-ψbar)) (grad (uW-ψbar)) ≤ 4 * D := by
    have h := U.interiorRelaxed_pureFlux_defect hsize (fun _ _ => hν) κ hz hbar hmin hw
    dsimp only at h
    rw [hgradW]
    rw [U.edgeInner_mulHom_const] at h
    exact h
  have hPZ := U.inner_self_le_poincare i (U.zeroBoundary.sub_mem huZ hUbar)
  have hPW := U.inner_self_le_poincare i (U.zeroBoundary.sub_mem huW hψbar)
  have hR : 0 ≤ (U.size i : ℝ) * (U.size i + 1) := by positivity
  change ν * U.inner (uZ-ubar) (uZ-ubar) ≤ _ * D ∧
    ν * U.inner (uW-ψbar) (uW-ψbar) ≤ _ * D
  constructor
  · calc
      _ ≤ ν * ((U.size i : ℝ) * (U.size i + 1) * U.edgeInner (grad (uZ-ubar)) (grad (uZ-ubar))) :=
        mul_le_mul_of_nonneg_left hPZ hν.le
      _ = ((U.size i : ℝ) * (U.size i + 1)) * (ν * U.edgeInner (grad (uZ-ubar)) (grad (uZ-ubar))) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hg hR
  · calc
      _ ≤ ν * ((U.size i : ℝ) * (U.size i + 1) * U.edgeInner (grad (uW-ψbar)) (grad (uW-ψbar))) :=
        mul_le_mul_of_nonneg_left hPW hν.le
      _ = ((U.size i : ℝ) * (U.size i + 1)) * (ν * U.edgeInner (grad (uW-ψbar)) (grad (uW-ψbar))) := by ring
      _ ≤ ((U.size i : ℝ) * (U.size i + 1)) * (4*D) := mul_le_mul_of_nonneg_left hgW hR
      _ = _ := by ring



theorem energy_ge_gradient_potential
    {ν : ℝ} (hν : 0 < ν) (κ : Site d → Fin d → Fin d → ℝ)
    {p : Fin d → ℝ} {z : EdgePair d}
    {u : Site d → ℝ} (hu : u ∈ U.zeroBoundary)
    (hf : z.1 = constField p + grad u) :
    ν * U.edgeInner (grad u) (grad u) ≤ U.energy (fun _ _ => ν) κ z := by
  have hcross : U.edgeInner (grad u) (constField p) = 0 := by
    rw [U.edgeInner_constField]
    exact Finset.sum_eq_zero fun i _ =>
      by rw [U.edgeMean_eq_zero_of_mem_potZero (U.grad_mem_potZero hu),mul_zero]
  have hnorm : U.edgeInner (grad u) (grad u) ≤ U.edgeInner z.1 z.1 := by
    rw [hf,U.edgeInner_add_left,U.edgeInner_add_right,U.edgeInner_add_right,
      U.edgeInner_comm (constField p) (grad u),hcross]
    linarith only [U.edgeInner_self_nonneg (constField p)]
  rw [U.energy_eq,U.edgeInner_mulHom_const]
  exact (mul_le_mul_of_nonneg_left hnorm hν.le).trans
    (le_add_of_nonneg_right (U.edgeInner_mulHom_self_nonneg (fun _ _ => inv_nonneg.mpr hν.le) _))

/-- The direct energy bound for the potential, used on the complementary event. -/
theorem potential_energy_bound (i : Fin d)
    {ν : ℝ} (hν : 0 < ν) (κ : Site d → Fin d → Fin d → ℝ)
    {p : Fin d → ℝ} {z : EdgePair d}
    {u : Site d → ℝ} (hu : u ∈ U.zeroBoundary)
    (hf : z.1 = constField p + grad u) :
    ν * U.inner u u ≤ (U.size i : ℝ) * (U.size i + 1) * U.energy (fun _ _ => ν) κ z := by
  calc
    _ ≤ ν * ((U.size i : ℝ) * (U.size i + 1) * U.edgeInner (grad u) (grad u)) :=
      mul_le_mul_of_nonneg_left (U.inner_self_le_poincare i hu) hν.le
    _ = ((U.size i : ℝ) * (U.size i + 1)) * (ν * U.edgeInner (grad u) (grad u)) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (U.energy_ge_gradient_potential hν κ hu hf)
      (by positivity)

/-- Combine the exact defect estimates with bounds on the relaxed potentials.
No probabilistic hypothesis is used. -/
theorem pair_potential_bound_of_relaxed (i : Fin d) (hsize : ∀ j, 0 < U.size j)
    {ν : ℝ} (hν : 0 < ν) (κ : Site d → Fin d → Fin d → ℝ)
    {p q : Fin d → ℝ} {z zbar w : EdgePair d}
    (hz : U.IsAdmissible p 0 z) (hbar : U.IsInteriorRelaxed p zbar)
    (hmin : ∀ z', U.IsInteriorRelaxed p z' →
      U.energy (fun _ _ => ν) κ zbar ≤ U.energy (fun _ _ => ν) κ z')
    (hw : U.IsAdmissible 0 q w)
    {uZ ubar uW ψbar : Site d → ℝ}
    (huZ : uZ ∈ U.zeroBoundary) (hUbar : ubar ∈ U.zeroBoundary)
    (huW : uW ∈ U.zeroBoundary) (hψbar : ψbar ∈ U.zeroBoundary)
    (hZ : z.1 = constField p + grad uZ)
    (hZbar : zbar.1 = constField p + grad ubar)
    (hW : w.1 = grad uW)
    (hψ : grad ψbar = ν⁻¹ • U.residualHom κ zbar)
    {B : ℝ} (hB : ∀ x ∈ U.vertices, |ubar x| ≤ 2*B ∧ |ψbar x| ≤ B) :
    ν * (U.inner uZ uZ + U.inner uW uW) ≤
      10 * ((U.size i : ℝ) * (U.size i + 1)) *
        (U.energy (fun _ _ => ν) κ z + U.energy (fun _ _ => ν) κ w - 2 * ∑ j, p j * q j)
        + 10 * ν * B^2 := by
  obtain ⟨h1,h2⟩ := U.interiorRelaxed_potential_difference_bounds i hsize hν κ hz hbar hmin hw
    huZ hUbar huW hψbar hZ hZbar hW hψ
  have h3 := U.inner_self_le_of_abs_le hsize (fun x hx => (hB x hx).1)
  have h4 := U.inner_self_le_of_abs_le hsize (fun x hx => (hB x hx).2)
  have h5 := U.inner_add_self_le (uZ-ubar) ubar
  rw [sub_add_cancel] at h5
  have h6 := U.inner_add_self_le (uW-ψbar) ψbar
  rw [sub_add_cancel] at h6
  have h7 := mul_le_mul_of_nonneg_left h5 hν.le
  have h8 := mul_le_mul_of_nonneg_left h6 hν.le
  have h9 := mul_le_mul_of_nonneg_left h3 hν.le
  have h10 := mul_le_mul_of_nonneg_left h4 hν.le
  nlinarith only [h1,h2,h7,h8,h9,h10]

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
