module

public import OrientedLines.Discrete.PotentialResponse
public import OrientedLines.Discrete.PotentialMoments
public import OrientedLines.Discrete.CubeSobolev
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

/-! # The mean-zero second minimizing potential

Recover the potential from its residual gradient by the finite-dimensional
inverse gradient on the mean-zero subspace. In particular the normalized
potential and its finite maximum are measurable.
-/

@[expose] public section

open Finset MeasureTheory
namespace OrientedLines.Discrete.Box

variable {d : ℕ} (U : Box d)

noncomputable def secondMinimisingPotential (hU : 0 < U.volume) {ν : ℝ} (hν : 0 < ν)
    (κ : Site d → Fin d → Fin d → ℝ) (P : Datum d) : Site d → ℝ :=
  U.weightedVertexExtend (U.recoverMeanZero (U.weightedEdgeRestrict
    (U.residual (fun _ _ => ν) κ (U.minimiser hU (fun _ _ => hν) κ P))))

theorem secondMinimisingPotential_spec (hsize : ∀ i, 0 < U.size i) (hU : 0 < U.volume)
    {ν : ℝ} (hν : 0 < ν) (κ : Site d → Fin d → Fin d → ℝ) (P : Datum d) :
    let ψ := U.secondMinimisingPotential hU hν κ P
    (∀ e ∈ U.edges, grad ψ e.1 e.2 = U.residual (fun _ _ => ν) κ
      (U.minimiser hU (fun _ _ => hν) κ P) e.1 e.2) ∧ U.inner ψ (fun _ => 1) = 0 := by
  obtain ⟨ψ,hgrad,hmean⟩ := U.exists_minimiser_secondPotential hsize hU (fun _ _ => hν) κ P
  let R : ℝ := 1 + ∑ i, (U.size i : ℝ)
  have hR : 1 ≤ R := by dsimp [R]; have h := Finset.sum_nonneg (fun i (_ : i ∈ univ) => Nat.cast_nonneg (α := ℝ) (U.size i)); linarith
  have hs (i : Fin d) : (U.size i:ℝ) ≤ R := by
    have hh := Finset.single_le_sum (f := fun i => (U.size i:ℝ)) (fun i _ => Nat.cast_nonneg (U.size i)) (Finset.mem_univ i)
    dsimp [R]; linarith only [hh]
  have he : U.weightedEdgeRestrict (U.residual (fun _ _ => ν) κ
      (U.minimiser hU (fun _ _ => hν) κ P)) = U.weightedEdgeRestrict (grad ψ) := by
    ext e
    rw [weightedEdgeRestrict_apply,weightedEdgeRestrict_apply,hgrad e.val e.property]
  have hψ (x : Site d) (hx : x ∈ U.vertices) :
      U.secondMinimisingPotential hU hν κ P x = ψ x := by
    rw [secondMinimisingPotential, he, U.recoverMeanZero_grad hsize hmean hR hs,
      U.weightedVertexExtend_weightedVertexRestrict hU _ _ hx]
  refine ⟨?_,?_⟩
  · intro e he
    obtain ⟨hx,hy⟩ := U.mem_edges.mp he
    unfold grad
    rw [hψ _ hx,hψ _ hy]
    exact hgrad e he
  · rw [inner,← hmean,inner]
    congr 1
    exact Finset.sum_congr rfl fun x hx => by rw [hψ x hx]

theorem measurable_secondMinimisingPotential_apply {Ω : Type*} [MeasurableSpace Ω]
    (hU : 0 < U.volume) {ν : ℝ} (hν : 0 < ν)
    {κ : Ω → Site d → Fin d → Fin d → ℝ} (hκ : ∀ x i j, Measurable fun ω => κ ω x i j)
    (P : Datum d) (x : Site d) :
    Measurable fun ω => U.secondMinimisingPotential hU hν (κ ω) P x := by
  let L : U.EdgeSpace →ₗ[ℝ] ℝ := (LinearMap.proj x).comp
    (U.weightedVertexExtend.comp U.recoverMeanZero.toLinearMap)
  have hm : Measurable (fun ω => U.weightedEdgeRestrict (U.residual (fun _ _ => ν) (κ ω)
    (U.minimiser hU (fun _ _ => hν) (κ ω) P))) := by
    change Measurable (fun ω => WithLp.toLp 2 (fun e : ↥U.edges => U.edgeScale e *
      U.residual (fun _ _ => ν) (κ ω) (U.minimiser hU (fun _ _ => hν) (κ ω) P) e.val.1 e.val.2))
    exact (WithLp.measurable_toLp _ _).comp (measurable_pi_lambda _ fun e =>
      measurable_const.mul (U.measurable_minimiser_residual_apply hU hν hκ P e.val.1 e.val.2))
  exact L.continuous_of_finiteDimensional.measurable.comp hm

/-- The sum of the gradient energies of the two potentials is at most the minimizing energy
at rate one. -/
theorem corrector_grad_energy (i : Fin d) (hsize : ∀ j, 0 < U.size j) (hU : 0 < U.volume)
    (κ : Site d → Fin d → Fin d → ℝ) (p q : Fin d → ℝ) :
    let u : Site d → ℝ := U.minimisingPotential hU (fun _ _ => zero_lt_one) κ (p,q)
    let ψ := U.secondMinimisingPotential hU zero_lt_one κ (p,q)
    U.edgeInner (grad u) (grad u) + U.edgeInner (grad ψ) (grad ψ) ≤
      U.coarseForm (fun _ _ => 1) κ p q := by
  dsimp only
  let z := U.minimiser hU (fun _ _ => zero_lt_one) κ (p,q)
  let u : Site d → ℝ := U.minimisingPotential hU (fun _ _ => zero_lt_one) κ (p,q)
  let ψ := U.secondMinimisingPotential hU zero_lt_one κ (p,q)
  have hF : z.1 = constField p + grad u := U.minimiser_fst_eq_potential i hU _ κ (p,q)
  have hψ := (U.secondMinimisingPotential_spec hsize hU zero_lt_one κ (p,q)).1
  have hres : U.residual (fun _ _ => 1) κ z = z.2 - U.streamOp κ z.1 := by
    funext x i
    simp [residual,mulHom_apply]
  have hψ' : ∀ e ∈ U.edges, grad ψ e.1 e.2 = (z.2 - U.streamOp κ z.1) e.1 e.2 := by
    intro e he
    have hh := hψ e he
    change _ = U.residual (fun _ _ => 1) κ z e.1 e.2 at hh
    rwa [hres] at hh
  have hE := U.coarseForm_eq_of_isMin (fun _ _ => zero_le_one)
    (U.isAdmissible_minimiser hU (fun _ _ => zero_lt_one) κ (p,q))
    (fun z' hz' => U.energy_minimiser_le hU (fun _ _ => zero_lt_one) κ (p,q) hz')
  change U.coarseForm (fun _ _ => 1) κ p q = U.energy (fun _ _ => 1) κ z at hE
  have hmul (F : Site d → Fin d → ℝ) : mulHom (fun _ _ => 1) F = F := by
    funext x j; simp [mulHom_apply]
  rw [energy_eq,hmul,show (fun (_ : Site d) (_ : Fin d) => (1:ℝ)⁻¹) = fun _ _ => 1 by simp,hmul] at hE
  have hp : U.edgeInner (constField p) (grad u) = 0 :=
    U.edgeInner_grad_eq_zero_of_const_along (fun _ _ _ => rfl)
      (U.minimisingPotential hU (fun _ _ => zero_lt_one) κ (p,q)).property
  rw [← U.edgeInner_congr_left hψ', ← U.edgeInner_congr_right hψ', hF,
    U.edgeInner_add_left,U.edgeInner_add_right,U.edgeInner_add_right,hp,U.edgeInner_comm (grad u),
    hp] at hE
  change U.edgeInner (grad u) (grad u) + U.edgeInner (grad ψ) (grad ψ) ≤ _
  linarith only [hE,U.edgeInner_self_nonneg (constField p)]

/-- Uniform squared (L^2) bound for the two potentials on a cube. -/
theorem corrector_potential_energy (U : Box 3) (R : ℕ) (hR : 0 < R)
    (hs : ∀ i, U.size i = R) (hU : 0 < U.volume)
    (κ : Site 3 → Fin 3 → Fin 3 → ℝ) (p q : Fin 3 → ℝ) :
    let u : Site 3 → ℝ := U.minimisingPotential hU (fun _ _ => zero_lt_one) κ (p,q)
    let ψ := U.secondMinimisingPotential hU zero_lt_one κ (p,q)
    U.inner u u + U.inner ψ ψ ≤ 36 * (R:ℝ)^2 * U.coarseForm (fun _ _ => 1) κ p q := by
  dsimp only
  have hsize (i : Fin 3) : 0 < U.size i := by rw [hs]; exact hR
  let u : Site 3 → ℝ := U.minimisingPotential hU (fun _ _ => zero_lt_one) κ (p,q)
  let ψ := U.secondMinimisingPotential hU zero_lt_one κ (p,q)
  have h1 := U.inner_self_le_poincare 0 (U.minimisingPotential hU (fun _ _ => zero_lt_one) κ (p,q)).property
  change U.inner u u ≤ (U.size 0 : ℝ) * (U.size 0 + 1) * U.edgeInner (grad u) (grad u) at h1
  rw [hs] at h1
  have hR1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  have h2 := U.inner_self_le_meanZero_poincare hsize ψ
    (U.secondMinimisingPotential_spec hsize hU zero_lt_one κ (p,q)).2 hR1 (fun i => by rw [hs])
  have h3 := U.corrector_grad_energy 0 hsize hU κ p q
  change U.inner u u + U.inner ψ ψ ≤ _
  have h4 : (R:ℝ) * (R+1) ≤ 36 * (R:ℝ)^2 := by
    nlinarith only [mul_nonneg (show 0≤(R:ℝ)-1 by linarith) (Nat.cast_nonneg (α:=ℝ) R), hR1]
  have h5 := mul_le_mul_of_nonneg_right h4 (U.edgeInner_self_nonneg (grad u))
  have h6 := mul_le_mul_of_nonneg_left h3 (show 0≤36 * (R:ℝ)^2 by positivity)
  norm_num at h2
  linarith only [h1,h2,h5,h6]

end OrientedLines.Discrete.Box
