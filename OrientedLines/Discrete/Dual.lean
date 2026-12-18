module

public import OrientedLines.Discrete.BlockOperator
public import OrientedLines.Discrete.Potential

/-!
# The inverse of the coarse-grained matrix

The coarse-grained form of a cell is symmetric and positive definite on the data, so it
identifies the data with their dual and has an inverse: for every datum `P` there is exactly
one `A(U)⁻¹P` with

`A(U) (A(U)⁻¹P) · P' = P · P'` for every `P'`,

and `P · A(U)⁻¹ P'` is again a symmetric form. These are the objects the manuscript uses to
write `A_*(U) = S A(U)⁻¹ S` and the dual variational formula `(freevar)`.

## Main results

* `OrientedLines.Discrete.Box.coarseBil_coarseInv`: the defining property of `A(U)⁻¹`.
* `OrientedLines.Discrete.Box.invForm_eq_datumDot`: `P · A(U)⁻¹P' ` as a pairing.
* `OrientedLines.Discrete.Box.dualForm`: the form of `A_*(U) = S A(U)⁻¹ S`.
-/

@[expose] public section

open Finset Matrix

namespace OrientedLines.Discrete

/-- the Euclidean pairing of two data -/
def datumDot {d : ℕ} (P P' : Datum d) : ℝ := P.1 ⬝ᵥ P'.1 + P.2 ⬝ᵥ P'.2

theorem datumDot_comm {d : ℕ} (P P' : Datum d) : datumDot P P' = datumDot P' P := by
  unfold datumDot
  rw [dotProduct_comm P.1, dotProduct_comm P.2]

/-- the pairing with a datum, as a linear functional -/
def datumDotHom {d : ℕ} (P : Datum d) : Module.Dual ℝ (Datum d) where
  toFun P' := datumDot P P'
  map_add' P' P'' := by
    simp only [datumDot, Prod.fst_add, Prod.snd_add, dotProduct_add]
    ring
  map_smul' c P' := by
    simp only [datumDot, Prod.smul_fst, Prod.smul_snd, dotProduct_smul,
      smul_eq_mul, RingHom.id_apply]
    ring

@[simp] theorem datumDotHom_apply {d : ℕ} (P P' : Datum d) :
    datumDotHom P P' = datumDot P P' := rfl

/-- the pairing with a datum is linear in that datum -/
noncomputable def datumDotBil (d : ℕ) : Datum d →ₗ[ℝ] Module.Dual ℝ (Datum d) where
  toFun := datumDotHom
  map_add' P P' := LinearMap.ext fun P'' => by
    simp only [datumDotHom_apply, LinearMap.add_apply, datumDot, Prod.fst_add, Prod.snd_add,
      add_dotProduct]
    ring
  map_smul' c P := LinearMap.ext fun P' => by
    simp only [datumDotHom_apply, LinearMap.smul_apply, smul_eq_mul, datumDot,
      RingHom.id_apply, Prod.smul_fst, Prod.smul_snd, smul_dotProduct]
    ring

namespace Box

variable {d : ℕ} (U : Box d)

/-- the coarse-grained form is positive definite on the data -/
theorem coarseBil_pos (hsize : ∀ j, 0 < U.size j) (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ)
    (P : Datum d) (hP : P ≠ 0) : 0 < U.coarseBil hU hσ κ P P := by
  rw [← U.coarseForm_eq_coarseBil hU hσ κ P]
  exact U.coarseForm_pos hsize hσ κ hP

/-- **`A(U)⁻¹`**, the inverse of the coarse-grained form -/
noncomputable def coarseInv (hsize : ∀ j, 0 < U.size j) (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ) :
    Datum d →ₗ[ℝ] Datum d :=
  (Analysis.toDualEquiv (U.coarseBil_pos hsize hU hσ κ)).symm.toLinearMap.comp
    (datumDotBil d)

/-- **the defining property of `A(U)⁻¹`.** -/
theorem coarseBil_coarseInv (hsize : ∀ j, 0 < U.size j) (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ)
    (P P' : Datum d) :
    U.coarseBil hU hσ κ (U.coarseInv hsize hU hσ κ P) P' = datumDot P P' := by
  have h : Analysis.toDualEquiv (U.coarseBil_pos hsize hU hσ κ)
      ((Analysis.toDualEquiv (U.coarseBil_pos hsize hU hσ κ)).symm (datumDotHom P))
      = datumDotHom P :=
    (Analysis.toDualEquiv (U.coarseBil_pos hsize hU hσ κ)).apply_symm_apply _
  have h2 := congrFun (congrArg (fun f : Module.Dual ℝ (Datum d) => (f : Datum d → ℝ)) h) P'
  exact h2

/-- the form `P ↦ P · A(U)⁻¹ P'` -/
noncomputable def invForm (hsize : ∀ j, 0 < U.size j) (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ)
    (P P' : Datum d) : ℝ :=
  U.coarseBil hU hσ κ (U.coarseInv hsize hU hσ κ P) (U.coarseInv hsize hU hσ κ P')

theorem invForm_comm (hsize : ∀ j, 0 < U.size j) (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ)
    (P P' : Datum d) :
    U.invForm hsize hU hσ κ P P' = U.invForm hsize hU hσ κ P' P :=
  U.coarseBil_comm hU hσ κ _ _

/-- **`P · A(U)⁻¹P'`**: the inverse form is the pairing with the representative. -/
theorem invForm_eq_datumDot (hsize : ∀ j, 0 < U.size j) (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ)
    (P P' : Datum d) :
    U.invForm hsize hU hσ κ P P' = datumDot P (U.coarseInv hsize hU hσ κ P') :=
  U.coarseBil_coarseInv hsize hU hσ κ P _

/-- **the form of `A_*(U) = S A(U)⁻¹ S`** -/
noncomputable def dualForm (hsize : ∀ j, 0 < U.size j) (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ)
    (P P' : Datum d) : ℝ :=
  U.invForm hsize hU hσ κ (swapPair P) (swapPair P')

theorem dualForm_comm (hsize : ∀ j, 0 < U.size j) (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ)
    (P P' : Datum d) :
    U.dualForm hsize hU hσ κ P P' = U.dualForm hsize hU hσ κ P' P :=
  U.invForm_comm hsize hU hσ κ _ _

/-! ### The blocks of the coarse-grained matrix -/

/-- the block `𝐛(U) = (A(U))_pp` of the manuscript -/
noncomputable def bmatForm (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ) (p p' : Fin d → ℝ) : ℝ :=
  U.coarseBil hU hσ κ (p, 0) (p', 0)

/-- the block `σ_*⁻¹(U) = (A(U))_qq` of the manuscript -/
noncomputable def sinvForm (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ) (q q' : Fin d → ℝ) : ℝ :=
  U.coarseBil hU hσ κ (0, q) (0, q')

/-- the mixed block of the manuscript -/
noncomputable def mixedForm (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ) (p q : Fin d → ℝ) : ℝ :=
  U.coarseBil hU hσ κ (p, 0) (0, q)

/-- **the coarse-grained form in blocks.** -/
theorem coarseBil_eq_blocks (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ) (P P' : Datum d) :
    U.coarseBil hU hσ κ P P'
      = U.bmatForm hU hσ κ P.1 P'.1 + U.mixedForm hU hσ κ P.1 P'.2
        + U.mixedForm hU hσ κ P'.1 P.2 + U.sinvForm hU hσ κ P.2 P'.2 := by
  have hP : P = (P.1, 0) + (0, P.2) := by
    refine Prod.ext ?_ ?_ <;> simp
  have hP' : P' = (P'.1, 0) + (0, P'.2) := by
    refine Prod.ext ?_ ?_ <;> simp
  conv_lhs => rw [hP, hP']
  simp only [map_add, LinearMap.add_apply]
  unfold bmatForm mixedForm sinvForm
  rw [U.coarseBil_comm hU hσ κ ((0 : Fin d → ℝ), P.2) (P'.1, 0)]
  ring

theorem bmatForm_comm (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ) (p p' : Fin d → ℝ) :
    U.bmatForm hU hσ κ p p' = U.bmatForm hU hσ κ p' p :=
  U.coarseBil_comm hU hσ κ _ _

theorem sinvForm_comm (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ) (q q' : Fin d → ℝ) :
    U.sinvForm hU hσ κ q q' = U.sinvForm hU hσ κ q' q :=
  U.coarseBil_comm hU hσ κ _ _

/-- the blocks are positive definite -/
theorem bmatForm_pos (hsize : ∀ j, 0 < U.size j) (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ)
    {p : Fin d → ℝ} (hp : p ≠ 0) : 0 < U.bmatForm hU hσ κ p p := by
  refine U.coarseBil_pos hsize hU hσ κ (p, 0) fun h => hp ?_
  have := congrArg Prod.fst h
  simpa using this

theorem sinvForm_pos (hsize : ∀ j, 0 < U.size j) (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ)
    {q : Fin d → ℝ} (hq : q ≠ 0) : 0 < U.sinvForm hU hσ κ q q := by
  refine U.coarseBil_pos hsize hU hσ κ (0, q) fun h => hq ?_
  have := congrArg Prod.snd h
  simpa using this

/-! ### The dual variational formula -/

/-- the admissible class of the display `(freevar)`: `F = ∇f` on the cell with mean `p`,
and `∇^*γ = 0` in `U°` with mean `q` -/
def IsAdmissibleDual (p q : Fin d → ℝ) (z : EdgePair d) : Prop :=
  (∃ f : Site d → ℝ, ∀ e ∈ U.edges, z.1 e.1 e.2 = grad f e.1 e.2)
    ∧ (∀ i, U.edgeMean z.1 i = p i)
    ∧ (∀ x ∈ U.interior, U.adjDiv z.2 x = 0)
    ∧ ∀ i, U.edgeMean z.2 i = q i

/-- the dual class, through the two orthogonal complements of Section 2.3 -/
theorem isAdmissibleDual_iff (hU : 0 < U.volume) {p q : Fin d → ℝ} {z : EdgePair d} :
    U.IsAdmissibleDual p q z ↔
      (∀ j ∈ U.solZero, U.edgeInner z.1 j = 0) ∧ (∀ i, U.edgeMean z.1 i = p i)
        ∧ (∀ G ∈ U.potZero, U.edgeInner z.2 G = 0) ∧ ∀ i, U.edgeMean z.2 i = q i := by
  unfold IsAdmissibleDual
  rw [U.edgeInner_potZero_eq_zero_iff hU]
  refine and_congr ?_ Iff.rfl
  constructor
  · rintro ⟨f, hf⟩ j hj
    have hrestrict : U.edgeInner z.1 j = U.edgeInner (grad f) j := by
      unfold edgeInner
      exact congrArg (· / (U.volume : ℝ))
        (Finset.sum_congr rfl fun e he => by rw [hf e he])
    rw [hrestrict, U.edgeInner_comm]
    exact hj.2 f
  · intro h
    have hmem : (⟨U.restrictEdge z.1, U.restrictEdge_mem _⟩ : U.edgeSupported)
        ∈ Analysis.orthog U.suppBil U.solSub := by
      intro j hj
      rw [suppBil_apply]
      have hj' : (j : Site d → Fin d → ℝ) ∈ U.solZero := hj
      have hco : ((⟨U.restrictEdge z.1, U.restrictEdge_mem _⟩ : U.edgeSupported)
          : Site d → Fin d → ℝ) = U.restrictEdge z.1 := rfl
      rw [hco, U.edgeInner_restrictEdge_left]
      exact h _ hj'
    rw [U.orthog_solSub hU] at hmem
    obtain ⟨f, hf⟩ := hmem
    refine ⟨f, fun e he => ?_⟩
    have hcoe : U.restrictEdge (grad f) = U.restrictEdge z.1 :=
      congrArg (fun G : U.edgeSupported => (G : Site d → Fin d → ℝ)) hf
    have := congrFun (congrFun hcoe e.1) e.2
    rw [restrictEdge_apply, restrictEdge_apply,
      if_pos (by rw [Prod.mk.eta]; exact he), if_pos (by rw [Prod.mk.eta]; exact he)] at this
    exact this.symm

/-- **the dual variational formula `(freevar)`**: the energy has a minimiser over the dual
class, and the minimum is the quadratic form of `A_*(U) = S A(U)⁻¹ S`. -/
theorem exists_isMin_isAdmissibleDual (hsize : ∀ j, 0 < U.size j) (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ)
    (P : Datum d) :
    ∃ W : EdgePair d, U.IsAdmissibleDual P.1 P.2 W
      ∧ (∀ W' : EdgePair d, U.IsAdmissibleDual P.1 P.2 W' → U.energy σ κ W ≤ U.energy σ κ W')
      ∧ U.energy σ κ W = U.dualForm hsize hU hσ κ P P := by
  classical
  set Q : Datum d := U.coarseInv hsize hU hσ κ (swapPair P) with hQ
  set Z : EdgePair d := U.minimiser hU hσ κ Q with hZ
  set W : EdgePair d := swapPair (U.blockPair σ κ Z) with hW
  have heuler : ∀ v : U.variations, U.energyBil σ κ Z (U.varIncl v) = 0 :=
    U.energyBil_minimiser hU hσ κ Q
  -- the means of the block pair
  have hmeans : ∀ P' : Datum d,
      (∑ i, P'.1 i * U.edgeMean (U.blockPair σ κ Z).1 i)
        + ∑ i, P'.2 i * U.edgeMean (U.blockPair σ κ Z).2 i
      = datumDot (swapPair P) P' := by
    intro P'
    rw [← U.coarseBil_eq_edgeMean hU hσ κ Q P']
    exact U.coarseBil_coarseInv hsize hU hσ κ (swapPair P) P'
  have hzero : ∀ H : Fin d → ℝ, (∑ j, (0 : Fin d → ℝ) j * H j) = 0 :=
    fun H => Finset.sum_eq_zero fun j _ => by simp
  have hone : ∀ (G : Fin d → ℝ) (i : Fin d),
      (∑ j, (Pi.single i (1 : ℝ) : Fin d → ℝ) j * G j) = G i := by
    intro G i
    rw [Finset.sum_eq_single i]
    · rw [Pi.single_eq_same, one_mul]
    · exact fun j _ hj => by rw [Pi.single_eq_of_ne hj, zero_mul]
    · exact fun h' => absurd (Finset.mem_univ i) h'
  have hsingle : ∀ (G H : Fin d → ℝ) (i : Fin d),
      (∑ j, (Pi.single i (1 : ℝ) : Fin d → ℝ) j * G j)
        + ∑ j, (0 : Fin d → ℝ) j * H j = G i := by
    intro G H i
    rw [hone, hzero, add_zero]
  have hsingle' : ∀ (G H : Fin d → ℝ) (i : Fin d),
      (∑ j, (0 : Fin d → ℝ) j * G j)
        + ∑ j, (Pi.single i (1 : ℝ) : Fin d → ℝ) j * H j = H i := by
    intro G H i
    rw [hone, hzero, zero_add]
  have hmean1 : ∀ i, U.edgeMean (U.blockPair σ κ Z).1 i = P.2 i := by
    intro i
    have h := hmeans (Pi.single i 1, 0)
    rw [hsingle _ _ i] at h
    rw [h]
    show (swapPair P).1 ⬝ᵥ (Pi.single i (1 : ℝ)) + (swapPair P).2 ⬝ᵥ (0 : Fin d → ℝ) = P.2 i
    rw [dotProduct_single, dotProduct_zero, add_zero, mul_one]
    rfl
  have hmean2 : ∀ i, U.edgeMean (U.blockPair σ κ Z).2 i = P.1 i := by
    intro i
    have h := hmeans (0, Pi.single i 1)
    rw [hsingle' _ _ i] at h
    rw [h]
    show (swapPair P).1 ⬝ᵥ (0 : Fin d → ℝ) + (swapPair P).2 ⬝ᵥ (Pi.single i (1 : ℝ)) = P.1 i
    rw [dotProduct_single, dotProduct_zero, zero_add, mul_one]
    rfl
  -- the orthogonality conditions
  have horth := U.edgeInner_blockPair_eq_zero hU hσ κ Q
  have hadm : U.IsAdmissibleDual P.1 P.2 W := by
    refine (U.isAdmissibleDual_iff hU).2 ⟨?_, ?_, ?_, ?_⟩
    · exact fun j hj => horth.2 j hj
    · exact hmean2
    · exact fun G hG => horth.1 G hG
    · exact hmean1
  -- the value
  have hAW : U.blockPair σ κ W = swapPair Z := U.blockPair_swap_blockPair hσ κ Z
  have hvalue : U.energy σ κ W = U.dualForm hsize hU hσ κ P P := by
    have h1 : U.energy σ κ W = U.pairDot (U.blockPair σ κ W) W := U.energyBil_eq_pairDot σ κ W W
    rw [h1, hAW, hW, U.pairDot_swap, swapPair_swapPair, U.pairDot_comm,
      ← U.energyBil_eq_pairDot]
    show U.energy σ κ Z = U.dualForm hsize hU hσ κ P P
    rw [← U.coarseForm_eq_of_isMin (fun x i => (hσ x i).le)
      (U.isAdmissible_minimiser hU hσ κ Q)
      (fun z' hz' => U.energy_minimiser_le hU hσ κ Q hz'),
      U.coarseForm_eq_coarseBil hU hσ κ Q]
    rfl
  refine ⟨W, hadm, fun W' hW' => ?_, hvalue⟩
  -- minimality
  set V : EdgePair d := W' - W with hV
  have hVorth1 : ∀ j ∈ U.solZero, U.edgeInner V.1 j = 0 := by
    intro j hj
    have h1 := ((U.isAdmissibleDual_iff hU).1 hW').1 j hj
    have h2 := ((U.isAdmissibleDual_iff hU).1 hadm).1 j hj
    have : (V.1 : Site d → Fin d → ℝ) = W'.1 - W.1 := rfl
    rw [this, U.edgeInner_sub_left, h1, h2, sub_zero]
  have hVorth2 : ∀ G ∈ U.potZero, U.edgeInner V.2 G = 0 := by
    intro G hG
    have h1 := ((U.isAdmissibleDual_iff hU).1 hW').2.2.1 G hG
    have h2 := ((U.isAdmissibleDual_iff hU).1 hadm).2.2.1 G hG
    have : (V.2 : Site d → Fin d → ℝ) = W'.2 - W.2 := rfl
    rw [this, U.edgeInner_sub_left, h1, h2, sub_zero]
  have hVmean1 : ∀ i, U.edgeMean V.1 i = 0 := by
    intro i
    have h1 := ((U.isAdmissibleDual_iff hU).1 hW').2.1 i
    have h2 := ((U.isAdmissibleDual_iff hU).1 hadm).2.1 i
    have hv : (V.1 : Site d → Fin d → ℝ) = W'.1 - W.1 := rfl
    rw [hv, U.edgeMean_sub, h1, h2, sub_self]
  have hVmean2 : ∀ i, U.edgeMean V.2 i = 0 := by
    intro i
    have h1 := ((U.isAdmissibleDual_iff hU).1 hW').2.2.2 i
    have h2 := ((U.isAdmissibleDual_iff hU).1 hadm).2.2.2 i
    have hv : (V.2 : Site d → Fin d → ℝ) = W'.2 - W.2 := rfl
    rw [hv, U.edgeMean_sub, h1, h2, sub_self]
  -- the cross term vanishes
  have hcross : U.energyBil σ κ W V = 0 := by
    rw [U.energyBil_eq_pairDot, hAW, U.pairDot_swap]
    obtain ⟨w, hw⟩ := U.isAdmissible_iff.1 (U.isAdmissible_minimiser hU hσ κ Q)
    rw [hZ, hw, U.pairDot_add_left]
    have hdatum : U.pairDot ((constField Q.1, constField Q.2) : EdgePair d)
        (swapPair V) = 0 := by
      unfold pairDot
      have s1 : (swapPair V).1 = V.2 := rfl
      have s2 : (swapPair V).2 = V.1 := rfl
      rw [s1, s2, U.edgeInner_comm (constField Q.1), U.edgeInner_comm (constField Q.2),
        U.edgeInner_constField, U.edgeInner_constField]
      rw [Finset.sum_eq_zero fun i _ => by rw [hVmean2 i, mul_zero],
        Finset.sum_eq_zero fun i _ => by rw [hVmean1 i, mul_zero]]
      ring
    have hvar : U.pairDot (U.varIncl w) (swapPair V) = 0 := by
      unfold pairDot
      have e1 : (U.varIncl w).1 = (w.1 : Site d → Fin d → ℝ) := rfl
      have e2 : (U.varIncl w).2 = (w.2 : Site d → Fin d → ℝ) := rfl
      have s1 : (swapPair V).1 = V.2 := rfl
      have s2 : (swapPair V).2 = V.1 := rfl
      rw [e1, e2, s1, s2, U.edgeInner_comm (w.1 : Site d → Fin d → ℝ),
        U.edgeInner_comm (w.2 : Site d → Fin d → ℝ), hVorth2 _ w.1.2, hVorth1 _ w.2.2]
      ring
    rw [hdatum, hvar, add_zero]
  -- expand
  have hW'eq : W' = W + V := by rw [hV]; abel
  have hexp : U.energy σ κ W' = U.energy σ κ W + 2 * U.energyBil σ κ W V
      + U.energyBil σ κ V V := by
    unfold energy
    rw [hW'eq]
    simp only [map_add, LinearMap.add_apply]
    rw [U.energyBil_comm σ κ V W]
    ring
  rw [hexp, hcross]
  have hnn : 0 ≤ U.energyBil σ κ V V := by
    have := U.energy_nonneg (fun x i => (hσ x i).le) κ V
    rwa [energy] at this
  linarith

/-- a constant edge field is the gradient of a linear function -/
theorem grad_linear (p : Fin d → ℝ) :
    grad (fun x : Site d => ∑ i, p i * (x i : ℝ)) = constField p := by
  funext x j
  unfold grad constField
  rw [← Finset.sum_sub_distrib, Finset.sum_eq_single j]
  · simp only [Pi.add_apply, unit_self]
    push_cast
    ring
  · intro i _ hij
    simp only [Pi.add_apply, unit_of_ne hij]
    push_cast
    ring
  · exact fun h => absurd (Finset.mem_univ j) h

/-- a constant edge field is divergence free in the interior -/
theorem adjDiv_constField (q : Fin d → ℝ) {x : Site d} (hx : x ∈ U.interior) :
    U.adjDiv (constField q) x = 0 := by
  rw [U.adjDiv_interior hx]
  exact Finset.sum_eq_zero fun i _ => by unfold constField; ring

/-- **the display `(dual)`**: `A_*(U) ≤ A(U)`, because every admissible pair of `(energy)`
is admissible in `(freevar)` with the same means. -/
theorem dualForm_le_coarseForm (hsize : ∀ j, 0 < U.size j) (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ)
    (P : Datum d) :
    U.dualForm hsize hU hσ κ P P ≤ U.coarseForm σ κ P.1 P.2 := by
  obtain ⟨W, _, hmin, hvalue⟩ := U.exists_isMin_isAdmissibleDual hsize hU hσ κ P
  set Z : EdgePair d := U.minimiser hU hσ κ P with hZ
  have hadm : U.IsAdmissible P.1 P.2 Z := U.isAdmissible_minimiser hU hσ κ P
  -- the minimiser of `(energy)` is admissible for `(freevar)`
  obtain ⟨u, hu, hgu⟩ := hadm.1
  have hZ1 : Z.1 = constField P.1 + grad u := by
    rw [gradHom_apply] at hgu
    funext x j
    simp only [hgu, Pi.sub_apply, Pi.add_apply]
    ring
  have hdual : U.IsAdmissibleDual P.1 P.2 Z := by
    refine ⟨⟨fun x => (∑ i, P.1 i * (x i : ℝ)) + u x, fun e _ => ?_⟩, ?_, ?_, ?_⟩
    · have hfun : (fun x : Site d => (∑ i, P.1 i * (x i : ℝ)) + u x)
          = (fun x : Site d => ∑ i, P.1 i * (x i : ℝ)) + u := rfl
      have hg : grad (fun x : Site d => (∑ i, P.1 i * (x i : ℝ)) + u x)
          = constField P.1 + grad u := by
        rw [hfun, grad_add, grad_linear]
      rw [hg, ← hZ1]
    · exact fun i => (U.edgeMean_of_isAdmissible hsize hadm i).1
    · intro x hx
      have hZ2 : Z.2 = constField P.2 + (Z.2 - constField P.2) := by
        funext y j
        simp only [Pi.sub_apply, Pi.add_apply]
        ring
      have hj : Z.2 - constField P.2 ∈ U.solZero := hadm.2
      have hdiv := ((U.mem_solZero_iff_adjDiv hU).1 hj).2 x (U.interior_subset_vertices hx)
      have hadd : U.adjDiv Z.2 x
          = U.adjDiv (constField P.2) x + U.adjDiv (Z.2 - constField P.2) x := by
        conv_lhs => rw [hZ2]
        exact U.adjDiv_add _ _ x
      rw [hadd, U.adjDiv_constField P.2 hx, hdiv, add_zero]
    · exact fun i => (U.edgeMean_of_isAdmissible hsize hadm i).2
  rw [← hvalue, U.coarseForm_eq_of_isMin (fun x i => (hσ x i).le) hadm
    (fun z' hz' => U.energy_minimiser_le hU hσ κ P hz')]
  exact hmin Z hdual

theorem datumDot_nonneg {d : ℕ} (P : Datum d) : 0 ≤ datumDot P P := by
  unfold datumDot dotProduct
  have h1 : (0:ℝ) ≤ ∑ i, P.1 i * P.1 i :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  have h2 : (0:ℝ) ≤ ∑ i, P.2 i * P.2 i :=
    Finset.sum_nonneg fun i _ => mul_self_nonneg _
  linarith

theorem datumDot_swapPair {d : ℕ} (P : Datum d) :
    datumDot (swapPair P) (swapPair P) = datumDot P P := by
  unfold datumDot swapPair
  ring

/-- **the lower bound of `(matlower)` with `B = I`**: if the coarse-grained form is at most
`c` times the Euclidean one, then it is at least `c⁻¹` times it. The manuscript derives this
from the order-reversing property of matrix inversion together with `(dual)`; here it comes
from `(dual)` and the Cauchy–Schwarz inequality for the coarse-grained form. -/
theorem mul_datumDot_le_coarseForm (hsize : ∀ j, 0 < U.size j) (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ)
    {c : ℝ} (hc : 0 < c)
    (hle : ∀ P : Datum d, U.coarseForm σ κ P.1 P.2 ≤ c * datumDot P P) (P : Datum d) :
    c⁻¹ * datumDot P P ≤ U.coarseForm σ κ P.1 P.2 := by
  classical
  have hposall : ∀ w : Datum d, 0 ≤ U.coarseBil hU hσ κ w w := by
    intro w
    by_cases hw : w = 0
    · subst hw
      simp
    · exact (U.coarseBil_pos hsize hU hσ κ w hw).le
  set S := swapPair P with hS
  set Q := U.coarseInv hsize hU hσ κ S with hQ
  have hrep : ∀ P' : Datum d, U.coarseBil hU hσ κ Q P' = datumDot S P' :=
    fun P' => U.coarseBil_coarseInv hsize hU hσ κ S P'
  have hcs := Analysis.sq_apply_le (U.coarseBil_comm hU hσ κ) hposall Q S
  rw [hrep S] at hcs
  have hSle : U.coarseBil hU hσ κ S S ≤ c * datumDot S S := by
    rw [← U.coarseForm_eq_coarseBil hU hσ κ S]
    exact hle S
  have hinv : U.invForm hsize hU hσ κ S S = U.coarseBil hU hσ κ Q Q := rfl
  have hdual : U.dualForm hsize hU hσ κ P P = U.coarseBil hU hσ κ Q Q := hinv
  have hdle : U.dualForm hsize hU hσ κ P P ≤ U.coarseForm σ κ P.1 P.2 :=
    U.dualForm_le_coarseForm hsize hU hσ κ P
  have hSS : datumDot S S = datumDot P P := datumDot_swapPair P
  rcases eq_or_lt_of_le (datumDot_nonneg P) with h0 | hposP
  · rw [← h0, mul_zero]
    exact U.coarseForm_nonneg (fun x i => (hσ x i).le) κ P.1 P.2
  · have hSSpos : 0 < datumDot S S := by rw [hSS]; exact hposP
    have hstep : datumDot S S ^ 2 ≤ U.coarseBil hU hσ κ Q Q * (c * datumDot S S) :=
      le_trans hcs (mul_le_mul_of_nonneg_left hSle (hposall Q))
    have hdiv : datumDot S S ≤ c * U.coarseBil hU hσ κ Q Q := by
      nlinarith [hstep, hSSpos]
    have hfinal : c⁻¹ * datumDot P P ≤ U.coarseBil hU hσ κ Q Q := by
      rw [← hSS]
      have := mul_le_mul_of_nonneg_left hdiv (inv_nonneg.2 hc.le)
      rwa [inv_mul_cancel_left₀ hc.ne'] at this
    rw [← hdual] at hfinal
    exact le_trans hfinal hdle

theorem coarseInv_eq_euler (hsize : ∀ j, 0 < U.size j) (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ)
    (P : Datum d) :
    U.coarseInv hsize hU hσ κ P
      = Analysis.euler (U.coarseBil_pos hsize hU hσ κ) (-(datumDotHom P)) := by
  rw [Analysis.euler, coarseInv]
  simp only [LinearMap.neg_apply, map_neg, neg_neg, LinearMap.coe_comp, Function.comp_apply,
    LinearEquiv.coe_coe]
  rfl

/-- the Legendre upper bound: every datum gives a lower bound for the dual form -/
theorem le_invForm (hsize : ∀ j, 0 < U.size j) (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ)
    (P R : Datum d) :
    2 * datumDot P R - U.coarseBil hU hσ κ R R ≤ U.invForm hsize hU hσ κ P P := by
  have hstep : U.invForm hsize hU hσ κ P P
      = datumDotHom P (U.coarseInv hsize hU hσ κ P) := by
    rw [invForm, U.coarseBil_coarseInv hsize hU hσ κ P (U.coarseInv hsize hU hσ κ P)]
    rfl
  rw [hstep, U.coarseInv_eq_euler hsize hU hσ κ P]
  exact Analysis.le_apply_euler (U.coarseBil_comm hU hσ κ)
    (U.coarseBil_pos hsize hU hσ κ) (datumDotHom P) R

/-- **the dual form is a supremum**: the Legendre transform writes the inverse of the
coarse-grained form as a supremum of affine-quadratic functions of a datum. -/
theorem invForm_eq_iSup (hsize : ∀ j, 0 < U.size j) (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ)
    (P : Datum d) :
    U.invForm hsize hU hσ κ P P
      = ⨆ R : Datum d, (2 * datumDot P R - U.coarseBil hU hσ κ R R) := by
  have hstep : U.invForm hsize hU hσ κ P P
      = datumDotHom P (U.coarseInv hsize hU hσ κ P) := by
    rw [invForm, U.coarseBil_coarseInv hsize hU hσ κ P (U.coarseInv hsize hU hσ κ P)]
    rfl
  rw [hstep, U.coarseInv_eq_euler hsize hU hσ κ P,
    Analysis.apply_euler_eq_iSup (U.coarseBil_comm hU hσ κ) (U.coarseBil_pos hsize hU hσ κ)
      (datumDotHom P)]
  rfl

end Box

end OrientedLines.Discrete
