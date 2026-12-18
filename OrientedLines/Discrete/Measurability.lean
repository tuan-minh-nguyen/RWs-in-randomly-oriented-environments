module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import OrientedLines.Discrete.Dual

/-!
# The coarse-grained form as a function of the environment

Sections 2.4 and 3 of the manuscript take expectations of the coarse-grained matrices of a
random environment, so those matrices must be random variables. The plaquette coefficients
enter the energy linearly, through an explicit finite sum, so the energy of a fixed pair of
edge fields is measurable in the environment. The infimum over the admissible pairs is then
measurable too, because the admissible pairs form a finite-dimensional affine space on which
the energy is continuous, so the infimum is attained along a countable dense family.

## Main results

* `OrientedLines.Discrete.Box.measurable_energy`: the energy of a fixed pair.
* `OrientedLines.Discrete.Box.energyValues_eq_range`: the energies of the admissible pairs
  are the values of the energy on the variations.
* `OrientedLines.Discrete.Box.measurable_coarseForm`: the coarse-grained quadratic form is
  measurable in the plaquette coefficients.
* `OrientedLines.Discrete.Box.coarseForm_le_constTrial`: the constant trial of the
  manuscript, which bounds it above by an explicit expression in the coefficients.
* `OrientedLines.Discrete.Box.integrable_coarseForm`: it is integrable as soon as the
  plaquette coefficients are square integrable, which is the first step of Proposition 2.2.
* `OrientedLines.Discrete.Box.sinvForm_le`: the manuscript's `q · σ_*⁻¹(U) q ≤ ν⁻¹ |q|²`,
  the constant trial at a pure flux datum.
* `OrientedLines.Discrete.Box.meanCoarseBil`: the expected coarse-grained matrix
  `𝐄 𝐀(U)`, a symmetric positive semidefinite bilinear form on the data.
* `OrientedLines.Discrete.Box.measurable_invForm`: the inverse of the coarse-grained form is
  measurable too, by the Legendre transform.
* `OrientedLines.Discrete.Box.integral_dualForm_le`: the expectation of `(dual)`, the
  manuscript's `𝐄 S 𝐀(U)⁻¹ S ≤ 𝐄 𝐀(U)`.
* `OrientedLines.Discrete.Box.legendre_mean_le_integral_invForm`: Jensen's inequality for
  matrix inversion, `(𝐄 𝐀)⁻¹ ≤ 𝐄 𝐀⁻¹`, proved from the Legendre transform rather than from
  operator convexity.
* `OrientedLines.Discrete.Box.legendre_mean_le_meanCoarseBil`: the two together, which give
  the expected matrix the duality property `𝐄 𝐀 ≥ S (𝐄 𝐀)⁻¹ S` that `(matlower)` consumes.
* `OrientedLines.Discrete.Box.mul_datumDot_le_meanCoarseBil`: the case `B = I` of
  `(matlower)` for the expected matrix, `𝐄 𝐀 ≤ c I` implies `𝐄 𝐀 ≥ c⁻¹ I`.
* `OrientedLines.Discrete.Box.measurable_invForm`: the inverse of the coarse-grained form is
  measurable too, by the Legendre transform.
* `OrientedLines.Discrete.Box.integral_dualForm_le`: the expectation of `(dual)`, the
  manuscript's `𝐄 S 𝐀(U)⁻¹ S ≤ 𝐄 𝐀(U)`.
* `OrientedLines.Discrete.Box.legendre_mean_le_integral_invForm`: Jensen's inequality for
  matrix inversion, `(𝐄 𝐀)⁻¹ ≤ 𝐄 𝐀⁻¹`, proved from the Legendre transform rather than from
  operator convexity.
* `OrientedLines.Discrete.Box.legendre_mean_le_meanCoarseBil`: the two together, which give
  the expected matrix the duality property `𝐄 𝐀 ≥ S (𝐄 𝐀)⁻¹ S` that `(matlower)` consumes.
* `OrientedLines.Discrete.Box.mul_datumDot_le_meanCoarseBil`: the case `B = I` of
  `(matlower)` for the expected matrix, `𝐄 𝐀 ≤ c I` implies `𝐄 𝐀 ≥ c⁻¹ I`.
-/

@[expose] public section

open Finset MeasureTheory

namespace OrientedLines.Discrete

namespace Box

variable {d : ℕ} (U : Box d) {Ω : Type*} [MeasurableSpace Ω]

/-- the numerator of the stream operator is measurable in the coefficients -/
theorem measurable_streamNum {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκ : ∀ x i j, Measurable fun ω => κ ω x i j) (Q : Site d → Fin d → ℝ)
    (e : Site d × Fin d) :
    Measurable fun ω => U.streamNum (κ ω) Q e := by
  unfold streamNum
  refine Finset.measurable_sum _ fun p _ => ?_
  exact (measurable_const.mul (hκ p.1 p.2.1 p.2.2)).mul measurable_const

/-- **the stream operator is measurable in the plaquette coefficients.** -/
theorem measurable_streamOp {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκ : ∀ x i j, Measurable fun ω => κ ω x i j) (Q : Site d → Fin d → ℝ)
    (x : Site d) (i : Fin d) :
    Measurable fun ω => U.streamOp (κ ω) Q x i :=
  (U.measurable_streamNum hκ Q (x, i)).div_const _

/-- the weighted edge inner product of two measurable families of edge fields -/
theorem measurable_edgeInner {F G : Ω → Site d → Fin d → ℝ}
    (hF : ∀ x i, Measurable fun ω => F ω x i) (hG : ∀ x i, Measurable fun ω => G ω x i) :
    Measurable fun ω => U.edgeInner (F ω) (G ω) := by
  unfold edgeInner
  refine Measurable.div_const (Finset.measurable_sum _ fun e _ => ?_) _
  exact (measurable_const.mul (hF e.1 e.2)).mul (hG e.1 e.2)

/-- **the energy of a fixed pair is measurable in the plaquette coefficients.** -/
theorem measurable_energy (σ : Site d → Fin d → ℝ)
    {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκ : ∀ x i j, Measurable fun ω => κ ω x i j) (z : EdgePair d) :
    Measurable fun ω => U.energy σ (κ ω) z := by
  have heq : (fun ω => U.energy σ (κ ω) z)
      = fun ω => U.edgeInner z.1 (mulHom σ z.1)
        + U.edgeInner (z.2 - U.streamOp (κ ω) z.1)
            (mulHom (fun x i => (σ x i)⁻¹) (z.2 - U.streamOp (κ ω) z.1)) :=
    funext fun ω => U.energy_eq σ (κ ω) z
  rw [heq]
  refine measurable_const.add ?_
  refine U.measurable_edgeInner (fun x i => ?_) (fun x i => ?_)
  · exact measurable_const.sub (U.measurable_streamOp hκ z.1 x i)
  · exact measurable_const.mul (measurable_const.sub (U.measurable_streamOp hκ z.1 x i))

/-! ### The admissible pairs as an affine family -/

/-- the energy of the admissible pair of a variation -/
noncomputable def affineEnergy (σ : Site d → Fin d → ℝ) (κ : Site d → Fin d → Fin d → ℝ)
    (P : Datum d) (w : U.variations) : ℝ :=
  U.energy σ κ (datumHom P + U.varIncl w)

theorem energyValues_eq_range (σ : Site d → Fin d → ℝ) (κ : Site d → Fin d → Fin d → ℝ)
    (P : Datum d) :
    U.energyValues σ κ P.1 P.2 = Set.range (U.affineEnergy σ κ P) := by
  ext r
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨w, rfl⟩ := U.isAdmissible_iff.1 hz
    exact ⟨w, rfl⟩
  · rintro ⟨w, rfl⟩
    exact ⟨datumHom P + U.varIncl w, U.isAdmissible_iff.2 ⟨w, rfl⟩, rfl⟩

theorem coarseForm_eq_iInf (σ : Site d → Fin d → ℝ) (κ : Site d → Fin d → Fin d → ℝ)
    (P : Datum d) :
    U.coarseForm σ κ P.1 P.2 = ⨅ w : U.variations, U.affineEnergy σ κ P w := by
  rw [coarseForm, minEnergy, U.energyValues_eq_range σ κ P, sInf_range]

/-! ### The energy as a polynomial in the coordinates of a variation -/

theorem energy_add (σ : Site d → Fin d → ℝ) (κ : Site d → Fin d → Fin d → ℝ)
    (z y : EdgePair d) :
    U.energy σ κ (z + y)
      = U.energy σ κ z + 2 * U.energyBil σ κ z y + U.energy σ κ y := by
  unfold energy
  simp only [map_add, LinearMap.add_apply]
  rw [U.energyBil_comm σ κ y z]
  ring

variable {n : ℕ}

theorem affineEnergy_basis (σ : Site d → Fin d → ℝ) (κ : Site d → Fin d → Fin d → ℝ)
    (P : Datum d) (b : Module.Basis (Fin n) ℝ U.variations) (c : Fin n → ℝ) :
    U.affineEnergy σ κ P (b.equivFun.symm c)
      = U.energy σ κ (datumHom P)
        + 2 * ∑ i, c i * U.energyBil σ κ (datumHom P) (U.varIncl (b i))
        + ∑ i, ∑ j, c i * c j
            * U.energyBil σ κ (U.varIncl (b i)) (U.varIncl (b j)) := by
  have hsum : U.varIncl (b.equivFun.symm c) = ∑ i, c i • U.varIncl (b i) := by
    rw [b.equivFun_symm_apply, map_sum]
    exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have hlin : ∀ z₀ : EdgePair d,
      U.energyBil σ κ z₀ (∑ i, c i • U.varIncl (b i))
        = ∑ i, c i * U.energyBil σ κ z₀ (U.varIncl (b i)) := by
    intro z₀
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  have hquad : U.energyBil σ κ (∑ i, c i • U.varIncl (b i)) (∑ i, c i • U.varIncl (b i))
      = ∑ i, ∑ j, c i * c j
          * U.energyBil σ κ (U.varIncl (b i)) (U.varIncl (b j)) := by
    rw [map_sum]
    simp only [map_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [U.energyBil_comm σ κ (∑ k, c k • U.varIncl (b k)) (U.varIncl (b i)),
      hlin (U.varIncl (b i)), Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [affineEnergy, hsum, U.energy_add, hlin (datumHom P)]
  unfold energy
  rw [hquad]

theorem continuous_affineEnergy (σ : Site d → Fin d → ℝ) (κ : Site d → Fin d → Fin d → ℝ)
    (P : Datum d) (b : Module.Basis (Fin n) ℝ U.variations) :
    Continuous fun c : Fin n → ℝ => U.affineEnergy σ κ P (b.equivFun.symm c) := by
  simp only [U.affineEnergy_basis σ κ P b]
  refine Continuous.add (Continuous.add continuous_const ?_) ?_
  · exact continuous_const.mul
      (continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const)
  · refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact ((continuous_apply i).mul (continuous_apply j)).mul continuous_const

/-! ### The infimum along a countable dense family -/

theorem sInf_range_eq_sInf_image {ι : Type*} [TopologicalSpace ι] [Nonempty ι]
    {g : ι → ℝ}
    (hg : Continuous g) (hbdd : BddBelow (Set.range g)) {D : Set ι} (hD : Dense D)
    (hne : D.Nonempty) :
    sInf (Set.range g) = sInf (g '' D) := by
  refine le_antisymm (csInf_le_csInf hbdd (hne.image g) (Set.image_subset_range g D)) ?_
  refine le_csInf (Set.range_nonempty g) ?_
  rintro _ ⟨c, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hopen : IsOpen (g ⁻¹' Set.Iio (g c + ε)) :=
    hg.isOpen_preimage _ isOpen_Iio
  have hmem : c ∈ g ⁻¹' Set.Iio (g c + ε) := by
    simp only [Set.mem_preimage, Set.mem_Iio]
    linarith
  obtain ⟨c', hc'D, hc'⟩ := hD.exists_mem_open hopen ⟨c, hmem⟩
  have hle : sInf (g '' D) ≤ g c' :=
    csInf_le (hbdd.mono (Set.image_subset_range g D)) ⟨c', hc'D, rfl⟩
  have : g c' < g c + ε := hc'
  linarith

/-- **the coarse-grained quadratic form is measurable in the plaquette coefficients.** -/
theorem measurable_coarseForm {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 ≤ σ x i)
    {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκ : ∀ x i j, Measurable fun ω => κ ω x i j) (P : Datum d) :
    Measurable fun ω => U.coarseForm σ (κ ω) P.1 P.2 := by
  classical
  set n := Module.finrank ℝ U.variations with hn
  set b := Module.finBasis ℝ U.variations with hb
  obtain ⟨D, hDcount, hDdense⟩ :=
    TopologicalSpace.exists_countable_dense (Fin n → ℝ)
  have hDne : D.Nonempty := hDdense.nonempty
  have hcount : Countable D := hDcount.to_subtype
  have hkey : ∀ ω : Ω, U.coarseForm σ (κ ω) P.1 P.2
      = ⨅ c : D, U.affineEnergy σ (κ ω) P (b.equivFun.symm (c : Fin n → ℝ)) := by
    intro ω
    have hbdd : BddBelow (Set.range
        fun c : Fin n → ℝ => U.affineEnergy σ (κ ω) P (b.equivFun.symm c)) := by
      obtain ⟨r, hr⟩ := U.bddBelow_energyValues hσ (κ ω) P.1 P.2
      refine ⟨r, ?_⟩
      rintro _ ⟨c, rfl⟩
      exact hr ⟨datumHom P + U.varIncl (b.equivFun.symm c),
        U.isAdmissible_iff.2 ⟨_, rfl⟩, rfl⟩
    have hrange : U.coarseForm σ (κ ω) P.1 P.2
        = sInf (Set.range fun c : Fin n → ℝ =>
            U.affineEnergy σ (κ ω) P (b.equivFun.symm c)) := by
      rw [U.coarseForm_eq_iInf σ (κ ω) P, ← Equiv.iInf_comp b.equivFun.symm.toEquiv]
      exact (sInf_range).symm
    rw [hrange, sInf_range_eq_sInf_image
      (U.continuous_affineEnergy σ (κ ω) P b) hbdd hDdense hDne,
      Set.image_eq_range, sInf_range]
  simp only [hkey]
  refine Measurable.iInf fun c => ?_
  exact U.measurable_energy σ hκ (datumHom P + U.varIncl (b.equivFun.symm (c : Fin n → ℝ)))

/-! ### The constant trial -/

theorem isAdmissible_datumHom (P : Datum d) : U.IsAdmissible P.1 P.2 (datumHom P) := by
  refine ⟨?_, ?_⟩
  · rw [datumHom_apply, sub_self]
    exact U.potZero.zero_mem
  · rw [datumHom_apply, sub_self]
    exact U.solZero.zero_mem

/-- **the constant trial of the manuscript**: taking `F = p` and `γ = q` in `(energy)` bounds
the coarse-grained form by `⟨p, σ p⟩_U + ⟨q - κ_U p, σ⁻¹ (q - κ_U p)⟩_U`. -/
theorem coarseForm_le_constTrial {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 ≤ σ x i)
    (κ : Site d → Fin d → Fin d → ℝ) (P : Datum d) :
    U.coarseForm σ κ P.1 P.2
      ≤ U.edgeInner (constField P.1) (mulHom σ (constField P.1))
        + U.edgeInner (constField P.2 - U.streamOp κ (constField P.1))
            (mulHom (fun x i => (σ x i)⁻¹)
              (constField P.2 - U.streamOp κ (constField P.1))) := by
  have h := U.minEnergy_le hσ κ (U.isAdmissible_datumHom P)
  rw [coarseForm]
  exact le_trans h (le_of_eq (U.energy_eq σ κ (datumHom P)))

/-- **the pure flux constant trial**: taking `F = 0` and `γ = q` in `(energy)`. -/
theorem coarseForm_zero_le {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 ≤ σ x i)
    (κ : Site d → Fin d → Fin d → ℝ) (q : Fin d → ℝ) :
    U.coarseForm σ κ 0 q
      ≤ U.edgeInner (constField q) (mulHom (fun x i => (σ x i)⁻¹) (constField q)) := by
  have hzero : U.streamOp κ (constField (0 : Fin d → ℝ)) = 0 := by
    have : constField (0 : Fin d → ℝ) = (0 : Site d → Fin d → ℝ) := rfl
    rw [this]
    exact map_zero (U.streamHom κ)
  have h := U.coarseForm_le_constTrial hσ κ ((0 : Fin d → ℝ), q)
  simp only [hzero, sub_zero] at h
  refine le_trans h (le_of_eq ?_)
  have hc : U.edgeInner (constField (0 : Fin d → ℝ))
      (mulHom σ (constField (0 : Fin d → ℝ))) = 0 := by
    have : constField (0 : Fin d → ℝ) = (0 : Site d → Fin d → ℝ) := rfl
    rw [this, map_zero]
    unfold edgeInner
    simp
  rw [hc, zero_add]

/-- **`q · σ_*⁻¹(U) q ≤ ν⁻¹ |q|²`** of the manuscript, for constant symmetric
coefficients. -/
theorem sinvForm_le (hsize : ∀ j, 0 < U.size j) (hU : 0 < U.volume) {ν : ℝ} (hν : 0 < ν)
    (κ : Site d → Fin d → Fin d → ℝ) (q : Fin d → ℝ) :
    U.sinvForm hU (fun _ _ => hν) κ q q ≤ ν⁻¹ * ∑ i, q i * q i := by
  have hle := U.coarseForm_zero_le (fun _ _ => hν.le) κ q
  have hval : U.edgeInner (constField q)
      (mulHom (fun _ _ => ν⁻¹) (constField q)) = ν⁻¹ * ∑ i, q i * q i := by
    rw [U.edgeInner_comm, U.edgeInner_constField, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [U.edgeMean_of_const (F := mulHom (fun _ _ => ν⁻¹) (constField q)) (c := ν⁻¹ * q i)
      hsize i (fun _ => rfl)]
    ring
  rw [sinvForm, ← U.coarseForm_eq_coarseBil hU (fun _ _ => hν) κ (0, q)]
  exact le_trans hle (le_of_eq hval)

/-! ### Integrability -/

variable {μ : Measure Ω} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem memLp_streamOp {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) 2 μ) (Q : Site d → Fin d → ℝ)
    (x : Site d) (i : Fin d) :
    MemLp (fun ω => U.streamOp (κ ω) Q x i) 2 μ := by
  have hsum : MemLp (fun ω => U.streamNum (κ ω) Q (x, i)) 2 μ := by
    unfold streamNum
    refine memLp_finsetSum _ fun p _ => ?_
    exact ((hκ p.1 p.2.1 p.2.2).const_mul _).mul_const _
  simpa only [streamOp, div_eq_mul_inv] using hsum.mul_const (U.edgeWeight x i)⁻¹

theorem memLp_residual {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) 2 μ) (Q R : Site d → Fin d → ℝ)
    (x : Site d) (i : Fin d) :
    MemLp (fun ω => (R - U.streamOp (κ ω) Q) x i) 2 μ :=
  (memLp_const _).sub (U.memLp_streamOp hκ Q x i)

/-- **the constant trial is integrable** when the plaquette coefficients are square
integrable. -/
theorem integrable_constTrial {σ : Site d → Fin d → ℝ}
    {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) 2 μ) (P : Datum d) :
    Integrable (fun ω =>
      U.edgeInner (constField P.1) (mulHom σ (constField P.1))
        + U.edgeInner (constField P.2 - U.streamOp (κ ω) (constField P.1))
            (mulHom (fun x i => (σ x i)⁻¹)
              (constField P.2 - U.streamOp (κ ω) (constField P.1)))) μ := by
  refine (integrable_const _).add ?_
  unfold edgeInner
  refine Integrable.div_const (integrable_finsetSum _ fun e _ => ?_) _
  have hA := U.memLp_residual hκ (constField P.1) (constField P.2) e.1 e.2
  have hsq : Integrable (fun ω =>
      ((constField P.2 - U.streamOp (κ ω) (constField P.1)) e.1 e.2) ^ 2) μ :=
    hA.integrable_sq
  have heq : (fun ω => U.edgeWeight e.1 e.2
        * ((constField P.2 - U.streamOp (κ ω) (constField P.1)) e.1 e.2)
        * (mulHom (fun x i => (σ x i)⁻¹)
            (constField P.2 - U.streamOp (κ ω) (constField P.1)) e.1 e.2))
      = fun ω => (U.edgeWeight e.1 e.2 * (σ e.1 e.2)⁻¹)
        * ((constField P.2 - U.streamOp (κ ω) (constField P.1)) e.1 e.2) ^ 2 := by
    funext ω
    simp only [mulHom_apply, Pi.sub_apply]
    ring
  rw [heq]
  exact hsq.const_mul _

/-- **the coarse-grained form is integrable** when the plaquette coefficients are square
integrable: the first step of Proposition 2.2. -/
theorem integrable_coarseForm {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 ≤ σ x i)
    {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκm : ∀ x i j, Measurable fun ω => κ ω x i j)
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) 2 μ) (P : Datum d) :
    Integrable (fun ω => U.coarseForm σ (κ ω) P.1 P.2) μ := by
  refine Integrable.mono' (U.integrable_constTrial (σ := σ) hκ P)
    (U.measurable_coarseForm hσ hκm P).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun ω => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (U.coarseForm_nonneg hσ (κ ω) P.1 P.2)]
  exact U.coarseForm_le_constTrial hσ (κ ω) P

/-! ### The expected coarse-grained matrix -/

theorem coarseBil_polarization (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ) (P P' : Datum d) :
    U.coarseBil hU hσ κ P P'
      = (U.coarseForm σ κ (P + P').1 (P + P').2 - U.coarseForm σ κ P.1 P.2
          - U.coarseForm σ κ P'.1 P'.2) / 2 := by
  rw [U.coarseForm_eq_coarseBil hU hσ κ (P + P'), U.coarseForm_eq_coarseBil hU hσ κ P,
    U.coarseForm_eq_coarseBil hU hσ κ P']
  simp only [map_add, LinearMap.add_apply]
  rw [U.coarseBil_comm hU hσ κ P' P]
  ring

theorem integrable_coarseBil (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκm : ∀ x i j, Measurable fun ω => κ ω x i j)
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) 2 μ) (P P' : Datum d) :
    Integrable (fun ω => U.coarseBil hU hσ (κ ω) P P') μ := by
  have hpol : (fun ω => U.coarseBil hU hσ (κ ω) P P')
      = fun ω => (U.coarseForm σ (κ ω) (P + P').1 (P + P').2
        - U.coarseForm σ (κ ω) P.1 P.2 - U.coarseForm σ (κ ω) P'.1 P'.2) / 2 :=
    funext fun ω => U.coarseBil_polarization hU hσ (κ ω) P P'
  rw [hpol]
  refine Integrable.div_const ?_ 2
  exact ((U.integrable_coarseForm (fun x i => (hσ x i).le) hκm hκ (P + P')).sub
    (U.integrable_coarseForm (fun x i => (hσ x i).le) hκm hκ P)).sub
      (U.integrable_coarseForm (fun x i => (hσ x i).le) hκm hκ P')

/-- **the expected coarse-grained matrix `𝐄 𝐀(U)`** of the manuscript -/
noncomputable def meanCoarseBil (μ : Measure Ω) (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    (κ : Ω → Site d → Fin d → Fin d → ℝ) (P P' : Datum d) : ℝ :=
  ∫ ω, U.coarseBil hU hσ (κ ω) P P' ∂μ

theorem meanCoarseBil_comm (μ : Measure Ω) (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    (κ : Ω → Site d → Fin d → Fin d → ℝ) (P P' : Datum d) :
    U.meanCoarseBil μ hU hσ κ P P' = U.meanCoarseBil μ hU hσ κ P' P := by
  unfold meanCoarseBil
  exact integral_congr_ae (Filter.Eventually.of_forall fun ω =>
    U.coarseBil_comm hU hσ (κ ω) P P')

theorem meanCoarseBil_nonneg (μ : Measure Ω) (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    (κ : Ω → Site d → Fin d → Fin d → ℝ) (P : Datum d) :
    0 ≤ U.meanCoarseBil μ hU hσ κ P P := by
  refine integral_nonneg fun ω => ?_
  rw [← U.coarseForm_eq_coarseBil hU hσ (κ ω) P]
  exact U.coarseForm_nonneg (fun x i => (hσ x i).le) (κ ω) P.1 P.2

theorem meanCoarseBil_add_right (μ : Measure Ω) [IsFiniteMeasure μ] (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκm : ∀ x i j, Measurable fun ω => κ ω x i j)
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) 2 μ) (P P' P'' : Datum d) :
    U.meanCoarseBil μ hU hσ κ P (P' + P'')
      = U.meanCoarseBil μ hU hσ κ P P' + U.meanCoarseBil μ hU hσ κ P P'' := by
  unfold meanCoarseBil
  rw [← integral_add (U.integrable_coarseBil hU hσ hκm hκ P P')
    (U.integrable_coarseBil hU hσ hκm hκ P P'')]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [map_add]

theorem meanCoarseBil_smul_right (μ : Measure Ω) (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    (κ : Ω → Site d → Fin d → Fin d → ℝ) (c : ℝ) (P P' : Datum d) :
    U.meanCoarseBil μ hU hσ κ P (c • P') = c * U.meanCoarseBil μ hU hσ κ P P' := by
  unfold meanCoarseBil
  rw [← integral_const_mul]
  refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
  simp only [map_smul, smul_eq_mul]

/-! ### The dual form -/

theorem continuous_quadratic_comp {ι : Type*} [Fintype ι] [DecidableEq ι] {W : Type*}
    [AddCommGroup W] [Module ℝ W] (B : W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (ℓ : W →ₗ[ℝ] ℝ)
    (L : (ι → ℝ) →ₗ[ℝ] W) :
    Continuous fun c : ι → ℝ => 2 * ℓ (L c) - B (L c) (L c) := by
  have heq : (fun c : ι → ℝ => 2 * ℓ (L c) - B (L c) (L c))
      = fun c : ι → ℝ => 2 * (∑ i, c i * ℓ (L (Pi.single i 1)))
        - ∑ i, ∑ j, c i * c j * B (L (Pi.single i 1)) (L (Pi.single j 1)) := by
    funext c
    rw [Analysis.lin_comp_eq_poly ℓ L c, Analysis.bilin_comp_eq_poly B L c]
  rw [heq]
  refine Continuous.sub (continuous_const.mul ?_) ?_
  · exact continuous_finsetSum _ fun i _ => (continuous_apply i).mul continuous_const
  · refine continuous_finsetSum _ fun i _ => continuous_finsetSum _ fun j _ => ?_
    exact ((continuous_apply i).mul (continuous_apply j)).mul continuous_const

theorem sSup_range_eq_sSup_image {ι : Type*} [TopologicalSpace ι] [Nonempty ι]
    {g : ι → ℝ} (hg : Continuous g) (hbdd : BddAbove (Set.range g)) {D : Set ι}
    (hD : Dense D) (hne : D.Nonempty) :
    sSup (Set.range g) = sSup (g '' D) := by
  refine le_antisymm ?_ (csSup_le_csSup hbdd (hne.image g) (Set.image_subset_range g D))
  refine csSup_le (Set.range_nonempty g) ?_
  rintro _ ⟨c, rfl⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hopen : IsOpen (g ⁻¹' Set.Ioi (g c - ε)) := hg.isOpen_preimage _ isOpen_Ioi
  have hmem : c ∈ g ⁻¹' Set.Ioi (g c - ε) := by
    simp only [Set.mem_preimage, Set.mem_Ioi]
    linarith
  obtain ⟨c', hc'D, hc'⟩ := hD.exists_mem_open hopen ⟨c, hmem⟩
  have hle : g c' ≤ sSup (g '' D) :=
    le_csSup (hbdd.mono (Set.image_subset_range g D)) ⟨c', hc'D, rfl⟩
  have hgt : g c - ε < g c' := hc'
  linarith

/-- **the inverse of the coarse-grained form is measurable** in the plaquette coefficients:
the Legendre transform writes it as a supremum of affine-quadratic functions of a datum, and
a continuous function attains its supremum along a countable dense family. -/
theorem measurable_invForm (hsize : ∀ j, 0 < U.size j) (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκm : ∀ x i j, Measurable fun ω => κ ω x i j) (P : Datum d) :
    Measurable fun ω => U.invForm hsize hU hσ (κ ω) P P := by
  classical
  set L : (Fin d ⊕ Fin d → ℝ) →ₗ[ℝ] Datum d :=
    (LinearEquiv.sumArrowLequivProdArrow (Fin d) (Fin d) ℝ ℝ).toLinearMap with hL
  obtain ⟨D, hDcount, hDdense⟩ :=
    TopologicalSpace.exists_countable_dense (Fin d ⊕ Fin d → ℝ)
  have hDne : D.Nonempty := hDdense.nonempty
  have hcount : Countable D := hDcount.to_subtype
  have hbdd : ∀ ω : Ω, BddAbove (Set.range fun c : Fin d ⊕ Fin d → ℝ =>
      2 * datumDotHom P (L c) - U.coarseBil hU hσ (κ ω) (L c) (L c)) := by
    intro ω
    refine ⟨U.invForm hsize hU hσ (κ ω) P P, ?_⟩
    rintro _ ⟨c, rfl⟩
    exact U.le_invForm hsize hU hσ (κ ω) P (L c)
  have hkey : ∀ ω : Ω, U.invForm hsize hU hσ (κ ω) P P
      = ⨆ c : D, (2 * datumDotHom P (L (c : Fin d ⊕ Fin d → ℝ))
          - U.coarseBil hU hσ (κ ω) (L (c : Fin d ⊕ Fin d → ℝ))
              (L (c : Fin d ⊕ Fin d → ℝ))) := by
    intro ω
    have hreindex : U.invForm hsize hU hσ (κ ω) P P
        = sSup (Set.range fun c : Fin d ⊕ Fin d → ℝ =>
            2 * datumDotHom P (L c) - U.coarseBil hU hσ (κ ω) (L c) (L c)) := by
      rw [U.invForm_eq_iSup hsize hU hσ (κ ω) P, sSup_range, ← Equiv.iSup_comp
        (LinearEquiv.sumArrowLequivProdArrow (Fin d) (Fin d) ℝ ℝ).toEquiv]
      rfl
    rw [hreindex, sSup_range_eq_sSup_image
      (continuous_quadratic_comp (U.coarseBil hU hσ (κ ω)) (datumDotHom P) L) (hbdd ω)
      hDdense hDne, Set.image_eq_range, sSup_range]
  simp only [hkey]
  refine Measurable.iSup fun c => ?_
  have hco : ∀ ω : Ω, U.coarseBil hU hσ (κ ω) (L (c : Fin d ⊕ Fin d → ℝ))
      (L (c : Fin d ⊕ Fin d → ℝ))
      = U.coarseForm σ (κ ω) (L (c : Fin d ⊕ Fin d → ℝ)).1
          (L (c : Fin d ⊕ Fin d → ℝ)).2 :=
    fun ω => (U.coarseForm_eq_coarseBil hU hσ (κ ω) (L (c : Fin d ⊕ Fin d → ℝ))).symm
  simp only [hco]
  exact measurable_const.sub
    (U.measurable_coarseForm (fun x i => (hσ x i).le) hκm (L (c : Fin d ⊕ Fin d → ℝ)))

theorem measurable_dualForm (hsize : ∀ j, 0 < U.size j) (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκm : ∀ x i j, Measurable fun ω => κ ω x i j) (P : Datum d) :
    Measurable fun ω => U.dualForm hsize hU hσ (κ ω) P P :=
  U.measurable_invForm hsize hU hσ hκm (swapPair P)

theorem dualForm_nonneg (hsize : ∀ j, 0 < U.size j) (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i) (κ : Site d → Fin d → Fin d → ℝ)
    (P : Datum d) : 0 ≤ U.dualForm hsize hU hσ κ P P := by
  rw [dualForm, invForm]
  have hpos : ∀ w : Datum d, 0 ≤ U.coarseBil hU hσ κ w w := by
    intro w
    by_cases hw : w = 0
    · subst hw
      simp
    · exact (U.coarseBil_pos hsize hU hσ κ w hw).le
  exact hpos _

theorem integrable_dualForm (hsize : ∀ j, 0 < U.size j) (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκm : ∀ x i j, Measurable fun ω => κ ω x i j)
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) 2 μ) (P : Datum d) :
    Integrable (fun ω => U.dualForm hsize hU hσ (κ ω) P P) μ := by
  refine Integrable.mono' (U.integrable_coarseForm (fun x i => (hσ x i).le) hκm hκ P)
    (U.measurable_dualForm hsize hU hσ hκm P).aestronglyMeasurable ?_
  refine Filter.Eventually.of_forall fun ω => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (U.dualForm_nonneg hsize hU hσ (κ ω) P)]
  exact U.dualForm_le_coarseForm hsize hU hσ (κ ω) P

/-- **the expectation of `(dual)`**: the manuscript's `𝐄 S 𝐀(U)⁻¹ S ≤ 𝐄 𝐀(U)`. -/
theorem integral_dualForm_le (hsize : ∀ j, 0 < U.size j) (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκm : ∀ x i j, Measurable fun ω => κ ω x i j)
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) 2 μ) (P : Datum d) :
    ∫ ω, U.dualForm hsize hU hσ (κ ω) P P ∂μ ≤ U.meanCoarseBil μ hU hσ κ P P := by
  have hco : U.meanCoarseBil μ hU hσ κ P P = ∫ ω, U.coarseForm σ (κ ω) P.1 P.2 ∂μ := by
    unfold meanCoarseBil
    exact integral_congr_ae (Filter.Eventually.of_forall fun ω =>
      (U.coarseForm_eq_coarseBil hU hσ (κ ω) P).symm)
  rw [hco]
  refine integral_mono (U.integrable_dualForm hsize hU hσ hκm hκ P)
    (U.integrable_coarseForm (fun x i => (hσ x i).le) hκm hκ P) fun ω => ?_
  exact U.dualForm_le_coarseForm hsize hU hσ (κ ω) P

theorem integrable_invForm (hsize : ∀ j, 0 < U.size j) (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκm : ∀ x i j, Measurable fun ω => κ ω x i j)
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) 2 μ) (P : Datum d) :
    Integrable (fun ω => U.invForm hsize hU hσ (κ ω) P P) μ := by
  have h : ∀ ω : Ω, U.invForm hsize hU hσ (κ ω) P P
      = U.dualForm hsize hU hσ (κ ω) (swapPair P) (swapPair P) := by
    intro ω
    rw [dualForm, swapPair_swapPair]
  simp only [h]
  exact U.integrable_dualForm hsize hU hσ hκm hκ (swapPair P)

/-! ### Jensen's inequality for the inverse -/

/-- **Jensen's inequality for matrix inversion**: the Legendre transform of the expected
matrix is at most the expectation of the Legendre transforms, because a supremum of
expectations is at most the expectation of the supremum. This replaces the operator convexity
of inversion that the manuscript appeals to. -/
theorem sub_meanCoarseBil_le_integral_invForm [IsProbabilityMeasure μ]
    (hsize : ∀ j, 0 < U.size j) (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκm : ∀ x i j, Measurable fun ω => κ ω x i j)
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) 2 μ) (P R : Datum d) :
    2 * datumDotHom P R - U.meanCoarseBil μ hU hσ κ R R
      ≤ ∫ ω, U.invForm hsize hU hσ (κ ω) P P ∂μ := by
  have hmean : U.meanCoarseBil μ hU hσ κ R R = ∫ ω, U.coarseBil hU hσ (κ ω) R R ∂μ := rfl
  have hconst : (2 : ℝ) * datumDotHom P R
      = ∫ _ω : Ω, (2 : ℝ) * datumDotHom P R ∂μ := by
    rw [integral_const]
    simp
  have hsplit : 2 * datumDotHom P R - U.meanCoarseBil μ hU hσ κ R R
      = ∫ ω, (2 * datumDotHom P R - U.coarseBil hU hσ (κ ω) R R) ∂μ := by
    rw [hmean]
    conv_lhs => rw [hconst]
    rw [← integral_sub (integrable_const _) (U.integrable_coarseBil hU hσ hκm hκ R R)]
  rw [hsplit]
  refine integral_mono ((integrable_const _).sub
    (U.integrable_coarseBil hU hσ hκm hκ R R))
    (U.integrable_invForm hsize hU hσ hκm hκ P) fun ω => ?_
  exact U.le_invForm hsize hU hσ (κ ω) P R

theorem bddAbove_legendre_mean [IsProbabilityMeasure μ]
    (hsize : ∀ j, 0 < U.size j) (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκm : ∀ x i j, Measurable fun ω => κ ω x i j)
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) 2 μ) (P : Datum d) :
    BddAbove (Set.range fun R : Datum d =>
      2 * datumDotHom P R - U.meanCoarseBil μ hU hσ κ R R) := by
  refine ⟨∫ ω, U.invForm hsize hU hσ (κ ω) P P ∂μ, ?_⟩
  rintro _ ⟨R, rfl⟩
  exact U.sub_meanCoarseBil_le_integral_invForm hsize hU hσ hκm hκ P R

theorem legendre_mean_le_integral_invForm [IsProbabilityMeasure μ]
    (hsize : ∀ j, 0 < U.size j) (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκm : ∀ x i j, Measurable fun ω => κ ω x i j)
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) 2 μ) (P : Datum d) :
    (⨆ R : Datum d, (2 * datumDotHom P R - U.meanCoarseBil μ hU hσ κ R R))
      ≤ ∫ ω, U.invForm hsize hU hσ (κ ω) P P ∂μ :=
  ciSup_le fun R => U.sub_meanCoarseBil_le_integral_invForm hsize hU hσ hκm hκ P R

/-- **the expected matrix satisfies the duality property** `𝐄 𝐀 ≥ S (𝐄 𝐀)⁻¹ S`, which is the
hypothesis the comparison `(matlower)` consumes. -/
theorem legendre_mean_le_meanCoarseBil [IsProbabilityMeasure μ]
    (hsize : ∀ j, 0 < U.size j) (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκm : ∀ x i j, Measurable fun ω => κ ω x i j)
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) 2 μ) (P : Datum d) :
    (⨆ R : Datum d,
        (2 * datumDotHom (swapPair P) R - U.meanCoarseBil μ hU hσ κ R R))
      ≤ U.meanCoarseBil μ hU hσ κ P P := by
  refine le_trans (U.legendre_mean_le_integral_invForm hsize hU hσ hκm hκ (swapPair P)) ?_
  exact U.integral_dualForm_le hsize hU hσ hκm hκ P

/-- **the comparison `(matlower)` for the expected matrix**: an upper bound `𝐄 𝐀 ≤ c I`
gives the lower bound `𝐄 𝐀 ≥ c⁻¹ I`. The proof tests the duality property at the single
datum `c⁻¹ S P`, so it needs neither the Riesz map of the expected matrix nor its positive
definiteness. -/
theorem mul_datumDot_le_meanCoarseBil [IsProbabilityMeasure μ]
    (hsize : ∀ j, 0 < U.size j) (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκm : ∀ x i j, Measurable fun ω => κ ω x i j)
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) 2 μ) {c : ℝ} (hc : 0 < c)
    (hub : ∀ R : Datum d, U.meanCoarseBil μ hU hσ κ R R ≤ c * datumDot R R) (P : Datum d) :
    c⁻¹ * datumDot P P ≤ U.meanCoarseBil μ hU hσ κ P P := by
  set R₀ : Datum d := c⁻¹ • swapPair P with hR₀
  have hdot : datumDotHom (swapPair P) R₀ = c⁻¹ * datumDot P P := by
    rw [hR₀, map_smul, smul_eq_mul]
    congr 1
    exact datumDot_swapPair P
  have hdotR : datumDot R₀ R₀ = c⁻¹ * c⁻¹ * datumDot P P := by
    have hbil : datumDot R₀ R₀ = datumDotBil d R₀ R₀ := rfl
    rw [hbil, hR₀]
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [show datumDotBil d (swapPair P) (swapPair P)
        = datumDot (swapPair P) (swapPair P) from rfl, datumDot_swapPair]
    ring
  have hterm := le_ciSup (U.bddAbove_legendre_mean hsize hU hσ hκm hκ (swapPair P)) R₀
  have hdual := U.legendre_mean_le_meanCoarseBil hsize hU hσ hκm hκ P
  have hupper : U.meanCoarseBil μ hU hσ κ R₀ R₀ ≤ c⁻¹ * datumDot P P := by
    refine le_trans (hub R₀) ?_
    rw [hdotR]
    rw [show c * (c⁻¹ * c⁻¹ * datumDot P P) = c⁻¹ * datumDot P P * (c * c⁻¹) by ring,
      mul_inv_cancel₀ hc.ne', mul_one]
  rw [hdot] at hterm
  linarith [hterm, hdual, hupper]

/-! ### The expected matrix as a bilinear form -/

theorem meanCoarseBil_add_left (μ : Measure Ω) [IsFiniteMeasure μ] (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκm : ∀ x i j, Measurable fun ω => κ ω x i j)
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) 2 μ) (P P' P'' : Datum d) :
    U.meanCoarseBil μ hU hσ κ (P + P') P''
      = U.meanCoarseBil μ hU hσ κ P P'' + U.meanCoarseBil μ hU hσ κ P' P'' := by
  rw [U.meanCoarseBil_comm μ hU hσ κ (P + P') P'',
    U.meanCoarseBil_add_right μ hU hσ hκm hκ P'' P P',
    U.meanCoarseBil_comm μ hU hσ κ P'' P, U.meanCoarseBil_comm μ hU hσ κ P'' P']

theorem meanCoarseBil_smul_left (μ : Measure Ω) (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    (κ : Ω → Site d → Fin d → Fin d → ℝ) (c : ℝ) (P P' : Datum d) :
    U.meanCoarseBil μ hU hσ κ (c • P) P' = c * U.meanCoarseBil μ hU hσ κ P P' := by
  rw [U.meanCoarseBil_comm μ hU hσ κ (c • P) P',
    U.meanCoarseBil_smul_right μ hU hσ κ c P' P, U.meanCoarseBil_comm μ hU hσ κ P' P]

/-- **the expected coarse-grained matrix as a bilinear form** on the data -/
noncomputable def meanCoarseBilHom (μ : Measure Ω) [IsFiniteMeasure μ] (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκm : ∀ x i j, Measurable fun ω => κ ω x i j)
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) 2 μ) :
    Datum d →ₗ[ℝ] Datum d →ₗ[ℝ] ℝ where
  toFun P :=
    { toFun := fun P' => U.meanCoarseBil μ hU hσ κ P P'
      map_add' := U.meanCoarseBil_add_right μ hU hσ hκm hκ P
      map_smul' := fun c P' => by
        simpa using U.meanCoarseBil_smul_right μ hU hσ κ c P P' }
  map_add' P P' := LinearMap.ext fun P'' =>
    U.meanCoarseBil_add_left μ hU hσ hκm hκ P P' P''
  map_smul' c P := LinearMap.ext fun P' => by
    simpa using U.meanCoarseBil_smul_left μ hU hσ κ c P P'

@[simp] theorem meanCoarseBilHom_apply (μ : Measure Ω) [IsFiniteMeasure μ]
    (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκm : ∀ x i j, Measurable fun ω => κ ω x i j)
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) 2 μ) (P P' : Datum d) :
    U.meanCoarseBilHom μ hU hσ hκm hκ P P' = U.meanCoarseBil μ hU hσ κ P P' :=
  rfl

/-- the pure flux block of the expected matrix, as a form on the fluxes -/
noncomputable def meanFluxForm (μ : Measure Ω) [IsFiniteMeasure μ] (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκm : ∀ x i j, Measurable fun ω => κ ω x i j)
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) 2 μ) :
    (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] ℝ :=
  (U.meanCoarseBilHom μ hU hσ hκm hκ).compl₁₂
    (LinearMap.inr ℝ (Fin d → ℝ) (Fin d → ℝ))
    (LinearMap.inr ℝ (Fin d → ℝ) (Fin d → ℝ))

@[simp] theorem meanFluxForm_apply (μ : Measure Ω) [IsFiniteMeasure μ] (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκm : ∀ x i j, Measurable fun ω => κ ω x i j)
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) 2 μ) (q q' : Fin d → ℝ) :
    U.meanFluxForm μ hU hσ hκm hκ q q' = U.meanCoarseBil μ hU hσ κ (0, q) (0, q') :=
  rfl

theorem meanFluxForm_comm (μ : Measure Ω) [IsFiniteMeasure μ] (hU : 0 < U.volume)
    {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 < σ x i)
    {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκm : ∀ x i j, Measurable fun ω => κ ω x i j)
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) 2 μ) (q q' : Fin d → ℝ) :
    U.meanFluxForm μ hU hσ hκm hκ q q' = U.meanFluxForm μ hU hσ hκm hκ q' q :=
  U.meanCoarseBil_comm μ hU hσ κ (0, q) (0, q')

end Box

end OrientedLines.Discrete
