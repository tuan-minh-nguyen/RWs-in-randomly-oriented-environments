module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import OrientedLines.Discrete.Dual
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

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

open scoped Matrix
namespace OrientedLines.Analysis
variable {Ω : Type*} [MeasurableSpace Ω] {W : Type*}
    [AddCommGroup W] [Module ℝ W] [FiniteDimensional ℝ W]

private theorem measurable_matrix_det {n : ℕ} (A : Ω → Matrix (Fin n) (Fin n) ℝ)
    (hA : ∀ i j, Measurable fun ω => A ω i j) :
    Measurable fun ω => (A ω).det := by
  simp only [Matrix.det_apply']
  exact Finset.measurable_sum _ fun s _ => measurable_const.mul
    (Finset.measurable_prod _ fun i _ => hA (s i) i)

/-- Evaluating the finite-dimensional Euler solution is measurable in the
coefficients of its positive definite form and linear part. -/
theorem measurable_euler_eval
    (B : Ω → W →ₗ[ℝ] W →ₗ[ℝ] ℝ) (L : Ω → Module.Dual ℝ W)
    (hpos : ∀ ω w, w ≠ 0 → 0 < B ω w w)
    (hB : ∀ v w, Measurable fun ω => B ω v w)
    (hL : ∀ w, Measurable fun ω => L ω w)
    (g : W →ₗ[ℝ] ℝ) :
    Measurable fun ω => g (euler (hpos ω) (L ω)) := by
  classical
  let n := Module.finrank ℝ W
  let b : Module.Basis (Fin n) ℝ W := Module.finBasis ℝ W
  let A : Ω → Matrix (Fin n) (Fin n) ℝ := fun ω i j => B ω (b j) (b i)
  let c : Ω → Fin n → ℝ := fun ω i => -L ω (b i)
  let w : Ω → W := fun ω => euler (hpos ω) (L ω)
  have ha (ω : Ω) (x : Fin n → ℝ) (i : Fin n) :
      (A ω *ᵥ x) i = B ω (b.equivFun.symm x) (b i) := by
    rw [b.equivFun_symm_apply,map_sum]
    simp only [Matrix.mulVec,dotProduct,LinearMap.sum_apply,map_smul,LinearMap.smul_apply,
      smul_eq_mul,A]
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  have hinj (ω : Ω) : Function.Injective (fun x : Fin n → ℝ => A ω *ᵥ x) := by
    intro x y h
    apply b.equivFun.symm.injective
    apply injective_of_posDef (hpos ω)
    apply b.ext
    intro i
    rw [← ha,← ha]
    exact congrFun h i
  have hdet (ω : Ω) : (A ω).det ≠ 0 :=
    ((A ω).isUnit_iff_isUnit_det.mp (Matrix.mulVec_injective_iff_isUnit.mp (hinj ω))).ne_zero
  have hsol (ω : Ω) : A ω *ᵥ b.equivFun (w ω) = c ω := by
    funext i
    rw [ha,LinearEquiv.symm_apply_apply]
    exact eq_neg_of_add_eq_zero_left (euler_spec (hpos ω) (L ω) (b i))
  have hrepr (ω : Ω) (i : Fin n) : b.equivFun (w ω) i =
      ((A ω).updateCol i (c ω)).det / (A ω).det := by
    have he : Matrix.cramer (A ω) (c ω) = (A ω).det • b.equivFun (w ω) :=
      hinj ω (by
        change A ω *ᵥ Matrix.cramer (A ω) (c ω) = A ω *ᵥ ((A ω).det • b.equivFun (w ω))
        rw [Matrix.mulVec_cramer,Matrix.mulVec_smul,hsol])
    have hi := congrFun he i
    rw [Matrix.cramer_apply,Pi.smul_apply,smul_eq_mul] at hi
    apply (eq_div_iff (hdet ω)).2
    linarith only [hi]
  have hmA (i j : Fin n) : Measurable fun ω => A ω i j := hB (b j) (b i)
  have hmc (i : Fin n) : Measurable fun ω => c ω i := (hL (b i)).neg
  have hmr (i : Fin n) : Measurable fun ω => b.equivFun (w ω) i := by
    simp only [hrepr]
    refine (measurable_matrix_det _ (fun j k => ?_)).div (measurable_matrix_det _ hmA)
    by_cases hk : k = i
    · subst k
      simpa [Matrix.updateCol_apply] using hmc j
    · simpa only [Matrix.updateCol_apply,if_neg hk] using hmA j k
  change Measurable fun ω => g (w ω)
  have hsum (ω : Ω) : g (w ω) = ∑ i, b.equivFun (w ω) i * g (b i) := by
    conv_lhs => rw [← b.equivFun.symm_apply_apply (w ω),b.equivFun_symm_apply,map_sum]
    simp only [map_smul,smul_eq_mul]
  simp only [hsum]
  exact Finset.measurable_sum _ fun i _ => (hmr i).mul_const _

end OrientedLines.Analysis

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

/-- Equality in the pure-flux trial bound determines the entire corresponding column. -/
theorem sinvForm_eq_of_saturates (hsize : ∀ j, 0 < U.size j)
    (ν : ℝ) (hν : 0 < ν) (κ : Site d → Fin d → Fin d → ℝ) (q : Fin d → ℝ)
    (h : U.coarseForm (fun _ _ => ν) κ 0 q = ν⁻¹ * ∑ i, q i * q i)
    (r : Fin d → ℝ) :
    U.sinvForm (U.volume_pos_iff.2 hsize) (fun _ _ => hν) κ q r =
      ν⁻¹ * ∑ i, q i * r i := by
  let hU := U.volume_pos_iff.2 hsize
  let e : (Fin d → ℝ) →ₗ[ℝ] Datum d := LinearMap.inr ℝ _ _
  let B := (ν⁻¹ • datumDotBil d - U.coarseBil hU (fun _ _ => hν) κ).compl₁₂ e e
  have hB (u v : Fin d → ℝ) : B u v =
      ν⁻¹ * (∑ i, u i * v i) - U.sinvForm hU (fun _ _ => hν) κ u v := by
    change ν⁻¹ * datumDotHom (0,u) (0,v) - _ = _
    congr 1
    congr 1
    change datumDot (0,u) (0,v) = _
    simp [datumDot,dotProduct]
  have hs (u v : Fin d → ℝ) : B u v = B v u := by
    rw [hB,hB,Box.sinvForm_comm]
    congr 2
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  have hp (u : Fin d → ℝ) : 0 ≤ B u u := by
    rw [hB,sub_nonneg]
    exact U.sinvForm_le hsize hU hν κ u
  have hz : B q q = 0 := by
    rw [hB, Box.sinvForm, ← U.coarseForm_eq_coarseBil hU (fun _ _ => hν) κ (0,q)]
    exact sub_eq_zero.mpr h.symm
  have hh := Analysis.sq_apply_le (B := B) hs hp q r
  rw [hz,zero_mul] at hh
  have : B q r = 0 := by nlinarith [sq_nonneg (B q r)]
  rw [hB,sub_eq_zero] at this
  exact this.symm

/-! ### Integrability -/

variable {μ : Measure Ω} [IsFiniteMeasure μ]

omit [IsFiniteMeasure μ] in
theorem memLp_streamOp {r : ENNReal} {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) r μ) (Q : Site d → Fin d → ℝ)
    (x : Site d) (i : Fin d) :
    MemLp (fun ω => U.streamOp (κ ω) Q x i) r μ := by
  have hsum : MemLp (fun ω => U.streamNum (κ ω) Q (x, i)) r μ := by
    unfold streamNum
    refine memLp_finsetSum _ fun p _ => ?_
    exact ((hκ p.1 p.2.1 p.2.2).const_mul _).mul_const _
  simpa only [streamOp, div_eq_mul_inv] using hsum.mul_const (U.edgeWeight x i)⁻¹

theorem memLp_residual {r : ENNReal} {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) r μ) (Q R : Site d → Fin d → ℝ)
    (x : Site d) (i : Fin d) :
    MemLp (fun ω => (R - U.streamOp (κ ω) Q) x i) r μ :=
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

theorem memLp_constTrial_two {σ : Site d → Fin d → ℝ}
    {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) 4 μ) (P : Datum d) :
    MemLp (fun ω =>
      U.edgeInner (constField P.1) (mulHom σ (constField P.1))
        + U.edgeInner (constField P.2 - U.streamOp (κ ω) (constField P.1))
            (mulHom (fun x i => (σ x i)⁻¹)
              (constField P.2 - U.streamOp (κ ω) (constField P.1)))) 2 μ := by

  let F : Ω → Site d → Fin d → ℝ := fun ω => constField P.2 - U.streamOp (κ ω) (constField P.1)
  let f : Site d × Fin d → Ω → ℝ := fun e ω =>
    (U.edgeWeight e.1 e.2 * (σ e.1 e.2)⁻¹) * (F ω e.1 e.2)^2
  have hf (e : Site d × Fin d) : MemLp (f e) 2 μ := by
    have hA : MemLp (fun ω => F ω e.1 e.2) 4 μ :=
      U.memLp_residual hκ (constField P.1) (constField P.2) e.1 e.2
    let : ENNReal.HolderTriple 4 4 2 := ⟨by
      rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
        ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
        ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
      norm_num⟩
    have hh : MemLp (fun ω => F ω e.1 e.2 * F ω e.1 e.2) 2 μ := hA.mul' hA
    simpa only [f,pow_two] using hh.const_mul (U.edgeWeight e.1 e.2 * (σ e.1 e.2)⁻¹)
  have hs : MemLp (fun ω => ∑ e ∈ U.edges, f e ω) 2 μ :=
    memLp_finsetSum U.edges (fun e _ => hf e)
  have hdiv : MemLp (fun ω => (∑ e ∈ U.edges, f e ω) / U.volume) 2 μ := by
    simpa only [div_eq_mul_inv] using hs.mul_const (U.volume : ℝ)⁻¹
  have hc : MemLp (fun _ : Ω => U.edgeInner (constField P.1) (mulHom σ (constField P.1))) 2 μ := memLp_const _
  have hsum := hc.add hdiv
  have he : (fun ω => U.edgeInner (F ω) (mulHom (fun x i => (σ x i)⁻¹) (F ω))) =
      fun ω => (∑ e ∈ U.edges, f e ω) / U.volume := by
    funext ω
    unfold edgeInner
    congr 1
    apply Finset.sum_congr rfl
    intro e he
    simp only [f,mulHom_apply]
    ring
  change MemLp (fun ω => U.edgeInner (constField P.1) (mulHom σ (constField P.1)) +
    U.edgeInner (F ω) (mulHom (fun x i => (σ x i)⁻¹) (F ω))) 2 μ
  have he2 : (fun ω => U.edgeInner (constField P.1) (mulHom σ (constField P.1)) +
    U.edgeInner (F ω) (mulHom (fun x i => (σ x i)⁻¹) (F ω))) =
      (fun _ : Ω => U.edgeInner (constField P.1) (mulHom σ (constField P.1))) +
        (fun ω => (∑ e ∈ U.edges, f e ω) / U.volume) := by
    funext ω
    rw [Pi.add_apply,congrFun he ω]
  rw [he2]
  exact hsum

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

/-- The minimizing energy is square integrable under fourth moments of the coefficients. -/
theorem memLp_coarseForm_two {σ : Site d → Fin d → ℝ} (hσ : ∀ x i, 0 ≤ σ x i)
    {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκm : ∀ x i j, Measurable fun ω => κ ω x i j)
    (hκ : ∀ x i j, MemLp (fun ω => κ ω x i j) 4 μ) (P : Datum d) :
    MemLp (fun ω => U.coarseForm σ (κ ω) P.1 P.2) 2 μ := by
  refine (U.memLp_constTrial_two (σ := σ) hκ P).mono'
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


theorem measurable_energyBil (σ : Site d → Fin d → ℝ)
    {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκ : ∀ x i j, Measurable fun ω => κ ω x i j)
    (z w : EdgePair d) : Measurable fun ω => U.energyBil σ (κ ω) z w := by
  have he (ω : Ω) : U.energyBil σ (κ ω) z w =
      (U.energy σ (κ ω) (z+w) - U.energy σ (κ ω) z - U.energy σ (κ ω) w) / 2 := by
    rw [U.energy_add]; ring
  simp only [he]
  exact (((U.measurable_energy σ hκ (z+w)).sub (U.measurable_energy σ hκ z)).sub
    (U.measurable_energy σ hκ w)).div_const _

/-- Linear functions of the minimizing response are measurable in the
plaquette coefficients. -/
theorem measurable_varMin_eval (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκ : ∀ x i j, Measurable fun ω => κ ω x i j)
    (P : Datum d) (g : U.variations →ₗ[ℝ] ℝ) :
    Measurable fun ω => g (U.varMin hU hσ (κ ω) P) := by
  exact Analysis.measurable_euler_eval
    (fun ω => U.varBil σ (κ ω)) (fun ω => U.linPart σ (κ ω) P)
    (fun ω => U.varBil_pos hU hσ (κ ω))
    (fun v w => U.measurable_energyBil σ hκ (U.varIncl v) (U.varIncl w))
    (fun v => U.measurable_energyBil σ hκ (datumHom P) (U.varIncl v)) g

theorem measurable_minimiser_eval (hU : 0 < U.volume) {σ : Site d → Fin d → ℝ}
    (hσ : ∀ x i, 0 < σ x i) {κ : Ω → Site d → Fin d → Fin d → ℝ}
    (hκ : ∀ x i j, Measurable fun ω => κ ω x i j)
    (P : Datum d) (g : EdgePair d →ₗ[ℝ] ℝ) :
    Measurable fun ω => g (U.minimiser hU hσ (κ ω) P) := by
  simp only [minimiser,LinearMap.add_apply,LinearMap.comp_apply,map_add]
  exact measurable_const.add (U.measurable_varMin_eval hU hσ hκ P (g.comp U.varIncl))

end Box

end OrientedLines.Discrete
