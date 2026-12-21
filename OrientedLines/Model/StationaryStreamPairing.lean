module

public import OrientedLines.Model.LineFormSymmetry
public import OrientedLines.Model.DoublyStochastic

/-! # Skew symmetry of the stationary stream paired with a constant field -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

local notation "μ" => environmentLaw dfix
variable (m : StreamMultipliers dfix (2*Real.pi)) (g : Axis → Environment dfix → ℝ)

noncomputable def stationaryEdges (ω : Environment dfix) (x : Lattice) (j : Axis) : ℝ :=
  g j (translate x ω)

theorem stationaryEdges_gradient (f : EnvL2 dfix) (ω : Environment dfix) :
    stationaryEdges (fun j => gradient j f) ω = grad (stationaryField f ω) := by
  funext x j
  rw [grad_stationaryField]
  rfl

theorem integral_translate_stationary (x : Lattice) (f : Environment dfix → ℝ) :
    (∫ ω, f (translate x ω) ∂μ) = ∫ ω, f ω ∂μ :=
  (measurePreserving_translate x).integral_comp (translateMeasurableEquiv x).measurableEmbedding f

private theorem stationary_product_shift (i j : Axis) (x y : Lattice) :
    (∫ ω, multiplierPlaquette m ω x i j * stationaryEdges g ω (x+y) j ∂μ) =
    ∫ ω, multiplierPlaquette m ω (-y) i j * g j ω ∂μ := by
  rw [← integral_translate_stationary (x+y) (fun ω => multiplierPlaquette m ω (-y) i j * g j ω)]
  simp only [stationaryEdges,multiplierPlaquette,stationaryPlaquette,translate_translate,
    show -y+(x+y) = x by abel]

theorem memLp_stationaryEdges (hg : ∀ j, MemLp (g j) 2 μ) (x : Lattice) (j : Axis) :
    MemLp (fun ω => stationaryEdges g ω x j) 2 μ :=
  (hg j).comp_measurePreserving (measurePreserving_translate x)

private theorem stationary_face_integral (hg : ∀ j, MemLp (g j) 2 μ) (x : Lattice) (i j : Axis) :
    (∫ ω, multiplierPlaquette m ω x i j *
      (stationaryEdges g ω x j + stationaryEdges g ω (x+unit i) j) ∂μ) =
    ∫ ω, (multiplierPlaquette m ω 0 i j + multiplierPlaquette m ω (-unit i) i j) * g j ω ∂μ := by
  have h₁ (z) : Integrable (fun ω => multiplierPlaquette m ω x i j * stationaryEdges g ω z j) μ :=
    (memLp_multiplierPlaquette m x i j).integrable_mul (memLp_stationaryEdges g hg z j)
  have h₂ (z) : Integrable (fun ω => multiplierPlaquette m ω z i j * g j ω) μ :=
    (memLp_multiplierPlaquette m z i j).integrable_mul (hg j)
  have h := stationary_product_shift m g i j x 0
  rw [add_zero,neg_zero] at h
  simp_rw [mul_add,add_mul]
  rw [integral_add (h₁ x) (h₁ (x+unit i)),integral_add (h₂ 0) (h₂ (-unit i)),
    h,stationary_product_shift m g i j x (unit i)]

private theorem integral_stream_stationary (hg : ∀ j, MemLp (g j) 2 μ) (i : Axis) :
    (∫ ω, streamFull (multiplierPlaquette m ω) (stationaryEdges g ω) 0 i ∂μ) =
      ∑ j, (∫ ω, (multiplierPlaquette m ω 0 i j + multiplierPlaquette m ω (-unit i) i j) *
        g j ω ∂μ)/2 := by
  let F := fun x j ω => multiplierPlaquette m ω x i j *
    (stationaryEdges g ω x j + stationaryEdges g ω (x+unit i) j)
  have hI (x : Lattice) (j : Axis) : Integrable (F x j) μ :=
    (memLp_multiplierPlaquette m x i j).integrable_mul
      ((memLp_stationaryEdges g hg x j).add (memLp_stationaryEdges g hg (x+unit i) j))
  change (∫ ω, (∑ j, (F 0 j ω + F (0-unit j) j ω))/4 ∂μ) = _
  rw [integral_div,integral_finsetSum _ (f:=fun j ω => F 0 j ω + F (0-unit j) j ω)
    (fun j _ => (hI 0 j).add (hI (0-unit j) j)),Finset.sum_div]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_add (hI 0 j) (hI (0-unit j) j)]
  unfold F
  rw [stationary_face_integral m g hg 0 i j,stationary_face_integral m g hg (0-unit j) i j]
  ring

theorem integral_streamFull_skew_const (hg : ∀ j, MemLp (g j) 2 μ) (p : Axis → ℝ) :
    (∑ i, p i * ∫ ω, streamFull (multiplierPlaquette m ω) (stationaryEdges g ω) 0 i ∂μ) =
    -∑ j, ∫ ω, streamFull (multiplierPlaquette m ω) (constField p) 0 j * g j ω ∂μ := by
  simp_rw [integral_stream_stationary m g hg,Finset.mul_sum]
  rw [Finset.sum_comm,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hI (i : Axis) : Integrable (fun ω =>
      (multiplierPlaquette m ω 0 j i + multiplierPlaquette m ω (0-unit i) j i)*p i/2 * g j ω) μ := by
    simp_rw [div_eq_mul_inv]
    exact ((((memLp_multiplierPlaquette m 0 j i).add (memLp_multiplierPlaquette m (0-unit i) j i)).mul_const
      (p i)).mul_const (2:ℝ)⁻¹).integrable_mul (hg j)
  simp_rw [streamFull_constField_eq_sum,Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => hI i),← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_neg,← integral_div,← integral_const_mul]
  apply integral_congr_ae
  refine ae_of_all _ fun ω => ?_
  dsimp only
  rw [zero_sub,multiplierPlaquette_antisymm m ω 0 i j,multiplierPlaquette_antisymm m ω (-unit i) i j]
  ring


theorem memLp_gradient (f : EnvL2 dfix) (j : Axis) : MemLp (gradient j f) 2 μ :=
  (Lp.memLp _).ae_eq (coeFn_gradientLp j f)

theorem stationary_gradient_sq (f : EnvL2 dfix) (x : Lattice) (j : Axis) :
    (∫ ω, (grad (stationaryField f ω) x j)^2 ∂μ) = ‖gradientLp j f‖^2 := by
  simp only [grad_stationaryField,stationaryField_apply]
  rw [integral_translate_stationary x (fun ω => (gradient j f ω)^2),l2_norm_sq_eq_integral]
  apply integral_congr_ae
  filter_upwards [coeFn_gradientLp j f] with ω h
  rw [h,Real.norm_eq_abs,sq_abs]

theorem stationary_reference_mixed_energy {a : Axis → ℝ}
    (Ks : ∀ i : OrientedAxis dfix, Cutoff (fun j : {j : Axis // j ≠ i.1} => a j.1) (2*Real.pi))
    (p : Axis → ℝ) :
    let f := referencePotential Ks p
    let u := fun i k => cutLp (Ks i) k
    (∑ j, p j * ∫ ω, streamFull (multiplierPlaquette u ω) (grad (stationaryField f ω)) 0 j ∂μ) =
      ∑ j, a j * ‖gradientLp j f‖^2 := by
  intro f u
  simp_rw [← stationaryEdges_gradient]
  rw [integral_streamFull_skew_const u _ (memLp_gradient f) p,← reference_mixed_energy Ks p]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [coeFn_gradientLp j f,ae_streamFull_multiplierPlaquette u p 0 j] with ω h₁ h₂
  rw [h₂,translate_zero]
  change _ = fullStreamLp u p j ω * gradientLp j f ω
  rw [h₁]

theorem isLineForm_multiplierPlaquette (x : Lattice) (i j : Axis) :
    IsLineForm (fun ω => multiplierPlaquette m ω x i j) :=
  ⟨_,(ae_lineField_streamLineCoeffs m x i j).symm⟩

theorem ae_streamFull_even (G : Environment dfix → Box.EdgeField 3)
    (hG : ∀ x i, IsLineForm (fun ω => G ω x i)) (x : Lattice) (j : Axis) :
    ∀ᵐ ω ∂μ, streamFull (multiplierPlaquette m (reverse ω)) (G (reverse ω)) x j =
      streamFull (multiplierPlaquette m ω) (G ω) x j := by
  filter_upwards [ae_all_iff.2 fun y => ae_all_iff.2 fun i => (hG y i).ae_reverse,
    ae_all_iff.2 fun y => ae_all_iff.2 fun i => ae_all_iff.2 fun k =>
      (isLineForm_multiplierPlaquette m y i k).ae_reverse] with ω h₁ h₂
  rw [streamFull,streamFull]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [h₂ x j k,h₂ (x-unit k) j k,h₁ x k,h₁ (x+unit j) k,h₁ (x-unit k) k,
    h₁ (x-unit k+unit j) k]
  ring

end OrientedLines
