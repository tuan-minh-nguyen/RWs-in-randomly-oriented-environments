module

public import OrientedLines.Model.StationaryStreamPairing
public import OrientedLines.Model.ReferenceLocalStream

/-! # Second moment of the full stream on the stationary gradient -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

local notation "μ" => environmentLaw dfix

private theorem average_sq_le {f g : Environment dfix → ℝ} {A : ℝ}
    (hf : MemLp f 2 μ ∧ (∫ ω, (f ω)^2 ∂μ) ≤ A)
    (hg : MemLp g 2 μ ∧ (∫ ω, (g ω)^2 ∂μ) ≤ A) :
    MemLp (fun ω => (f ω+g ω)/2) 2 μ ∧
      (∫ ω, ((f ω+g ω)/2)^2 ∂μ) ≤ A := by
  have hm : MemLp (fun ω => (f ω+g ω)/2) 2 μ := by
    simp_rw [div_eq_mul_inv]
    exact (hf.1.add hg.1).mul_const _
  refine ⟨hm,?_⟩
  calc
    _ ≤ ∫ ω, ((f ω)^2+(g ω)^2)/2 ∂μ :=
      integral_mono hm.integrable_sq ((hf.1.integrable_sq.add hg.1.integrable_sq).div_const _)
        (fun ω => by dsimp only; nlinarith [sq_nonneg (f ω-g ω)])
    _ ≤ _ := by
      rw [integral_div,integral_add hf.1.integrable_sq hg.1.integrable_sq]
      linarith [hf.2,hg.2]

private theorem axis_sum_sq_le (F : Axis → Environment dfix → ℝ) (A : Axis → ℝ)
    (h : ∀ j, MemLp (F j) 2 μ ∧ (∫ ω, (F j ω)^2 ∂μ) ≤ A j) :
    MemLp (fun ω => ∑ j, F j ω) 2 μ ∧
      (∫ ω, (∑ j, F j ω)^2 ∂μ) ≤ 3 * ∑ j, A j := by
  have hm : MemLp (fun ω => ∑ j, F j ω) 2 μ :=
    memLp_finsetSum _ fun j _ => (h j).1
  have hi (j) : Integrable (fun ω => (F j ω)^2) μ := (h j).1.integrable_sq
  refine ⟨hm,?_⟩
  calc
    _ ≤ ∫ ω, (3:ℝ)*∑ j, (F j ω)^2 ∂μ := by
      apply integral_mono hm.integrable_sq ((integrable_finsetSum _ (fun j _ => hi j)).const_mul _)
      intro ω
      simpa using sq_sum_le_card_mul_sum_sq (s:=univ) (f:=fun j => F j ω)
    _ ≤ _ := by
      rw [integral_const_mul,integral_finsetSum _ (fun j _ => hi j)]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ => (h j).2) (by norm_num)

theorem streamFull_sq_le_of_products (κ : Environment dfix → Lattice → Axis → Axis → ℝ)
    (G : Environment dfix → Box.EdgeField 3) (x : Lattice) (i : Axis) (A : Axis → ℝ)
    (h : ∀ (y z : Lattice) (j : Axis), MemLp (fun ω => κ ω y i j * G ω z j) 2 μ ∧
      (∫ ω, (κ ω y i j * G ω z j)^2 ∂μ) ≤ A j) :
    MemLp (fun ω => streamFull (κ ω) (G ω) x i) 2 μ ∧
      (∫ ω, (streamFull (κ ω) (G ω) x i)^2 ∂μ) ≤ 3 * ∑ j, A j := by
  let T := fun y j ω => (κ ω y i j * G ω y j + κ ω y i j * G ω (y+unit i) j)/2
  have ht (y j) : MemLp (T y j) 2 μ ∧ (∫ ω, (T y j ω)^2 ∂μ) ≤ A j :=
    average_sq_le (h y y j) (h y (y+unit i) j)
  have he (ω) : streamFull (κ ω) (G ω) x i = ∑ j, (T x j ω + T (x-unit j) j ω)/2 := by
    rw [streamFull,Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold T
    ring
  simp_rw [he]
  exact axis_sum_sq_le _ A fun j => average_sq_le (ht x j) (ht (x-unit j) j)

theorem streamFull_gradient_le {a : Axis → ℝ} (ha : ∀ j, 0 < a j)
    (m : StreamMultipliers dfix (2*Real.pi)) {V : ℝ}
    (hm : ∀ x i j, ‖streamLineCoeffs m x i j‖^2 / (a i*a j) ≤ V)
    (f : EnvL2 dfix) (hf : ∀ x j, IsLineForm (fun ω => grad (stationaryField f ω) x j))
    (x : Lattice) (i : Axis) :
    let W := fun ω => streamFull (multiplierPlaquette m ω) (grad (stationaryField f ω)) x i
    MemLp W 2 μ ∧ (∫ ω, (W ω)^2 ∂μ) / a i ≤ 9*V*(∑ j, a j*‖gradientLp j f‖^2) := by
  intro W
  let A := fun j => 3*(V*(a i*a j))*‖gradientLp j f‖^2
  have h (y z : Lattice) (j : Axis) :
      MemLp (fun ω => multiplierPlaquette m ω y i j * grad (stationaryField f ω) z j) 2 μ ∧
      (∫ ω, (multiplierPlaquette m ω y i j * grad (stationaryField f ω) z j)^2 ∂μ) ≤ A j := by
    obtain ⟨h₁,h₂⟩ := (isLineForm_multiplierPlaquette m y i j).product (hf z j)
    have he : (∫ ω, (multiplierPlaquette m ω y i j)^2 ∂μ) = ‖streamLineCoeffs m y i j‖^2 := by
      rw [← integral_lineField_sq_eq]
      apply integral_congr_ae
      filter_upwards [ae_lineField_streamLineCoeffs m y i j] with ω hω
      rw [hω]
      rfl
    rw [he,stationary_gradient_sq] at h₂
    exact ⟨h₁,h₂.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      ((div_le_iff₀ (mul_pos (ha i) (ha j))).mp (hm y i j)) (by norm_num)) (sq_nonneg _))⟩
  obtain ⟨h₁,h₂⟩ := streamFull_sq_le_of_products (multiplierPlaquette m)
    (fun ω => grad (stationaryField f ω)) x i A h
  refine ⟨h₁,(div_le_iff₀ (ha i)).mpr (h₂.trans_eq ?_)⟩
  rw [Finset.mul_sum,Finset.mul_sum,Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold A
  ring

end OrientedLines
