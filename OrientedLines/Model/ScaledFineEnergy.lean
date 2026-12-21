module

public import OrientedLines.Model.MeanStep
public import OrientedLines.Model.TrialMeans

/-! # Fine energy for scaled polynomial data -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}

open Matrix MvPolynomial ProbabilityTheory

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- Restoring a scalar multiplier in the normalized datum squares the
multiplier in its quadratic energy. -/
theorem normalized_datum_mul (s : Axis → ℝ) (r : ℝ) (x : Axis ⊕ Axis → ℝ) :
    datumEquiv 3 (Box.normalizationWeight s * (fun i => r*x i)) =
      r • datumEquiv 3 (Box.normalizationWeight s*x) := by
  rw [← map_smul]
  congr 1
  funext i
  change Box.normalizationWeight s i * (r*x i) = r*(Box.normalizationWeight s i*x i)
  ring

theorem dot_mulVec_scaled (M : Matrix (Axis ⊕ Axis) (Axis ⊕ Axis) ℝ)
    (r : ℝ) (x : Axis ⊕ Axis → ℝ) :
    (fun i => r*x i) ⬝ᵥ (M *ᵥ (fun i => r*x i)) = r^2*(x ⬝ᵥ (M *ᵥ x)) := by
  simp only [dotProduct,mulVec]
  simp_rw [show ∀ i j, M i j*(r*x j)=r*(M i j*x j) by intro i j; ring,
    ← Finset.mul_sum]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

/-- A single-cell replacement estimate for the normalized fine response.
The deterministic multiplier is kept outside the approximation error. -/
theorem integral_scaled_fine_energy_le
    (e : ℕ ≃ LineIndex dfix) (m₀ : StreamMultipliers dfix (2*Real.pi))
    (U : Box 3) (hU : 0 < U.volume) {ν V S R : ℝ}
    (hν : 1 ≤ ν) (hV : 0 ≤ V) (hm₀ : ∀ i j, ‖m₀ i j‖^2 ≤ V)
    (s : Axis → ℝ) (a : K → lp (fun _ : LineIndex dfix => ℝ) 2)
    (hA₂ : ∀ k, ‖a k‖^2 ≤ 1) (hR : 1 ≤ R) (hA : ∀ k b, |a k b| ≤ R⁻¹)
    (hcancel : ∀ k (f : ↥U.plaquettes),
      ⟪a k,streamLineCoeffs m₀ f.val.1 f.val.2.1 f.val.2.2⟫=0)
    (hS : 100000000 ≤ S) (hνS : ν ≤ S) (hVS : V ≤ S) (hs : ∀ i, 1 ≤ s i ∧ s i ≤ S)
    (p : (Axis ⊕ Axis) → MvPolynomial K ℝ) (b₀ : ℕ)
    (hp : ∀ i, (p i).totalDegree ≤ 2) (hcoeff : ∀ i, coeffAbsSum (p i) ≤ S^b₀)
    (r : ℝ) (X : Environment dfix → Axis ⊕ Axis → ℝ)
    (hX : ∀ᵐ ω ∂environmentLaw dfix, ∀ i, X ω i =
      r * eval (fun j => lineField dfix (a j) ω) (p i))
    (hcan : U.CanonicalMean hU (show 0 < ν by linarith) m₀ s) :
    let μ := environmentLaw dfix
    let hν₀ : 0 < ν := by linarith
    let δ := U.meanGradientDefect hU hν₀ m₀ s
    δ ≤ 1 →
    let F := fun ω => ‖U.fineResponse hU hν₀ (multiplierPlaquette m₀ ω)
      (datumEquiv 3 (Box.normalizationWeight s * X ω))‖^2
    (∀ i, MemLp (fun ω => X ω i) 4 μ) ∧ Integrable F μ ∧
      (∫ ω,F ω ∂μ) ≤ (1+δ)*(∫ ω,∑ i,(X ω i)^2 ∂μ) +
        r^2*(36*S^(b₀+b₀+1+19802)*R^(-(1:ℝ)/2)) := by
  intro μ hν₀ δ hδ F
  let M := fun ω => U.normalizedCoarseMatrix hU hν₀ (multiplierPlaquette m₀ ω) s
  let N : Matrix (Axis⊕Axis) (Axis⊕Axis) ℝ := fun i j => ∫ ω, M ω i j ∂μ
  let Z := fun (ω : Environment dfix) k => lineField dfix (a k) ω
  let c := fun ω i => eval (Z ω) (p i)
  obtain ⟨hδ₀,hN,hentry⟩ := normalized_mean_matrix_bounds U hU hν₀ m₀ s
    (fun i => zero_lt_one.trans_le (hs i).1) hcan.1 hcan.2
  change 0 ≤ δ at hδ₀
  have hN' (x : Axis⊕Axis→ℝ) : x ⬝ᵥ (N *ᵥ x) ≤ (1+δ)*(∑ i,x i^2) := (hN x).2
  have he (i j) : 1+|N i j| ≤ S^1 := by
    have h := hentry i j
    change |N i j| ≤ 1+δ at h
    rw [pow_one]
    linarith
  have h := abs_integral_normalizedCoarseMatrix_polynomial_sub_mean_le e m₀ U hU
    hν hV hm₀ s a hA₂ (inv_nonneg.mpr (zero_le_one.trans hR)) hA hcancel R 1 S hR
    zero_le_one (by rw [one_div]) hS hνS hVS (by linarith) hs p b₀ 1 hp hcoeff he
  change |(∫ ω,c ω ⬝ᵥ (M ω *ᵥ c ω) ∂μ) -
    (∫ ω,c ω ⬝ᵥ (N *ᵥ c ω) ∂μ)| ≤ _ at h
  have hq (A : Environment dfix → Matrix (Axis⊕Axis) (Axis⊕Axis) ℝ) :
      (∫ ω,X ω ⬝ᵥ (A ω *ᵥ X ω) ∂μ) =
        r^2*(∫ ω,c ω ⬝ᵥ (A ω *ᵥ c ω) ∂μ) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hX] with ω hw
    rw [show X ω = fun i => r*c ω i from funext hw]
    exact dot_mulVec_scaled _ _ _
  have hF : (∫ ω,F ω ∂μ) = (∫ ω,X ω ⬝ᵥ (M ω *ᵥ X ω) ∂μ) := by
    apply integral_congr_ae
    exact Eventually.of_forall fun ω => U.fineResponse_norm_sq_eq hU hν₀ _ s (X ω)
  have hFbound : (∫ ω,F ω ∂μ) ≤ (∫ ω,X ω ⬝ᵥ (N *ᵥ X ω) ∂μ) +
      r^2*(36*S^(b₀+b₀+1+19802)*R^(-(1:ℝ)/2)) := by
    rw [hF,hq M,hq (fun _ => N),← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp h).2]) (sq_nonneg _)
  have hZ (k : K) : HasSubgaussianMGF (fun ω => Z ω k) 1 μ :=
    hasSubgaussianMGF_lineField_unit _ (hA₂ k)
  have hES : Real.exp 2 ≤ S := by
    have hex : Real.exp 2 ≤ 16 := by
      have h : Real.exp (1/2:ℝ) ≤ 2 := by
        have h := Real.exp_bound_div_one_sub_of_interval (x:=1/2) (by norm_num) (by norm_num)
        norm_num at h ⊢
        exact h
      have h' : Real.exp 1 ≤ 4 := by
        rw [show (1:ℝ)=1/2+1/2 by norm_num,Real.exp_add]
        nlinarith [Real.exp_pos (1/2)]
      rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]
      nlinarith [Real.exp_pos 1]
    linarith
  have hX4 (i : Axis⊕Axis) : MemLp (fun ω => X ω i) 4 μ := by
    have h := (lpNorm_polynomial_le_of_subgaussian Z hZ (p i) 2 b₀ 4
      (by decide) (hp i) (by decide) (by linarith : 2≤S) (by norm_num; linarith)
      (by norm_num; nlinarith) hES (hcoeff i)).1
    have hi : MemLp (fun ω => c ω i) 4 μ := by simpa using h
    apply (memLp_congr_ae (show (fun ω => r*c ω i) =ᵐ[μ] (fun ω => X ω i) by
      filter_upwards [hX] with ω hw
      exact (hw i).symm)).mp
    exact hi.const_mul r
  have hX2 (i) : MemLp (fun ω => X ω i) 2 μ :=
    (hX4 i).mono_exponent (by norm_num)
  have hQ : Integrable (fun ω => X ω ⬝ᵥ (N *ᵥ X ω)) μ := by
    simp only [dotProduct,mulVec,mul_sum]
    apply integrable_finsetSum
    intro i _
    apply integrable_finsetSum
    intro j _
    exact (hX2 i).integrable_mul ((hX2 j).const_mul (N i j))
  have hIX : Integrable (fun ω => ∑ i,(X ω i)^2) μ :=
    integrable_finsetSum _ fun i _ => (hX2 i).integrable_sq
  have hbound := integral_mono hQ (hIX.const_mul (1+δ)) (fun ω => hN' (X ω))
  rw [integral_const_mul] at hbound
  refine ⟨hX4,?_,hFbound.trans (add_le_add hbound le_rfl)⟩
  exact (memLp_fineResponse_normalized_two U hU hν₀ m₀ s X hX4).integrable_norm_pow (by norm_num)

end OrientedLines

