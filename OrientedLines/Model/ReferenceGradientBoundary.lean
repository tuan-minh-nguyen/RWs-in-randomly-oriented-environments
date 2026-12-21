module

public import OrientedLines.Model.ReferenceBoundary

/-! # Mean square error of the gradient cutoff in Lemma 4.6 -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S ν : ℝ}

local notation "μ" => environmentLaw dfix

variable (U : Box 3) (ρ : ℕ) (a : Axis → ℝ) (f : EnvL2 dfix)

noncomputable def referenceGradientErrorLp (x : Lattice) (j : Axis) : EnvL2 dfix :=
  Real.sqrt (a j) • ((U.cubeCutoff ρ (x+unit j)-1) • (transLp (x+unit j) f - transLp x f) +
    (U.cubeCutoff ρ (x+unit j)-U.cubeCutoff ρ x) • transLp x f)

theorem ae_referenceGradientErrorLp (x : Lattice) (j : Axis) :
    referenceGradientErrorLp U ρ a f x j =ᵐ[μ] fun ω => referenceGradientError U ρ a f ω x j := by
  let c := U.cubeCutoff ρ (x+unit j)-1
  let d := U.cubeCutoff ρ (x+unit j)-U.cubeCutoff ρ x
  let g := transLp (x+unit j) f - transLp x f
  filter_upwards [Lp.coeFn_smul (Real.sqrt (a j)) (c • g + d • transLp x f),
    Lp.coeFn_add (c • g) (d • transLp x f),Lp.coeFn_smul c g,Lp.coeFn_smul d (transLp x f),
    Lp.coeFn_sub (transLp (x+unit j) f) (transLp x f),coeFn_transLp x f,coeFn_transLp (x+unit j) f]
    with ω h₁ h₂ h₃ h₄ h₅ h₆ h₇
  change (Real.sqrt (a j) • (c • g + d • transLp x f)) ω = _
  rw [h₁,Pi.smul_apply,h₂,Pi.add_apply,h₃,h₄,Pi.smul_apply,Pi.smul_apply,
    show g ω = _ from h₅,Pi.sub_apply,h₆,h₇,referenceGradientError_eq]
  rfl

theorem memLp_referenceGradientError (x : Lattice) (j : Axis) :
    MemLp (fun ω => referenceGradientError U ρ a f ω x j) 2 μ :=
  (Lp.memLp _).ae_eq (ae_referenceGradientErrorLp U ρ a f x j)

private theorem norm_error_le {c d C : ℝ} (hc : |c| ≤ 1) (hd : |d| ≤ C)
    (v w : EnvL2 dfix) :
    ‖c • v + d • w‖^2 ≤ 2*‖v‖^2 + 2*C^2*‖w‖^2 := by
  have h : ‖c • v + d • w‖ ≤ ‖v‖ + C*‖w‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    exact add_le_add (mul_le_of_le_one_left (norm_nonneg _) hc)
      (mul_le_mul_of_nonneg_right hd (norm_nonneg _))
  refine (pow_le_pow_left₀ (norm_nonneg _) h 2).trans ?_
  nlinarith only [sq_nonneg (‖v‖ - C*‖w‖)]

theorem norm_referenceGradientErrorLp_le {C : ℝ}
    (hη : ∀ x j, |U.cubeCutoff ρ (x+unit j)-U.cubeCutoff ρ x| ≤ C/(ρ:ℝ))
    (ha : ∀ j, 0 < a j) (x : Lattice) (j : Axis) :
    ‖referenceGradientErrorLp U ρ a f x j‖^2 ≤
      2 * (a j * ‖gradientLp j f‖^2) + 2*C^2*(a j * (ρ:ℝ)⁻¹^2 * ‖f‖^2) := by
  have hc : |U.cubeCutoff ρ (x+unit j)-1| ≤ 1 := by
    have h₁ := U.cubeCutoff_le_one ρ (x+unit j)
    have h₂ := U.cubeCutoff_nonneg ρ (x+unit j)
    exact abs_le.mpr (by constructor <;> linarith)
  have h := norm_error_le hc (hη x j) (transLp (x+unit j) f-transLp x f) (transLp x f)
  rw [norm_transLp_forward_sub,(transLp x).norm_map] at h
  rw [referenceGradientErrorLp,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,Real.sq_sqrt (ha j).le]
  exact (mul_le_mul_of_nonneg_left h (ha j).le).trans_eq (by ring)


/-- The estimate at every edge, including the product term in (ref.gradient.cut). -/
theorem reference_gradient_edge_le {C t : ℝ} (hν : 0 < ν) (hS : ν ≤ S)
    (hη : ∀ x j, |U.cubeCutoff ρ (x+unit j)-U.cubeCutoff ρ x| ≤ C/(ρ:ℝ))
    (ht : 0 ≤ t) (ha : ∀ j, 0 < a j) (ha' : ∀ j, a j ≤ S)
    (hgrad : (∑ j, a j * ‖gradientLp j f‖^2) ≤ 2*ν*t/S)
    (hf : S*(ρ:ℝ)⁻¹^2 * ‖f‖^2 ≤ 8*t) (x : Lattice) (j : Axis) :
    (∫ ω, (referenceGradientError U ρ a f ω x j)^2 ∂μ) ≤ (4+16*C^2)*t := by
  have he : (∫ ω, (referenceGradientError U ρ a f ω x j)^2 ∂μ) =
      ‖referenceGradientErrorLp U ρ a f x j‖^2 := by
    rw [l2_norm_sq_eq_integral]
    apply integral_congr_ae
    filter_upwards [ae_referenceGradientErrorLp U ρ a f x j] with ω h
    rw [h,Real.norm_eq_abs,sq_abs]
  rw [he]
  have hg : a j * ‖gradientLp j f‖^2 ≤ 2*t := by
    refine (Finset.single_le_sum (f:=fun i => a i * ‖gradientLp i f‖^2)
      (fun i _ => mul_nonneg (ha i).le (sq_nonneg _)) (mem_univ j)).trans (hgrad.trans ?_)
    rw [div_le_iff₀ (hν.trans_le hS)]
    nlinarith
  have hf' : a j * (ρ:ℝ)⁻¹^2 * ‖f‖^2 ≤ 8*t := by
    exact le_trans (by gcongr; exact ha' j) hf
  refine (norm_referenceGradientErrorLp_le U ρ a f hη ha x j).trans ?_
  linarith only [hg,mul_le_mul_of_nonneg_left hf' (sq_nonneg C)]

/-- Single-band gradient contribution to (reference.boundary). -/
theorem exists_reference_gradient_boundary_constant (d : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (Q : Box 3) (n k : ℕ), (∀ i, Q.size i = n) → 0 < n →
      ∀ (hk : 2 ≤ k) {s v : ℝ} (hs : 0 < s) (hv : 0 < v), v ≤ s →
      (d = 2 ∨ d = 3) → ∀ q : Axis → ℝ, (∑ j, q j^2) ≤ 1 →
      let hr : 0 < (k:ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (show 0 < k by omega))
      let g := referenceCorrector d hs hv hr (2/(k:ℝ)) q
      let D := referenceGradientError Q k (lineWeights d s v) g
      (∫ ω, ‖Q.weightedEdgeRestrict (D ω)‖^2 ∂environmentLaw d) ≤ C * (k:ℝ) / n * meanStepT d s v := by
  obtain ⟨C,hC,hη⟩ := Box.exists_cubeCutoff_difference_bounds
  refine ⟨288*(4+16*C^2),by positivity,?_⟩
  intro Q n k hn hn₀ hk s v hs hv hS hd q hq hr g D
  let b := lineWeights d s v
  let t := meanStepT d s v
  have ht : 0 < t := by unfold t meanStepT; split <;> positivity
  have hk' : 2 ≤ (k:ℝ) := by exact_mod_cast hk
  have hk₀ : 0 < (k:ℝ) := by linarith
  have h := reference_band_variances hs hv hd hS hk' q hq
  rw [← div_eq_mul_inv] at h
  have hb (j) : b j ≤ s := by unfold b lineWeights; split <;> first | exact hS | exact le_rfl
  have hbd := reference_gradient_edge_le Q k b g hv hS
    (fun x => (hη Q k hk₀ x).2.1) ht.le (lineWeights_pos d hs hv) hb h.1 h.2.1
  have he : Real.sqrt ((4+16*C^2)*t)^2 = (4+16*C^2)*t := Real.sq_sqrt (by positivity)
  have hh := Q.integral_edgeInner_boundaryStrip_le n (3*k) hn hn₀ D
    (Real.sqrt ((4+16*C^2)*t))
    (fun e _ => (memLp_referenceGradientError Q k b g e.1 e.2).integrable_sq)
    (fun e he' hne => ae_of_all _ (referenceGradientError_zero Q k (by omega) b g e he' hne))
    (fun e _ => (hbd e.1 e.2).trans_eq he.symm)
  simp_rw [Q.norm_sq_weightedEdgeRestrict]
  refine hh.2.trans ?_
  rw [he]
  have hbdy : ((3*k:ℕ):ℝ)+1 ≤ 4*(k:ℝ) := by push_cast; linarith
  calc
    _ ≤ 72*(4*(k:ℝ))/(n:ℝ)*((4+16*C^2)*t) := by gcongr
    _ = _ := by unfold t; ring

end OrientedLines
