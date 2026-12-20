module

public import OrientedLines.Model.StreamBand
public import OrientedLines.Discrete.MeanComparison

/-! # Divergence of the Fourier stream for free directions and parameter changes -/

@[expose] public section

namespace OrientedLines.Discrete
open Finset
variable {d : ℕ}

theorem adjDivFull_streamFull_constField_of_curl
    (κ : Site d → Fin d → Fin d → ℝ)
    (hκ : ∀ x i j,κ x i j = -κ x j i)
    (v : Site d → Fin d → ℝ)
    (hv : ∀ x i,v (x+unit i) i=v x i)
    (hcurl : ∀ x i,(∑ j,(κ x i j-κ (x-unit j) i j)) = -4*v x i)
    (p : Fin d → ℝ) (x : Site d) :
    adjDivFull (streamFull κ (constField p)) x = -4*∑ i,v x i*p i := by
  let h := fun y : Site d=>∑ i,p i*(y i:ℝ)
  have hgrad : grad h=constField p := (constField_eq_grad p).symm
  have hfwd (i : Fin d) : h (x+unit i)-h x=p i := congrFun (congrFun hgrad x) i
  have hback (i : Fin d) : h (x-unit i)-h x= -p i := by
    have hh : h (x-unit i+unit i)-h (x-unit i)=p i := congrFun (congrFun hgrad (x-unit i)) i
    rw [show x-unit i+unit i=x by abel] at hh
    linarith
  have hvback (i : Fin d) : v (x-unit i) i=v x i := by
    have hh := hv (x-unit i) i
    rw [show x-unit i+unit i=x by abel] at hh
    exact hh.symm
  rw [← hgrad,adjDivFull_streamFull_grad_of_curl κ hκ v hcurl h x]
  simp_rw [hfwd,hback,hvback,mul_neg,Finset.sum_neg_distrib]
  ring

theorem streamFull_constField_sub_coeff (κ ℓ : Site d → Fin d → Fin d → ℝ)
    (p : Fin d → ℝ) (x : Site d) (i : Fin d) :
    streamFull (κ-ℓ) (constField p) x i =
      streamFull κ (constField p) x i-streamFull ℓ (constField p) x i := by
  simp_rw [streamFull_constField_eq_sum,← Finset.sum_sub_distrib,Pi.sub_apply]
  apply Finset.sum_congr rfl
  intro j _
  ring

theorem adjDivFull_streamFull_constField_sub_coeff (κ ℓ : Site d → Fin d → Fin d → ℝ)
    (p : Fin d → ℝ) (x : Site d) :
    adjDivFull (streamFull (κ-ℓ) (constField p)) x =
      adjDivFull (streamFull κ (constField p)) x-adjDivFull (streamFull ℓ (constField p)) x := by
  simp_rw [adjDivFull,streamFull_constField_sub_coeff,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro j _
  ring

end OrientedLines.Discrete

namespace OrientedLines.Analysis
open MeasureTheory Filter
open scoped ENNReal NNReal
variable {ι : Type*} [Fintype ι] {T : ℝ} [Fact (0<T)] {σ τ : ι → ℝ}

theorem indicatorLp_eq_of_cutoff_set_eq (K : Cutoff σ T) (K' : Cutoff τ T) (h : K.set=K'.set) :
    indicatorLp K=indicatorLp K' := by
  apply Lp.ext
  filter_upwards [(memLp_indicator_cutoff K).coeFn_toLp,(memLp_indicator_cutoff K').coeFn_toLp] with θ h₁ h₂
  rw [indicatorLp,indicatorLp,h₁,h₂,h]

end OrientedLines.Analysis

namespace OrientedLines
open MeasureTheory Filter Finset Discrete Analysis
open scoped ENNReal NNReal
variable {dfix : ℕ}
local notation "μ" => environmentLaw dfix
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem ae_div_multiplierPlaquette_cutoff_constField
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    (K : ∀ i,Cutoff (σ i) (2*Real.pi)) (p : Axis → ℝ) :
    ∀ᵐ ω ∂μ,∀ x : Lattice,
      adjDivFull (streamFull (multiplierPlaquette (fun i j=>cutLp (K i) j) ω) (constField p)) x =
        -4*∑ i,cutoffFineDrift σ K i (translate x ω)*p i := by
  filter_upwards [ae_cutoff_stream_curl σ K] with ω hω x
  exact adjDivFull_streamFull_constField_of_curl _ hω.1 _ hω.2.1 hω.2.2 p x

theorem ae_div_multiplierPlaquette_cutoff_free
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    (K : ∀ i,Cutoff (σ i) (2*Real.pi)) (p : Axis → ℝ)
    (hp : ∀ i : Axis,(i:ℕ)<dfix → p i=0) :
    ∀ᵐ ω ∂μ,adjDivFull (streamFull (multiplierPlaquette (fun i j=>cutLp (K i) j) ω) (constField p)) 0=0 := by
  filter_upwards [ae_div_multiplierPlaquette_cutoff_constField σ K p] with ω hω
  rw [hω]
  have hsum : ∑ i,cutoffFineDrift σ K i (translate 0 ω)*p i=0 := by
    apply Finset.sum_eq_zero
    intro i _
    by_cases hi : (i:ℕ)<dfix
    · rw [hp i hi,mul_zero]
    · rw [cutoffFineDrift,dif_neg hi,zero_mul]
  rw [hsum,mul_zero]

theorem cutoffFineDrift_eq_of_cutoff_set_eq
    (σ τ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    (K : ∀ i,Cutoff (σ i) (2*Real.pi)) (K' : ∀ i,Cutoff (τ i) (2*Real.pi))
    (h : ∀ i,(K i).set=(K' i).set) (j : Axis) :
    cutoffFineDrift σ K j=cutoffFineDrift τ K' j := by
  funext ω
  unfold cutoffFineDrift
  split_ifs with hj
  · rw [lowFreqDrift,lowFreqDrift,indicatorLp_eq_of_cutoff_set_eq _ _ (h ⟨j,hj⟩)]
  · rfl

theorem streamLineCoeffs_sub (m m' : StreamMultipliers dfix (2*Real.pi)) (x : Site 3) (i j : Axis) :
    streamLineCoeffs (m-m') x i j=streamLineCoeffs m x i j-streamLineCoeffs m' x i j := by
  apply eq_sub_of_add_eq
  rw [← streamLineCoeffs_add,sub_add_cancel]

theorem ae_multiplierPlaquette_sub (m m' : StreamMultipliers dfix (2*Real.pi)) :
    ∀ᵐ ω ∂μ,multiplierPlaquette (m-m') ω=multiplierPlaquette m ω-multiplierPlaquette m' ω := by
  have h (x : Site 3) (i j : Axis) :
      ∀ᵐ ω ∂μ,multiplierPlaquette (m-m') ω x i j=multiplierPlaquette m ω x i j-multiplierPlaquette m' ω x i j := by
    have heq := ae_lineField_streamLineCoeffs (m-m') x i j
    rw [streamLineCoeffs_sub,map_sub] at heq
    filter_upwards [heq,Lp.coeFn_sub (lineField dfix (streamLineCoeffs m x i j))
      (lineField dfix (streamLineCoeffs m' x i j)),ae_lineField_streamLineCoeffs m x i j,
      ae_lineField_streamLineCoeffs m' x i j] with ω h₁ h₂ h₃ h₄
    rw [h₂,Pi.sub_apply,h₃,h₄] at h₁
    exact h₁.symm
  have hh := ae_all_iff.2 (fun x=>ae_all_iff.2 fun i=>ae_all_iff.2 fun j=>h x i j)
  filter_upwards [hh] with ω hω
  funext x i j
  exact hω x i j

/-- The difference between two streams using the same Fourier support has zero
divergence on every constant field. -/
theorem ae_div_multiplierPlaquette_cutoff_change
    (σ τ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    (K : ∀ i,Cutoff (σ i) (2*Real.pi)) (K' : ∀ i,Cutoff (τ i) (2*Real.pi))
    (h : ∀ i,(K i).set=(K' i).set) (p : Axis → ℝ) :
    ∀ᵐ ω ∂μ,adjDivFull (streamFull
      (multiplierPlaquette ((fun i j=>cutLp (K' i) j)-(fun i j=>cutLp (K i) j)) ω) (constField p)) 0=0 := by
  filter_upwards [ae_div_multiplierPlaquette_cutoff_constField σ K p,
    ae_div_multiplierPlaquette_cutoff_constField τ K' p,
    ae_multiplierPlaquette_sub (fun i j=>cutLp (K' i) j) (fun i j=>cutLp (K i) j)] with ω h₁ h₂ h₃
  rw [h₃,adjDivFull_streamFull_constField_sub_coeff,h₂,h₁]
  simp_rw [← cutoffFineDrift_eq_of_cutoff_set_eq σ τ K K' h]
  ring

end OrientedLines
