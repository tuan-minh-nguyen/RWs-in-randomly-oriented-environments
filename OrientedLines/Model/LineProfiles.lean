module

public import OrientedLines.Analysis.Profiles
public import OrientedLines.Model.LineStreamResponse

/-! # Fourier profiles of line fields and their coefficient bounds -/

@[expose] public section
namespace OrientedLines
open MeasureTheory Filter Finset Set Analysis Discrete
open scoped ENNReal NNReal Topology RealInnerProductSpace
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} (i : OrientedAxis dfix)
theorem exists_line_profile_expansion
    (e : Fin 2 ≃ {j : Axis // j≠i.1})
    (m : Lp ℂ 2 (torusMeasure {j : Axis // j≠i.1} (2*Real.pi)))
    {R : ℝ} (hR : 1≤R)
    (hm : ∀ᵐ θ ∂torusMeasure {j : Axis // j≠i.1} (2*Real.pi),
      (R⁻¹)^2≤∑ j,‖θ j‖^2 → m θ=0) :
    ∃ g : (ℕ×ℕ×ℕ) → Lp ℂ 2 (torusMeasure {j : Axis // j≠i.1} (2*Real.pi)),
      (∀ a, ∀ᵐ θ ∂torusMeasure {j : Axis // j≠i.1} (2*Real.pi),m θ=0 → g a θ=0) ∧
      (∀ a,‖g a‖≤((1:ℝ)/a.1.factorial/a.2.1.factorial/a.2.2.factorial)*‖m‖) ∧
      (∀ a,‖multiplierLineCoeffs i (g a)‖≤‖g a‖) ∧
      (∀ a b, |multiplierLineCoeffs i (g a) b|≤‖g a‖/R) ∧
      (∀ x : Lattice, (∀ j,|(x j:ℝ)|≤R) →
        HasSum (fun a => (((x (e 0).val:ℝ)/R)^a.1*((x (e 1).val:ℝ)/R)^a.2.1*(0:ℝ)^a.2.2) •
          lineField dfix (multiplierLineCoeffs i (g a)))
          (realPartLp (translateLpC x (multiplierField i m)))) := by
  have hR₀ : 0<R := by linarith
  have hm' : ∀ᵐ θ ∂torusMeasure {j : Axis // j≠i.1} (2*Real.pi),
      m θ≠0 → ∑ j,‖θ j‖^2≤(R⁻¹)^2 := by
    filter_upwards [hm] with θ hθ hne
    exact le_of_not_ge (fun h => hne (hθ h))
  obtain ⟨g,hg,hgn,hs⟩ := exists_torus_profile_expansion e m hR₀ hm'
  refine ⟨g,hg,hgn,?_,?_,?_⟩
  · intro a
    rw [norm_multiplierLineCoeffs]
    exact (norm_realPartLp_le _).trans (norm_multiplierField_le _)
  · intro a b
    apply abs_lowFreq_multiplierLineCoeffs_le_multiplier_norm i hR (g a) _ b
    filter_upwards [hg a,hm] with θ ha hm hθ
    exact ha (hm hθ)
  · intro x hx
    let c := fun a : ℕ×ℕ×ℕ => ((x (e 0).val:ℝ)/R)^a.1*((x (e 1).val:ℝ)/R)^a.2.1*(0:ℝ)^a.2.2
    have h := hs (transversePart i.1 x) (fun j => hx j)
    let H : Lp ℂ 2 (torusMeasure {j : Axis // j≠i.1} (2*Real.pi)) →ₗᵢ[ℂ] lp (fun _ : TorusIndex i.1 => ℂ) 2 :=
      ⟨torusCoeffHom _ _,norm_torusCoeff_eq⟩
    let F := (sliceField i).toContinuousLinearMap.comp H.toContinuousLinearMap
    have hF (v) : F v=multiplierField i v := rfl
    have h' := F.hasSum h
    have h'' := (realPartLp (dfix:=dfix)).hasSum h'
    rw [translateLpC_multiplierField,← hF]
    apply h''.congr_fun
    intro a
    rw [map_smul, hF]
    have hc : ((((transversePart i.1 x (e 0):ℝ)/R:ℝ):ℂ)^a.1 *
        (((transversePart i.1 x (e 1):ℝ)/R:ℝ):ℂ)^a.2.1 * (0:ℂ)^a.2.2) = (c a:ℂ) := by
      simp [c,transversePart]
    rw [hc]
    change c a • lineField dfix (multiplierLineCoeffs i (g a)) = realPartLp (c a • multiplierField i (g a))
    rw [map_smul,lineField_multiplierLineCoeffs]
theorem inner_lineProfile_stream_eq_zero
    (m : StreamMultipliers dfix (2*Real.pi))
    (g : Lp ℂ 2 (torusMeasure {j : Axis // j≠i.1} (2*Real.pi)))
    (R : ℝ)
    (hg : ∀ᵐ θ ∂torusMeasure {j : Axis // j≠i.1} (2*Real.pi),
      (R⁻¹)^2≤∑ j,‖θ j‖^2 → g θ=0)
    (hm : ∀ j k, (torusCoeff (m i j) k).im=0)
    (hs : ∀ j, ∀ᵐ θ ∂torusMeasure {j : Axis // j≠i.1} (2*Real.pi),
      ∑ j,‖θ j‖^2<(R⁻¹)^2 → m i j θ=0)
    (x : Site 3) (k l : Axis) :
    ⟪multiplierLineCoeffs i g,streamLineCoeffs m x k l⟫=0 := by
  apply inner_multiplierLineCoeffs_stream_right_real_eq_zero i m g hm
  intro j
  filter_upwards [hg,hs j] with θ hθ hθ'
  rcases le_or_gt ((R⁻¹)^2) (∑ j,‖θ j‖^2) with h|h
  · exact Or.inl (hθ h)
  · exact Or.inr (hθ' h)
end OrientedLines
