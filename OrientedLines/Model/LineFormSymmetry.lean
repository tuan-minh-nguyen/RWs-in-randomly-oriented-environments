module

public import OrientedLines.Model.ReferenceLineForms
public import OrientedLines.Model.Reversal

/-! # Products of centered line forms and reversal of the environment -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

variable {dfix : ℕ} {S ν : ℝ}

namespace IsLineForm
local notation "μ" => environmentLaw dfix
variable {f g : Environment dfix → ℝ}

theorem mean_zero (hf : IsLineForm f) : ∫ ω, f ω ∂μ = 0 := by
  obtain ⟨a,ha⟩ := hf
  exact (integral_congr_ae ha).trans (integral_lineField_eq_zero a)

theorem memLp_two (hf : IsLineForm f) : MemLp f 2 μ := by
  obtain ⟨a,ha⟩ := hf
  exact (Lp.memLp _).ae_eq ha.symm

theorem product (hf : IsLineForm f) (hg : IsLineForm g) :
    MemLp (fun ω => f ω * g ω) 2 μ ∧
    (∫ ω, (f ω*g ω)^2 ∂μ) ≤ 3 * (∫ ω, (f ω)^2 ∂μ) * (∫ ω, (g ω)^2 ∂μ) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  have hs : (fun ω => (f ω*g ω)^2) =ᵐ[μ] fun ω =>
      (lineField dfix a ω)^2 * (lineField dfix b ω)^2 := by
    filter_upwards [ha,hb] with ω h₁ h₂
    rw [h₁,h₂,mul_pow]
  have hI := ((memLp_lineField_sq a).integrable_mul (memLp_lineField_sq b)).congr hs.symm
  have hm := ((Lp.memLp _).ae_eq ha.symm).1.mul ((Lp.memLp _).ae_eq hb.symm).1
  refine ⟨(memLp_two_iff_integrable_sq hm).mpr hI,?_⟩
  have h₁ : (∫ ω, (f ω)^2 ∂μ) = ‖a‖^2 :=
    (integral_congr_ae (ha.pow_const (2:ℕ))).trans (integral_lineField_sq_eq a)
  have h₂ : (∫ ω, (g ω)^2 ∂μ) = ‖b‖^2 :=
    (integral_congr_ae (hb.pow_const (2:ℕ))).trans (integral_lineField_sq_eq b)
  rw [integral_congr_ae hs,h₁,h₂]
  exact integral_lineField_sq_mul_sq_le a b

private theorem reverse_lineField (a : lp (fun _ : LineIndex dfix => ℝ) 2) :
    ∀ᵐ ω ∂μ, lineField dfix a (reverse ω) = -(lineField dfix a ω) := by
  classical
  let R : EnvL2 dfix →ₗᵢ[ℝ] EnvL2 dfix :=
    Lp.compMeasurePreservingₗᵢ ℝ reverse measurePreserving_reverse
  have hr (k : LineIndex dfix) : R (lineLp k) = -lineLp k := by
    apply Lp.ext
    have hc := Lp.coeFn_compMeasurePreserving (lineLp k) measurePreserving_reverse
    have h₁ := measurePreserving_reverse.quasiMeasurePreserving.ae (memLp_lineVar k 2).coeFn_toLp
    filter_upwards [hc,h₁,(memLp_lineVar k 2).coeFn_toLp,Lp.coeFn_neg (lineLp k)] with ω h g t u
    change (Lp.compMeasurePreserving reverse measurePreserving_reverse (lineLp k)) ω = _
    rw [h,u]
    change lineLp k (reverse ω) = -(lineLp k ω)
    rw [lineLp,g,t,lineVar_reverse]
  have hsum := (lineField dfix).toContinuousLinearMap.hasSum
    (lp.hasSum_single (p := (2 : ℝ≥0∞)) (E := fun _ : LineIndex dfix => ℝ) (by norm_num) a)
  have he : R (lineField dfix a) = -lineField dfix a := by
    have he' := R.toContinuousLinearMap.hasSum hsum
    have hsingle (k : LineIndex dfix) : (lp.single 2 k (a k) : lp (fun _ : LineIndex dfix => ℝ) 2) =
        a k • lp.single 2 k 1 := by
      simpa using (lp.single_smul (E := fun _ : LineIndex dfix => ℝ) 2 k (a k) (1 : ℝ))
    simp only [LinearIsometry.coe_toContinuousLinearMap,hsingle,map_smul,lineField_single,hr,smul_neg] at he' hsum
    exact he'.unique hsum.neg
  have h := Lp.coeFn_compMeasurePreserving (lineField dfix a) measurePreserving_reverse
  change (R (lineField dfix a) : Environment dfix → ℝ) =ᵐ[μ]
    (fun ω => lineField dfix a (reverse ω)) at h
  rw [he] at h
  exact h.symm.trans (Lp.coeFn_neg _)

theorem ae_reverse (hf : IsLineForm f) : ∀ᵐ ω ∂μ, f (reverse ω) = -f ω := by
  obtain ⟨a,ha⟩ := hf
  filter_upwards [measurePreserving_reverse.quasiMeasurePreserving.ae ha,ha,reverse_lineField a]
    with ω h₁ h₂ h₃
  rw [h₁,h₂,h₃]

theorem integral_mul_even (hf : IsLineForm f) (hg : ∀ᵐ ω ∂μ, g (reverse ω) = g ω) :
    ∫ ω, f ω*g ω ∂μ = 0 := by
  have h := integral_reverse (fun ω => f ω*g ω)
  have h' : (fun ω => f (reverse ω)*g (reverse ω)) =ᵐ[μ] fun ω => -(f ω*g ω) := by
    filter_upwards [hf.ae_reverse,hg] with ω h₁ h₂
    rw [h₁,h₂,neg_mul]
  rw [integral_congr_ae h',integral_neg] at h
  linarith

end IsLineForm
end OrientedLines
