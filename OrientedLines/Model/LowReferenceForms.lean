module

public import OrientedLines.Model.LowReferenceMultipliers

/-! # Linear forms supported below the fine cutoff -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}

/-- A line form whose coefficients belong to the low-frequency subspace. -/
def IsLowLineForm (R : ℝ) (f : Environment dfix → ℝ) : Prop :=
  ∃ a : lp (fun _ : LineIndex dfix => ℝ) 2, a ∈ lowLineCoeffs dfix R ∧
    f =ᵐ[environmentLaw dfix] lineField dfix a

namespace IsLowLineForm
local notation "μ" => environmentLaw dfix
variable {R : ℝ} {f g : Environment dfix → ℝ}

theorem zero : IsLowLineForm R (fun _ : Environment dfix => 0) := by
  refine ⟨0,Submodule.zero_mem _,?_⟩
  rw [map_zero]
  exact (Lp.coeFn_zero ℝ 2 μ).symm

theorem const_mul (hf : IsLowLineForm R f) (c : ℝ) : IsLowLineForm R (fun ω => c*f ω) := by
  obtain ⟨a,ha,he⟩ := hf
  refine ⟨c • a,Submodule.smul_mem _ _ ha,?_⟩
  rw [map_smul]
  filter_upwards [he,Lp.coeFn_smul c (lineField dfix a)] with ω h₁ h₂
  rw [h₁,h₂,Pi.smul_apply,smul_eq_mul]

theorem sub (hf : IsLowLineForm R f) (hg : IsLowLineForm R g) :
    IsLowLineForm R (fun ω => f ω-g ω) := by
  obtain ⟨a,ha,he⟩ := hf
  obtain ⟨b,hb,he'⟩ := hg
  refine ⟨a-b,Submodule.sub_mem _ ha hb,?_⟩
  rw [map_sub]
  filter_upwards [he,he',Lp.coeFn_sub (lineField dfix a) (lineField dfix b)] with ω h₁ h₂ h₃
  rw [h₁,h₂,h₃,Pi.sub_apply]

theorem add (hf : IsLowLineForm R f) (hg : IsLowLineForm R g) :
    IsLowLineForm R (fun ω => f ω+g ω) := by
  simpa using hf.sub (hg.const_mul (-1))

theorem finset_sum {J : Type*} (s : Finset J) (f : J → Environment dfix → ℝ)
    (hf : ∀ j ∈ s, IsLowLineForm R (f j)) : IsLowLineForm R (fun ω => ∑ j ∈ s, f j ω) := by
  classical
  choose a ha he using hf
  let b : J → lp (fun _ : LineIndex dfix => ℝ) 2 := fun j => if h : j ∈ s then a j h else 0
  have hb (j : J) (hj : j ∈ s) : b j ∈ lowLineCoeffs dfix R := by
    simpa [b,hj] using ha j hj
  refine ⟨∑ j ∈ s, b j,Submodule.sum_mem _ hb,?_⟩
  rw [map_sum]
  have h (j : J) (hj : j∈s) : f j =ᵐ[μ] lineField dfix (b j) := by
    simpa [b,hj] using he j hj
  filter_upwards [ae_all_iff.2 (fun j : ↥s => h j j.property),
    Lp.coeFn_finsetSum s (fun j => lineField dfix (b j))] with ω h₁ h₂
  rw [h₂,Finset.sum_apply]
  exact Finset.sum_congr rfl fun j hj => h₁ ⟨j,hj⟩

theorem edgeMean (U : Box 3) (F : Environment dfix → Box.EdgeField 3)
    (hF : ∀ x j, IsLowLineForm R (fun ω => F ω x j)) (i : Axis) :
    IsLowLineForm R (fun ω => U.edgeMean (F ω) i) := by
  classical
  unfold Box.edgeMean
  simp_rw [div_eq_mul_inv,mul_comm _ (U.volume:ℝ)⁻¹]
  exact (finset_sum (U.edgeSet i) _ (fun x _ => (hF x i).const_mul _)).const_mul _

/-- Any normalized representative of the same line form is in the same subspace
as long as the scale is nonzero. For a zero form we take the zero representative. -/
theorem normalized_mem (hf : IsLowLineForm R f)
    (v : lp (fun _ : LineIndex dfix => ℝ) 2) (r : ℝ)
    (hzero : r = 0 → v = 0)
    (h : ∀ᵐ ω ∂μ, f ω = r * lineField dfix v ω) :
    v ∈ lowLineCoeffs dfix R := by
  by_cases hr : r = 0
  · rw [hzero hr]
    exact Submodule.zero_mem _
  obtain ⟨a,ha,he⟩ := hf
  have hv : r • v = a := by
    apply (lineField dfix).injective
    rw [map_smul]
    apply Lp.ext
    filter_upwards [h,he,Lp.coeFn_smul r (lineField dfix v)] with ω h₁ h₂ h₃
    rw [h₃,Pi.smul_apply,smul_eq_mul,← h₁,h₂]
  have hv' := Submodule.smul_mem (lowLineCoeffs dfix R) r⁻¹ ha
  rw [← hv,smul_smul,inv_mul_cancel₀ hr,one_smul] at hv'
  exact hv'

end IsLowLineForm
end OrientedLines
