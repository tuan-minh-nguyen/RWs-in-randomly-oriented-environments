module

public import OrientedLines.Model.WideLocalCoefficients
public import OrientedLines.Model.DyadicStream

/-! # Fourier support of finite combinations of line variables -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}

local notation "LC" => lp (fun _ : LineIndex dfix => ℝ) 2

/-- The transverse multiplier is supported in the disk of radius R⁻¹
and its Fourier coefficients are real. -/
def LowMultiplier (R : ℝ) {i : OrientedAxis dfix} (m : TransverseLp i) : Prop :=
  (∀ᵐ θ ∂torusMeasure {j : Axis // j ≠ i.1} (2*Real.pi),
    (R⁻¹)^2 ≤ ∑ j, ‖θ j‖^2 → m θ = 0) ∧
  (∀ k, (torusCoeff m k).im = 0)

namespace LowMultiplier
variable {R : ℝ} {i : OrientedAxis dfix}

theorem zero : LowMultiplier R (0 : TransverseLp i) := by
  refine ⟨?_,?_⟩
  · filter_upwards [Lp.coeFn_zero ℂ 2 (torusMeasure {j : Axis // j ≠ i.1} (2*Real.pi))] with θ hθ _
    exact hθ
  · intro k
    rw [torusCoeff_apply,inner_zero_right]
    rfl

theorem add {m n : TransverseLp i} (hm : LowMultiplier R m) (hn : LowMultiplier R n) :
    LowMultiplier R (m+n) := by
  refine ⟨?_,?_⟩
  · filter_upwards [Lp.coeFn_add m n,hm.1,hn.1] with θ h₁ h₂ h₃ hθ
    rw [h₁,Pi.add_apply,h₂ hθ,h₃ hθ,add_zero]
  · intro k
    rw [torusCoeff_add,lp.coeFn_add,Pi.add_apply,Complex.add_im,hm.2,hn.2,add_zero]

theorem smul (c : ℝ) {m : TransverseLp i} (hm : LowMultiplier R m) :
    LowMultiplier R ((c:ℂ) • m) := by
  refine ⟨?_,?_⟩
  · filter_upwards [Lp.coeFn_smul (c:ℂ) m,hm.1] with θ h₁ h₂ hθ
    rw [h₁,Pi.smul_apply,h₂ hθ,smul_zero]
  · intro k
    rw [torusCoeff_smul,lp.coeFn_smul,Pi.smul_apply,smul_eq_mul,Complex.mul_im,Complex.ofReal_im,hm.2]
    ring

theorem sub {m n : TransverseLp i} (hm : LowMultiplier R m) (hn : LowMultiplier R n) :
    LowMultiplier R (m-n) := by
  simpa only [Complex.ofReal_neg,Complex.ofReal_one,neg_smul,one_smul,sub_eq_add_neg]
    using hm.add (hn.smul (-1))

theorem charMul (z : TorusIndex i.1) {m : TransverseLp i} (hm : LowMultiplier R m) :
    LowMultiplier R (Analysis.charMul z m) := by
  refine ⟨?_,?_⟩
  · filter_upwards [coeFn_charMul z m,hm.1] with θ h₁ h₂ hθ
    rw [h₁,h₂ hθ,mul_zero]
  · intro k
    rw [torusCoeff_charMul]
    exact hm.2 _

theorem finset_sum {J : Type*} (s : Finset J) (m : J → TransverseLp i)
    (hm : ∀ j ∈ s, LowMultiplier R (m j)) :
    LowMultiplier R (∑ j ∈ s, m j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (zero (R:=R) (i:=i))
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj]
    exact (hm j (mem_insert_self _ _)).add (ih (fun k hk => hm k (mem_insert_of_mem hk)))

end LowMultiplier

theorem multiplierLineCoeffs_zero (i : OrientedAxis dfix) :
    multiplierLineCoeffs i (0 : TransverseLp i) = 0 := by
  apply (lineField dfix).injective
  rw [lineField_multiplierLineCoeffs,multiplierField_zero_fixed,map_zero,map_zero]

theorem multiplierLineCoeffs_add (i : OrientedAxis dfix) (m n : TransverseLp i) :
    multiplierLineCoeffs i (m+n) = multiplierLineCoeffs i m + multiplierLineCoeffs i n := by
  apply (lineField dfix).injective
  rw [map_add,lineField_multiplierLineCoeffs,multiplierField_add,map_add,
    lineField_multiplierLineCoeffs,lineField_multiplierLineCoeffs]

theorem multiplierLineCoeffs_smul (i : OrientedAxis dfix) (c : ℝ) (m : TransverseLp i) :
    multiplierLineCoeffs i ((c:ℂ) • m) = c • multiplierLineCoeffs i m := by
  apply (lineField dfix).injective
  rw [map_smul,lineField_multiplierLineCoeffs,multiplierField_smul,realPartLp_real_smul,
    lineField_multiplierLineCoeffs]

/-- The low-frequency subspace of square-summable real line coefficients. -/
noncomputable def lowLineCoeffs (dfix : ℕ) (R : ℝ) :
    Submodule ℝ (lp (fun _ : LineIndex dfix => ℝ) 2) where
  carrier := {a | ∃ m : (i : OrientedAxis dfix) → TransverseLp i,
    (∀ i, LowMultiplier R (m i)) ∧ a = ∑ i, multiplierLineCoeffs i (m i)}
  zero_mem' := by
    exact ⟨fun _ => 0,fun _ => LowMultiplier.zero,by simp [multiplierLineCoeffs_zero]⟩
  add_mem' := by
    rintro a b ⟨m,hm,rfl⟩ ⟨n,hn,rfl⟩
    exact ⟨fun i => m i+n i,fun i => (hm i).add (hn i),
      by simp [multiplierLineCoeffs_add,Finset.sum_add_distrib]⟩
  smul_mem' := by
    rintro c a ⟨m,hm,rfl⟩
    exact ⟨fun i => (c:ℂ) • m i,fun i => (hm i).smul c,
      by rw [Finset.smul_sum]; exact Finset.sum_congr rfl (fun i _ => (multiplierLineCoeffs_smul i c (m i)).symm)⟩

theorem multiplierLineCoeffs_mem_low (R : ℝ) (i : OrientedAxis dfix)
    (m : TransverseLp i) (hm : LowMultiplier R m) :
    multiplierLineCoeffs i m ∈ lowLineCoeffs dfix R := by
  classical
  refine ⟨Pi.single i m,?_,?_⟩
  · intro j
    by_cases h : j = i
    · subst j
      simpa using hm
    · rw [Pi.single_eq_of_ne h]
      exact LowMultiplier.zero
  · rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj,multiplierLineCoeffs_zero]
    · simp

end OrientedLines
