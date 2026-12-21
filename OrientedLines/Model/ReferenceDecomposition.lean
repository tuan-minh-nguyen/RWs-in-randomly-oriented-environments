module

public import OrientedLines.Model.ReferenceBand

/-! # Exact dyadic decomposition of the reference fields of Lemma 4.6 -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

private theorem dyadic_indicator_sum {l N : ℕ} (hl : l ≤ N) (v : ℝ) (z : ℂ) :
    (if v ∈ Set.Ioc (((2:ℝ)^N)⁻¹^2) (((2:ℝ)^l)⁻¹^2) then z else 0) =
      ∑ k ∈ Finset.Ioc l N, if v ∈ Set.Ioc (((2:ℝ)^k)⁻¹^2) ((2/2^k)^2) then z else 0 := by
  induction N, hl using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h₁ : ((2:ℝ)^(n+1))⁻¹^2 ≤ ((2:ℝ)^n)⁻¹^2 := by gcongr <;> norm_num
    have h₂ : ((2:ℝ)^n)⁻¹^2 ≤ ((2:ℝ)^l)⁻¹^2 := by gcongr; norm_num
    rw [Finset.sum_Ioc_succ_top hn,← ih,
      show (2:ℝ)/2^(n+1) = (2^n)⁻¹ by rw [pow_succ]; field_simp]
    simp only [Set.mem_Ioc]
    split_ifs <;> (try simp) <;> grind

section
variable {ι : Type*} [Fintype ι] {σ : ι → ℝ} (hσ : ∀ j, 0 < σ j)
  {l N : ℕ} (hl : l ≤ N)

private theorem annulus_indicator_apply {u : ℝ} (hu : 0 < u) (v : ℝ)
    (g : (ι → AddCircle (2*Real.pi)) → ℂ) (θ) :
    (annulusCutoff hσ hu v).set.indicator g θ =
      if (∑ i, ‖θ i‖^2) ∈ Set.Ioc (u^2) (v^2) then g θ else 0 := by
  split
  · exact Set.indicator_of_mem (by assumption) _
  · exact Set.indicator_of_notMem (by assumption) _

include hl in
private theorem inverseCutLp_dyadic :
    inverseCutLp (annulusCutoff hσ (by positivity : 0 < ((2:ℝ)^N)⁻¹) ((2^l)⁻¹)) =
      ∑ k ∈ Finset.Ioc l N,
        inverseCutLp (annulusCutoff hσ (by positivity : 0 < ((2:ℝ)^k)⁻¹) (2/2^k)) := by
  let K := annulusCutoff hσ (by positivity : 0 < ((2:ℝ)^N)⁻¹) ((2^l)⁻¹)
  let B := fun k : ℕ => annulusCutoff hσ (by positivity : 0 < ((2:ℝ)^k)⁻¹) (2/2^k)
  apply Lp.ext
  filter_upwards [(memLp_inverseCutMul K).coeFn_toLp,
    Lp.coeFn_finsetSum (Finset.Ioc l N) (fun k => inverseCutLp (B k)),
    ae_all_iff.2 fun k => (memLp_inverseCutMul (B k)).coeFn_toLp] with θ h₁ h₂ h₃
  change (inverseCutLp K) θ = (∑ k ∈ Finset.Ioc l N, inverseCutLp (B k)) θ
  rw [h₂]
  simp only [Finset.sum_apply,inverseCutLp,h₁,h₃,inverseCutMul,K,B,annulus_indicator_apply]
  exact dyadic_indicator_sum hl _ _

include hl in
private theorem cutLp_dyadic_annulus (j : ι) :
    cutLp (annulusCutoff hσ (by positivity : 0 < ((2:ℝ)^N)⁻¹) ((2^l)⁻¹)) j =
      ∑ k ∈ Finset.Ioc l N,
        cutLp (annulusCutoff hσ (by positivity : 0 < ((2:ℝ)^k)⁻¹) (2/2^k)) j := by
  let K := annulusCutoff hσ (by positivity : 0 < ((2:ℝ)^N)⁻¹) ((2^l)⁻¹)
  let B := fun k : ℕ => annulusCutoff hσ (by positivity : 0 < ((2:ℝ)^k)⁻¹) (2/2^k)
  have h (D : Cutoff σ (2*Real.pi)) :
      cutLp D j =ᵐ[torusMeasure ι (2*Real.pi)] cutMul σ D.set j :=
    (memLp_cutMul σ D.measurableSet' D.bound_pos D.le_denom j 2).coeFn_toLp
  apply Lp.ext
  filter_upwards [h K,Lp.coeFn_finsetSum (Finset.Ioc l N) (fun k => cutLp (B k) j),
    ae_all_iff.2 fun k => h (B k)] with θ h₁ h₂ h₃
  change (cutLp K j) θ = (∑ k ∈ Finset.Ioc l N, cutLp (B k) j) θ
  rw [h₁,h₂]
  simp only [Finset.sum_apply,h₃,cutMul,K,B,annulus_indicator_apply]
  exact dyadic_indicator_sum hl _ _
end

theorem fullStreamLp_sum (s : Finset ℕ) (m : ℕ → StreamMultipliers dfix (2*Real.pi))
    (p : Axis → ℝ) (j : Axis) :
    fullStreamLp (∑ k ∈ s, m k) p j = ∑ k ∈ s, fullStreamLp (m k) p j := by
  have he (i : OrientedAxis dfix) (a b : Axis) :
      familyStreamEntry (∑ k ∈ s, m k) i a b = ∑ k ∈ s, familyStreamEntry (m k) i a b := by
    by_cases h : a = i.1 <;> by_cases h' : b ≠ i.1 <;>
      simp [familyStreamEntry,h,h',Finset.sum_apply]
  have hc (a b : Axis) : complexStreamLp (∑ k ∈ s, m k) a b = ∑ k ∈ s, complexStreamLp (m k) a b := by
    simp only [complexStreamLp,familyStreamCoeff,he,← Finset.sum_sub_distrib,
      Finset.smul_sum,multiplierField_sum]
    rw [Finset.sum_comm]
  simp only [fullStreamLp_eq,hc,map_sum,← Finset.sum_add_distrib,Finset.smul_sum]
  rw [Finset.sum_comm]


variable (d : ℕ) (hs : 0 < S) (hν : 0 < ν) (p : Axis → ℝ)

noncomputable def bandCorrector (k : ℕ) : EnvL2 d :=
  referenceCorrector d hs hν (by positivity : 0 < ((2:ℝ)^k)⁻¹) (2/2^k) p

noncomputable def bandFlux (k : ℕ) (j : Axis) : EnvL2 d :=
  referenceFluxLp (referenceCutoffs d hs hν (by positivity : 0 < ((2:ℝ)^k)⁻¹) (2/2^k))
    (referenceGradientData d S ν p) j

theorem referenceCorrector_sum {l N : ℕ} (hl : l ≤ N) :
    referenceCorrector d hs hν (by positivity : 0 < ((2:ℝ)^N)⁻¹) ((2^l)⁻¹) p =
      ∑ k ∈ Finset.Ioc l N, bandCorrector d hs hν p k := by
  unfold bandCorrector referenceCorrector referencePotential
  rw [Finset.sum_comm (s:=Finset.Ioc l N)]
  refine Finset.sum_congr rfl fun i _ => ?_
  let hσ := lineStreamDiagonal_pos hs hν i
  change _ • ((2:ℝ) • realPartLp (multiplierField i
    (inverseCutLp (annulusCutoff hσ (by positivity : 0 < ((2:ℝ)^N)⁻¹) ((2^l)⁻¹))))) = _
  rw [inverseCutLp_dyadic hσ hl,multiplierField_sum,map_sum,Finset.smul_sum,Finset.smul_sum]
  rfl

theorem referenceFluxLp_sum {l N : ℕ} (hl : l ≤ N) (j : Axis) :
    referenceFluxLp (referenceCutoffs d hs hν (by positivity : 0 < ((2:ℝ)^N)⁻¹) ((2^l)⁻¹))
      (referenceGradientData d S ν p) j =
      ∑ k ∈ Finset.Ioc l N, bandFlux d hs hν p k j := by
  let σ := lineStreamDiagonal d S ν
  let hσ := lineStreamDiagonal_pos (dfix:=d) hs hν
  let m := fun k : ℕ => lineAnnulusMultipliers σ hσ (by positivity : 0 < ((2:ℝ)^k)⁻¹) (2/2^k)
  have he : lineAnnulusMultipliers σ hσ (by positivity : 0 < ((2:ℝ)^N)⁻¹) ((2^l)⁻¹) =
      ∑ k ∈ Finset.Ioc l N, m k := by
    funext i a
    simp only [Finset.sum_apply]
    exact cutLp_dyadic_annulus (hσ i) hl a
  change fullStreamLp (lineAnnulusMultipliers σ hσ (by positivity : 0 < ((2:ℝ)^N)⁻¹) ((2^l)⁻¹))
      (referenceGradientData d S ν p) j +
    lineWeights d S ν j • gradientLp j (referenceCorrector d hs hν
      (by positivity : 0 < ((2:ℝ)^N)⁻¹) ((2^l)⁻¹) p) = _
  rw [he,fullStreamLp_sum,referenceCorrector_sum d hs hν p hl,gradientLp_sum,
    Finset.smul_sum,← Finset.sum_add_distrib]
  rfl

end OrientedLines
