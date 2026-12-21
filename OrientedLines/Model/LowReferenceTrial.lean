module

public import OrientedLines.Model.LowReferenceForms

/-! # Fourier support of the admissible reference pair -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}

variable {S ν : ℝ}
variable (d : ℕ) (hs : 0 < S) (hν : 0 < ν) (p q : Axis → ℝ)

theorem lowForm_referenceCorrector {R r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A) (hAR : A ≤ R⁻¹)
    (x : Lattice) :
    IsLowLineForm R (fun ω => stationaryField (referenceCorrector d hs hν hr A q) ω x) := by
  let K := referenceCutoffs d hs hν hr A
  let P := referenceGradientData d S ν q
  let c := ∑ i : OrientedAxis d, P i.1 • ((2:ℝ) • multiplierLineCoeffs i
    (charMul (transversePart i.1 x) (inverseCutLp (K i))))
  have he : lineField d c = transLp x (referenceCorrector d hs hν hr A q) := by
    simp only [c,referenceCorrector,referencePotential,referenceAxisPotential,map_sum,map_smul,
      lineField_multiplierLineCoeffs,← realPartLp_translate,translateLpC_multiplierField]
    rfl
  refine ⟨c,?_,by rw [he]; exact (coeFn_transLp _ _).symm⟩
  apply Submodule.sum_mem
  intro i _
  exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _
    (multiplierLineCoeffs_mem_low R i _
      ((LowMultiplier.inverseCutLp_annulus (lineStreamDiagonal_pos hs hν i) hr hA hAR).charMul _)))

theorem lowForm_referenceFlux {R r A : ℝ} (hr : 0 < r) (hA : 0 ≤ A) (hAR : A ≤ R⁻¹)
    (x : Lattice) (j : Axis) :
    IsLowLineForm R (fun ω => referenceFlux (referenceCutoffs d hs hν hr A)
      (referenceGradientData d S ν p) ω x j) := by
  let K := referenceCutoffs d hs hν hr A
  let P := referenceGradientData d S ν p
  let m := fun i k => cutLp (K i) k
  let c := ∑ i, multiplierLineCoeffs i
    (charMul (transversePart i.1 x) (referenceFluxMultiplier m P j i))
  have he : lineField d c = transLp x (referenceFluxLp K P j) := by
    rw [referenceFluxLp_representation]
    simp only [c,m,map_sum,lineField_multiplierLineCoeffs,← realPartLp_translate,
      translateLpC_multiplierField]
  refine ⟨c,?_,by rw [he]; exact ae_referenceFluxLp K P x j⟩
  apply Submodule.sum_mem
  intro i _
  have hm (i : OrientedAxis d) (k : {j : Axis // j ≠ i.1}) : LowMultiplier R (m i k) :=
    LowMultiplier.cutLp_annulus (lineStreamDiagonal_pos hs hν i) hr hA hAR k
  exact multiplierLineCoeffs_mem_low R i _ ((LowMultiplier.referenceFlux m hm i j P).charMul _)

private theorem dyadic_band_upper {l k : ℕ} (hk : l < k) :
    (2:ℝ)/2^k ≤ ((2:ℝ)^l)⁻¹ := by
  have h : (2:ℝ)^(l+1) ≤ (2:ℝ)^k := pow_le_pow_right₀ (by norm_num) (by omega)
  rw [pow_succ] at h
  rw [div_le_iff₀ (by positivity)]
  apply (le_inv_mul_iff₀ (by positivity : 0 < (2:ℝ)^l)).mpr
  simpa [mul_comm] using h

variable (U : Box 3) (l n : ℕ)

theorem lowForm_referenceCutGradient (k : ℕ) (hk : l < k) (x : Lattice) (j : Axis) :
    IsLowLineForm ((2:ℝ)^l) (fun ω => referenceCutGradient U (2^k) (bandCorrector d hs hν q k) ω x j) := by
  have h := lowForm_referenceCorrector d hs hν q
    (R:=(2:ℝ)^l) (by positivity : 0 < ((2:ℝ)^k)⁻¹) (by positivity : 0 ≤ 2/(2:ℝ)^k) (dyadic_band_upper hk)
  exact ((h (x+unit j)).const_mul (U.cubeCutoff (2^k:ℕ) (x+unit j))).sub
    ((h x).const_mul (U.cubeCutoff (2^k:ℕ) x))

theorem lowForm_trialGradient (x : Lattice) (j : Axis) :
    IsLowLineForm ((2:ℝ)^l) (fun ω => (referenceTrialPair d U l (l+n) hs hν p q ω).1 x j -
      referenceGradientData d S ν p j) := by
  simp only [referenceTrialPair,referenceBoundaryPair,Pi.add_apply,constField,
    Finset.sum_apply,add_sub_cancel_left]
  exact IsLowLineForm.finset_sum _ _ (fun k hk =>
    lowForm_referenceCutGradient d hs hν q U l k (Finset.mem_Ioc.mp hk).1 x j)

theorem lowForm_bandFluxField (k : ℕ) (hk : l < k) (x : Lattice) (j : Axis) :
    IsLowLineForm ((2:ℝ)^l) (fun ω : Environment d => bandFluxField hs hν p k ω x j) := by
  have hr : 0 < ((2:ℝ)^k)⁻¹ := by positivity
  let K := referenceCutoffs d hs hν hr (2/2^k)
  let P := referenceGradientData d S ν p
  obtain ⟨a,ha,he⟩ := lowForm_referenceFlux d hs hν p (R:=(2:ℝ)^l)
    hr (by positivity : 0 ≤ 2/(2:ℝ)^k) (dyadic_band_upper hk) x j
  exact ⟨a,ha,((ae_referenceFluxLp K P x j).trans
    (coeFn_transLp x (referenceFluxLp K P j))).symm.trans he⟩

theorem lowForm_referenceCutFlux {R : ℝ} (V : Environment dfix → Box.EdgeField 3)
    (hV : ∀ x j, IsLowLineForm R (fun ω => V ω x j)) (W : Box 3) (x : Lattice) (i : Axis) :
    IsLowLineForm R (fun ω => referenceCutFlux W (V ω) x i) := by
  obtain ⟨c,hc⟩ := referenceCutFlux_linear_combination W x i
  simp_rw [hc]
  exact IsLowLineForm.finset_sum _ _ (fun e _ => (hV e.val.1 e.val.2).const_mul (c e))

theorem lowForm_trialFlux (x : Lattice) (j : Axis) :
    IsLowLineForm ((2:ℝ)^l) (fun ω => (referenceTrialPair d U l (l+n) hs hν p q ω).2 x j -
      Real.sqrt (lineWeights d S ν j) * q j) := by
  simp only [referenceTrialPair,referenceBoundaryPair,Pi.add_apply,constField,
    Finset.sum_apply,add_sub_cancel_left]
  exact IsLowLineForm.finset_sum _ _ (fun k hk =>
    lowForm_referenceCutFlux _ (lowForm_bandFluxField d hs hν p l k (Finset.mem_Ioc.mp hk).1) U x j)

theorem lowForm_referenceStream (x : Lattice) (i j : Axis) :
    IsLowLineForm ((2:ℝ)^l) (fun ω => multiplierPlaquette (referenceStream d hs hν l n) ω x i j) := by
  let m := referenceStream d hs hν l n
  have hm (a : OrientedAxis d) (j : {j : Axis // j ≠ a.1}) :
      LowMultiplier ((2:ℝ)^l) (m a j) :=
    LowMultiplier.cutLp_annulus (lineStreamDiagonal_pos hs hν a)
      (by positivity : 0 < ((2:ℝ)^(l+n))⁻¹) (by positivity) le_rfl j
  exact ⟨streamLineCoeffs m x i j,streamLineCoeffs_mem_low m hm x i j,
    (ae_lineField_streamLineCoeffs m x i j).symm⟩

end OrientedLines
