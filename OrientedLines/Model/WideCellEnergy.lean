module

public import OrientedLines.Model.DyadicScaledEnergy

/-! # Volume-weighted fine and projected energies in Lemma 4.6 -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}

open Matrix
open LocalQuadratic

/-- Both of the response estimates in Step 5, for the normalized data of
the admissible reference pair on the actual partition. -/
theorem wide_cell_energy (d : ℕ) (hd : d=2 ∨ d=3) (c C Cstar : ℝ)
    (hc : 0 < c) (hC : 0 < C) (hstar : 0 < Cstar) :
    ∃ S₀ H : ℝ, 1 ≤ S₀ ∧ 0 < H ∧ ∀ (U : Box 3) (P : Partition U) (l n : ℕ),
      (∀ i,U.size i=2^(l+n)) → (∀ k i,(P.cell k).size i=2^l) →
      ∀ {s ν : ℝ} (hs : 0 < s) (hv : 0 < ν), 3 ≤ ν → ν ≤ s → S₀ ≤ s →
      dyadicRange d c C s ν l → (n:ℝ)*Real.log 2 ≤ wideGap d s →
      let μ := environmentLaw d
      let m₀ := dyadicMultipliers d hs hv l
      let m₁ := dyadicMultipliers d hs hv (l+n)
      let a₀ := lineWeights d s ν
      let δ := (dyadicBox l).meanGradientDefect (dyadicBox_pos l) hv m₀ a₀
      let b := meanStepB d s ν n
      let t := meanStepT d s ν
      (dyadicBox l).CanonicalMean (dyadicBox_pos l) hv m₀ a₀ →
      δ ≤ Cstar*meanStepF d s ν → δ ≤ 1 →
      ∀ p q : Axis → ℝ, (∑ i,p i^2)+(∑ i,q i^2) ≤ 1 →
      let F := referenceLocalGradient d hs hv l n U p q
      let G := referenceLocalResidual d hs hv l n U p q
      let X := fun k => cellDatum F G (P.cell k)
      let Y := fun k ω => ‖(P.cell k).fineResponse (P.cell_volume_pos k) hv
        (multiplierPlaquette m₀ ω) (datumEquiv 3 (Box.normalizationWeight a₀*X k ω))‖^2
      let D := fun k ω => (P.cell k).bandProjectionDatum (P.cell_volume_pos k) hv m₀ m₁ a₀ ω (X k ω)
      let w := fun k => ((P.cell k).volume:ℝ)/U.volume
      (∀ k,Integrable (Y k) μ ∧ Integrable (D k) μ) ∧
      (∑ k,w k*(∫ ω,Y k ω ∂μ)) ≤ Sum.elim p q ⬝ᵥ (referenceMatrix d b *ᵥ Sum.elim p q) +
        H*(b^2+Real.sqrt t) ∧
      (∑ k,w k*(∫ ω,D k ω ∂μ)) ≤ H*t := by
  classical
  obtain ⟨S₁,H₁,hs₁,hH₁,he⟩ := exists_dyadic_scaled_energy d c C Cstar hc hC hstar
  obtain ⟨A,K,_,hK,hcoef⟩ := wide_local_coefficients d hd c C hc
  obtain ⟨B,hB,hmom⟩ := wide_local_square d hd c C hc
  let M := 2+2*B
  let S₀ := max S₁ (max ((2/c)^2) (16^4))
  let H := B+2*Cstar*M+36*K+H₁*(M+K)
  have hM : 0 < M := by unfold M; positivity
  refine ⟨S₀,H,hs₁.trans (le_max_left _ _),by unfold H; positivity,?_⟩
  intro U P l n hn hsize s ν hs hv hv₃ hsv hlarge hr hh μ m₀ m₁ a₀ δ b t hcan hδf hδ p q hpq F G X Y D w
  have hlarge' : max ((2/c)^2) (16^4) ≤ s := (le_max_right _ _).trans hlarge
  obtain ⟨hpoly,hR⟩ := hcoef U P l n hn hsize hs hv hv₃ hsv hlarge' hr hh p q hpq
  let r := fun k => cellScale A (X k)
  change (∑ k,w k*(r k)^2) ≤ K at hR
  obtain ⟨hX,_,hX'⟩ := hmom U P l n hn hsize hs hv hv₃ hsv hlarge' hr hh p q hpq
  let Z := Sum.elim p q ⬝ᵥ (referenceMatrix d b *ᵥ Sum.elim p q)
  let J := fun k => ∫ ω,∑ i,X k ω i^2 ∂μ
  have hJ : (∑ k,w k*J k)≤Z+B*(b^2+Real.sqrt t) := hX
  have hJ' : (∑ k,w k*J k)≤M := hX.trans hX'
  have hJ₀ (k) : 0≤J k := integral_nonneg fun ω=>Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hw (k) : 0≤w k := by unfold w; positivity
  have hδ₀ : 0≤δ := (normalized_mean_matrix_bounds (dyadicBox l) (dyadicBox_pos l) hv m₀ a₀
    (lineWeights_pos d hs hv) hcan.1 hcan.2).1
  have ht₀ := meanStepT_bounds hv₃ hsv d
  have ht : 0 < t := lt_of_lt_of_le (by positivity : 0<(s^2)⁻¹) ht₀.1
  have ht' : t≤Real.sqrt t := by
    have h := Real.sqrt_le_one.mpr ht₀.2.2
    change Real.sqrt t≤1 at h
    nlinarith only [Real.sq_sqrt ht.le,mul_le_of_le_one_right (Real.sqrt_nonneg t) h]
  have hd' : 0<d := by omega
  let e := (nonempty_lineIndex_equiv_nat hd').some
  have hcell (k : P.Index) : Integrable (Y k) μ ∧ Integrable (D k) μ ∧
      (∫ ω,Y k ω ∂μ)≤(1+δ)*J k+36*(r k)^2*t ∧
      (∫ ω,D k ω ∂μ)≤H₁*t*(J k+(r k)^2) := by
    let Q := P.cell k
    have hQ := P.cell_volume_pos k
    obtain ⟨hc,hd₁⟩ := (dyadicBox l).canonicalMean_of_size_eq (dyadicBox_pos l) hv m₀ a₀ Q hQ
      (funext fun i=> (hsize k i).symm) hcan
    change Q.meanGradientDefect hQ hv m₀ a₀=δ at hd₁
    obtain ⟨_,a,f,ha,ha',hcancel,hp,hp',h⟩ := HasScaledPolynomial.low hQ (hpoly k)
    have h' := he hs hv hv₃ hsv ((le_max_left _ _).trans hlarge) l n hr Q hQ (hsize k)
      hc (hd₁.trans_le hδ) (hd₁.trans_le hδf) e a f ha ha'
      (fun j x=>hcancel j x.val.1 x.val.2.1 x.val.2.2) hp hp' (r k) (X k) h
    change (∀ i,MemLp (fun ω => X k ω i) 4 μ) ∧ Integrable (Y k) μ ∧ Integrable (D k) μ ∧
      (∫ ω,Y k ω ∂μ)≤(1+Q.meanGradientDefect hQ hv m₀ a₀)*J k+36*(r k)^2*t ∧
      (∫ ω,D k ω ∂μ)≤H₁*t*(J k+(r k)^2) at h'
    rw [hd₁] at h'
    exact h'.2
  refine ⟨fun k=>⟨(hcell k).1,(hcell k).2.1⟩,?_,?_⟩
  · have hsum : (∑ k,w k*(∫ ω,Y k ω ∂μ))≤(1+δ)*(∑ k,w k*J k)+36*(∑ k,w k*(r k)^2)*t := by
      refine (Finset.sum_le_sum (fun k _=>mul_le_mul_of_nonneg_left (hcell k).2.2.1 (hw k))).trans_eq ?_
      simp_rw [mul_add,Finset.sum_add_distrib]
      congr 1
      · rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun k _=>by ring
      · rw [Finset.mul_sum,Finset.sum_mul]
        exact Finset.sum_congr rfl fun k _=>by ring
    have hd₂ : δ ≤ 2*Cstar*Real.sqrt t := hδf.trans
      ((mul_le_mul_of_nonneg_left (meanStepF_le_sqrt d hv₃ hsv).1 hstar.le).trans_eq (by ring))
    have hh₁ := mul_le_mul_of_nonneg_left hJ' hδ₀
    have hh₂ := mul_le_mul_of_nonneg_right hd₂ hM.le
    have hh₃ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR (by norm_num : 0≤(36:ℝ))) ht.le
    have hh₄ := mul_le_mul_of_nonneg_left ht' (show 0≤36*K by positivity)
    have hh₅ := mul_le_mul_of_nonneg_left (show Real.sqrt t≤b^2+Real.sqrt t from le_add_of_nonneg_left (sq_nonneg b)) (show 0≤2*Cstar*M+36*K by positivity)
    have hh₆ := mul_nonneg (show 0≤H₁*(M+K) by positivity) (show 0≤b^2+Real.sqrt t by positivity)
    unfold H
    linarith only [hsum,hJ,hh₁,hh₂,hh₃,hh₄,hh₅,hh₆]
  · refine (Finset.sum_le_sum (fun k _=>mul_le_mul_of_nonneg_left (hcell k).2.2.2 (hw k))).trans ?_
    have hh : (∑ k,w k*(H₁*t*(J k+(r k)^2)))=H₁*t*((∑ k,w k*J k)+(∑ k,w k*(r k)^2)) := by
      rw [←Finset.sum_add_distrib,Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _=>by ring
    rw [hh]
    refine (mul_le_mul_of_nonneg_left (add_le_add hJ' hR) (by positivity : 0≤H₁*t)).trans ?_
    have hh := mul_nonneg (show 0≤B+2*Cstar*M+36*K by positivity) ht.le
    unfold H
    linarith only [hh]

end OrientedLines

