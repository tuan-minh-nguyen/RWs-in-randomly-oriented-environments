module

public import OrientedLines.Model.MatrixMomentScale
public import OrientedLines.Discrete.UniformPartition

/-! # Lemma 4.5. Moments of the normalized coarse matrix on a rectangle -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

/-- Lemma 4.5, equation (matmom). The fine side is R = 2^l, the upper
cutoff is 2^(l+n), and J i counts the fine cubes along direction i.
We take the length exponent B = 193. The same constants work in both
dimensions and for every real moment order in the stated range. -/
theorem exists_dyadic_rectangle_matrix_moment
    (C₀ c₀ : ℝ) (hC₀ : 0 < C₀) (hc₀ : 0 < c₀) :
    ∃ C S₀ : ℝ, 0 < C ∧ 1 ≤ S₀ ∧ ∀
      {dfix : ℕ} (hdim : dfix = 2 ∨ dfix = 3)
      (U Q : Box 3) (l n R : ℕ) (hdyad : R = 2^l) (hQ : ∀ i, Q.size i = R)
      (J : Axis → ℕ) (hJ : ∀ i, 0 < J i) (hsize : ∀ i, U.size i = J i * R)
      (h01 : J 1 = J 0) (β : ℝ) (hβ : 1 ≤ β) (hrel : (J 2:ℝ)*β = J 0)
      (S ν : ℝ) (hν : 3 ≤ ν) (hS : ν ≤ S) (hlarge : S₀ ≤ S)
      (hβs : β ≤ 2*Real.sqrt S) (hℓ : S^193 ≤ (J 0:ℝ))
      (hRange : if dfix=2 then 1+Real.log (R:ℝ) ≤ C₀*Real.sqrt ν*S^(3/2:ℝ)
        else 1+Real.log (R:ℝ) ≤ C₀*S^2)
      (hRangeLower : c₀*S^(3/2:ℝ) ≤ 1+Real.log (R:ℝ)),
      let μ := environmentLaw dfix
      let hν₀ := (by linarith : 0 < ν)
      let hr : 0 < R := by rw [hdyad]; positivity
      let hU₀ := U.volume_pos_iff.mpr (fun i => by rw [hsize]; exact Nat.mul_pos (hJ i) hr)
      let hQ₀ := Q.volume_pos_iff.mpr (fun i => by rw [hQ]; exact hr)
      let a := fun i : Axis => if i.val < dfix then S else ν
      let σ := lineStreamDiagonal dfix S ν
      let hσ := lineStreamDiagonal_pos (dfix:=dfix) (by linarith : 0 < S) hν₀
      let m₀ := dyadicStreamCutoff σ hσ l
      let m₁ := dyadicStreamCutoff σ hσ (l+n)
      let δ := Q.meanGradientDefect hQ₀ hν₀ m₀ a
      let t := meanStepT dfix S ν
      let b := 2*((n:ℝ)*Real.log 2)*ν*t/(Real.pi*S)
      let Z := fun ω => ‖(U.normalizedCoarseMatrix hU₀ hν₀ (multiplierPlaquette m₁ ω) a - 1
        ).toEuclideanLin.toContinuousLinearMap‖
      Q.CanonicalMean hQ₀ hν₀ m₀ a → δ ≤ 1 → b ≤ 1 →
      ∀ k : ℝ, 2 ≤ k → k ≤ 2*Real.log S →
        MemLp Z (ENNReal.ofReal k) μ ∧ lpNorm Z (ENNReal.ofReal k) μ ≤
          C*k^2*(δ + Real.sqrt b + Real.sqrt (t+δ/ν^2)) := by
  obtain ⟨S₁,hS₁,hTrial⟩ := exists_dyadic_trial_moments (C₀+Real.pi) c₀ (by positivity) hc₀
  obtain ⟨K,hK,hMat⟩ := exists_lpNorm_matrix_of_quadratic (Axis⊕Axis)
  let A := 2*Real.exp 2*Real.sqrt (2*864*Real.pi^2)
  let B := 4*(Real.exp 2)^2*(864*Real.pi^2)
  let C := 82944*(Real.exp 2)^2*Real.pi*Real.log 2
  let d := 8*(Real.exp 2)^2
  let D := 216*(Real.exp 3)^2*(20+potentialBoundConstant c₀)*d*(1+d*(864*Real.pi^2))
  have hA : 0 ≤ A := by unfold A; positivity
  have hB : 0 ≤ B := by unfold B; positivity
  have hC : 0 ≤ C := by unfold C; positivity
  have hD : 0 ≤ D := by unfold D d potentialBoundConstant; positivity
  let W := 2*(3*(3+A+B)+6*(C+D+1)+1)
  refine ⟨K*W,max S₁ (2/c₀),by unfold W; positivity,
    le_trans (by linarith only [hS₁]) (le_max_left _ _),?_⟩
  intro dfix hdim U Q l n R hdyad hQ J hJ hsize h01 β hβ hrel S ν hν hS hlarge hβs hℓ
    hRange hRangeLower μ hν₀ hr hU₀ hQ₀ a σ hσ m₀ m₁ δ t b Z hcan hδ hb k hk hk'
  have hs : 1 ≤ S := by linarith only [hν,hS]
  have hS₀ := hν₀.trans_le hS
  have hR : 2 ≤ R := by
    by_contra! h
    have : R = 1 := by omega
    rw [this,Nat.cast_one,Real.log_one,add_zero] at hRangeLower
    have hpow : S ≤ S^(3/2:ℝ) := Real.self_le_rpow_of_one_le hs (by norm_num)
    have hcs := (div_le_iff₀ hc₀).mp ((le_max_right _ _).trans hlarge)
    linarith only [hcs,hRangeLower,mul_le_mul_of_nonneg_left hpow hc₀.le]
  have hlog := log_dyadic_cutoff_le (dfix:=dfix) (n:=n) hdyad hC₀ hν hS hRange hb
  have hRange' : if dfix=2 then 1+Real.log (R:ℝ) ≤ (C₀+Real.pi)*Real.sqrt ν*S^(3/2:ℝ)
      else 1+Real.log (R:ℝ) ≤ (C₀+Real.pi)*S^2 := by
    by_cases hd : dfix = 2 <;> simp only [hd, ↓reduceIte] at hRange ⊢ <;>
      refine hRange.trans ?_ <;> gcongr <;> exact le_add_of_nonneg_right Real.pi_pos.le
  let P := U.uniformPartition J (fun _ => R) hJ (fun _ => hr) hsize
  have hcell (j : P.Index) (i : Axis) : (P.cell j).size i = R :=
    Partition.uniform_cell_size J (fun _ => R) hJ (fun _ => hr) hsize j i
  have hcorner (j : P.Index) (i : Axis) :
      (P.cell j).corner i = U.corner i + (R:ℤ)*(j i).val := by
    rw [mul_comm]
    rfl
  have heq (j j' : P.Index) : (P.cell j).size = (P.cell j').size :=
    funext fun i => (hcell j i).trans (hcell j' i).symm
  have hℓ' : (R:ℝ)*S^193 ≤ (J 0:ℝ)*R :=
    (mul_le_mul_of_nonneg_left hℓ (Nat.cast_nonneg R)).trans_eq (mul_comm _ _)
  have ha (i : Axis) : 0 < a i := by unfold a; split <;> assumption
  have hδ₀ : 0 ≤ δ := (normalized_mean_matrix_bounds Q hQ₀ hν₀ m₀ a ha hcan.1 hcan.2).1
  have ht := meanStepT_bounds hν hS dfix
  have ht₀ : 0 < t := lt_of_lt_of_le (by positivity : 0 < (S^2)⁻¹) ht.1
  have hb₀ : 0 ≤ b := by unfold b; positivity
  let α := Real.sqrt (t + δ/ν^2)
  have hα : 0 < α := by unfold α; positivity
  have hk₁ : 1 ≤ ENNReal.ofReal k := by
    simpa using ENNReal.ofReal_le_ofReal (show 1 ≤ k by linarith only [hk])
  let M := fun ω => U.normalizedCoarseMatrix hU₀ hν₀ (multiplierPlaquette m₁ ω) a - 1
  have hsym (ω : Environment dfix) (i j : Axis⊕Axis) : M ω i j = M ω j i := by
    unfold M
    rw [Matrix.sub_apply,Matrix.sub_apply,normalizedCoarseMatrix_apply_eq_coarseBil_basis,
      normalizedCoarseMatrix_apply_eq_coarseBil_basis,U.coarseBil_comm]
    simp [Matrix.one_apply,eq_comm]
  obtain ⟨e⟩ := nonempty_lineIndex_equiv_nat (dfix:=dfix) (by omega)
  have hFY := hTrial hdim e P (J 0) (J 2) R hR hcell hcorner rfl h01 rfl β hβ hrel S ν
    hν hS ((le_max_left _ _).trans hlarge) hβs hℓ' hRange' hRangeLower k hk hk' l n hdyad hlog Q hQ
  have hquad := lpNorm_trial_quadratic P hU₀ heq hν₀ hα hk₁ m₀ m₁ a ha
    (T:=C*k*t) (B:=δ + A*Real.sqrt (k*b) + B*(k*b) + 1/S^6)
    (D:=D*k^2*((ν*S)⁻¹+δ/ν^2) + 1/S^6)
    (fun p hp => lpNorm_rectangle_oscillation_le P l n
      (fun j i => (hcell j i).trans hdyad) hν hS hdim p hp hk)
    (fun p q hpq => hFY p q hpq hcan hb)
  have hw := matrix_moment_scale hA hB hC hD hν hS hk hδ₀ hδ hb₀ hb ht.1 ht.2.1 ht.2.2
  have hkw : 0 ≤ W*k^2*(δ+Real.sqrt b+α) := by unfold W; positivity
  have hm := hMat hk₁ hkw M hsym (fun x hx => ⟨(hquad x hx).1,(hquad x hx).2.trans hw⟩)
  refine ⟨hm.1,hm.2.trans_eq ?_⟩
  change K*(W*k^2*(δ+Real.sqrt b+α)) = K*W*k^2*(δ+Real.sqrt b+α)
  ring

end OrientedLines
