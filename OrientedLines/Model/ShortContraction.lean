module

public import OrientedLines.Model.CutoffMaximum

/-! # Contraction at the upper cutoff with the fine normalization -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

/-- Sum of the three normalized adjoint energies at a common cutoff. -/
noncomputable def adjointSum (l : ℕ) (hν : 0 < ν)
    (m : StreamMultipliers dfix (2*Real.pi)) (a : Axis → ℝ) : ℝ :=
  ∑ i : Axis, (dyadicBox l).expectedAdjointEnergy (dyadicBox_pos l) hν
    (multiplierPlaquette m) a (Pi.single i 1) (environmentLaw dfix)

theorem dyadicDefect_nonneg (hd : 0 < dfix) (hν : 0 < ν) (l : ℕ) :
    0 ≤ dyadicDefect hd hν l := by
  have hS := dyadicDiffusivity_pos hd hν l
  have hc := dyadic_canonical hd hν l hS
  exact (normalized_mean_matrix_bounds (dyadicBox l) (dyadicBox_pos l) hν _
    _ (lineWeights_pos dfix hS hν) hc.1 hc.2).1

private theorem sum_adjoint_estimate (l n : ℕ) (hν : 0 < ν)
    (m : StreamMultipliers dfix (2*Real.pi)) (a : Axis → ℝ) {θ C K A δ b t E P : ℝ}
    (hC : 0 < C) (hb : 0 ≤ b) (hδ : 0 ≤ δ)
    (hE : E ≤ K*(δ^2+b+t+δ/ν^2)) (hP : P ≤ (64*(1+A^2)+1)*t)
    (h : ∀ p : Axis → ℝ, (dyadicBox (l+n)).expectedAdjointEnergy (dyadicBox_pos (l+n)) hν
      (multiplierPlaquette m) a p (environmentLaw dfix) ≤
        θ*(dyadicBox l).expectedAdjointEnergy (dyadicBox_pos l) hν
          (multiplierPlaquette m) a p (environmentLaw dfix)+C*(E+P)*(∑ i,p i^2)) :
    adjointSum (l+n) hν m a ≤ θ*adjointSum l hν m a +
      3*C*(K+(64*(1+A^2)+1))*(δ^2+b+t+δ/ν^2) := by
  have h1 : E+P ≤ (K+(64*(1+A^2)+1))*(δ^2+b+t+δ/ν^2) := by
    rw [add_mul]
    have : 0 ≤ δ/ν^2 := by positivity
    exact add_le_add hE (hP.trans (mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)))
  unfold adjointSum
  rw [Finset.mul_sum]
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun (i : Axis) _ => h (Pi.single i 1))
  simp only [Finset.sum_add_distrib] at hh
  refine hh.trans (add_le_add le_rfl ?_)
  have h2 (i : Axis) : ∑ j, ((Pi.single i 1 : Axis → ℝ) j)^2 = 1 := by simp [Pi.single_apply]
  simp only [h2,mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  linarith only [mul_le_mul_of_nonneg_left h1 hC.le]

/-- Proposition 4.1 for the actual cutoff field. Both cubes use cutoff 2^(l+n)
and the same normalization, chosen at scale 2^l. -/
theorem exists_short_adjoint_contraction (hdim : dfix = 2 ∨ dfix = 3)
    (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
    ∃ θ D S₀ : ℝ, 0 < θ ∧ θ < 1 ∧ 0 < D ∧ 1 ≤ S₀ ∧
      ∀ (l n : ℕ) (ν : ℝ) (hν : 3 ≤ ν),
      let hd : 0 < dfix := by omega
      let hν₀ : 0 < ν := by linarith
      let S := dyadicDiffusivity hd hν₀ l
      let δ := dyadicDefect hd hν₀ l
      let a := lineWeights dfix S ν
      let m := dyadicMultipliers dfix (dyadicDiffusivity_pos hd hν₀ l) hν₀ (l+n)
      S₀ ≤ S → dyadicRange dfix c₀ C₀ S ν l → δ ≤ S^(-(1:ℝ)/8) →
      |(n:ℝ)*Real.log 2 - 198*Real.log S| ≤ Real.log 2 →
      adjointSum (l+n) hν₀ m a ≤ θ*adjointSum l hν₀ m a +
        D*(δ^2+meanStepB dfix S ν n+meanStepT dfix S ν+δ/ν^2) := by
  obtain ⟨θ,C,hθ,hθ',hC,hstep⟩ := Box.proposition_4_1 (μ:=environmentLaw dfix) 2 (by norm_num)
  obtain ⟨K,S₀,hK,hS₀,hmom⟩ := exists_dyadic_contraction_moments C₀ c₀ hC₀ hc₀
  obtain ⟨A,_,hmax⟩ := exists_short_maximum_constant (C₀+200) (by positivity)
  refine ⟨θ,3*C*(K+(64*(1+A^2)+1)),max S₀ (Real.exp 128),hθ,hθ',by positivity,
    hS₀.trans (le_max_left _ _),?_⟩
  intro l n ν hν hd hν₀ S δ s m hlarge hrange hδ hh
  have hS : ν ≤ S := dyadicDiffusivity_ge hd hν₀ l
  have hs₀ : 0 < S := hν₀.trans_le hS
  have hd₀ : 0 ≤ δ := dyadicDefect_nonneg hd hν₀ l
  have hlog := Real.log_le_log (Real.exp_pos _) ((le_max_right _ _).trans hlarge)
  rw [Real.log_exp] at hlog
  have hgap : (n:ℝ)*Real.log 2 ≤ 198*Real.log S + Real.log 2 := by linarith [(abs_le.mp hh).2]
  obtain ⟨j,k,N,hdiv,hj,hk,hβ,hratio,hsize⟩ :=
    exists_short_lengths hdim hν hS l n (by linarith [(abs_le.mp hh).1])
  let r := (2^j : ℕ)
  let β := (2^k : ℕ)
  let a := r*2^l
  let ℓ := a*β
  let t := meanStepT dfix S ν
  let b := meanStepB dfix S ν n
  let ε := Real.sqrt (K*(δ^2+b+t+δ/ν^2))
  let U := dyadicBox (l+n)
  let V : Box 3 := ⟨0,fun i => Box.fineCubeCounts β 1 i * a⟩
  have hβ₀ : 0 < β := by unfold β; positivity
  have ha : 0 < a := by unfold a r; positivity
  have hV : 0 < V.volume := V.volume_pos_iff.mpr fun i => by
    change 0 < Box.fineCubeCounts β 1 i * a
    unfold Box.fineCubeCounts
    split <;> positivity
  have hVsize (i : Axis) : V.size i = if i=2 then ℓ/β else ℓ := by
    change Box.fineCubeCounts β 1 i * a = _
    by_cases hi : i = 2
    · simp [hi,Box.fineCubeCounts,ℓ,Nat.mul_div_cancel _ hβ₀]
    · simp [hi,Box.fineCubeCounts,ℓ,mul_comm]
  have hshape : (((∀ i≠(2:Axis),s i=S) ∧ s 2=ν ∧
        Real.sqrt (S/ν)≤(β:ℝ) ∧ (β:ℝ)<2*Real.sqrt (S/ν)) ∨
        (β=1 ∧ ∀ i,s i=S)) := by
    rcases hβ with ⟨hd',hlo,hhi⟩|⟨hd',h1⟩
    · refine Or.inl ⟨fun i hi => ?_,?_,hlo,hhi⟩
      · have hi' : i.val < 2 := by fin_cases i <;> first | decide | exact (hi rfl).elim
        exact if_pos (hi'.trans_eq hd'.symm)
      · simp [s,lineWeights,hd']
    · exact Or.inr ⟨h1,fun i => if_pos (by omega)⟩
  have hc := dyadic_canonical hd hν₀ l hs₀
  obtain ⟨hprob,hrect⟩ := hmom hdim l n N r β hdiv hβ₀ S ν hν hS
    ((le_max_left _ _).trans hlarge) hk hj hgap
    (by push_cast; exact hrange.2) (by push_cast; exact hrange.1) hc hδ
  obtain ⟨hm,hbound⟩ := hrect V hV (fun _ => rfl)
  have ht : 0 < t := lt_of_lt_of_le (by positivity) (meanStepT_bounds hν hS dfix).1
  have hb : 0 ≤ b := by unfold b meanStepB; change 0 ≤ 2*((n:ℝ)*Real.log 2)*ν*t/(Real.pi*S); positivity
  have he : ε^2 = K*(δ^2+b+t+δ/ν^2) := Real.sq_sqrt (by positivity)
  have hdecay := hstep (2^l) a β ℓ (2^(l+n)) ⟨l,rfl⟩ ⟨j+l,by simp [a,r,pow_add]⟩
    ⟨k,rfl⟩ ⟨j+l+k,by simp [ℓ,a,r,β,pow_add]⟩ ⟨l+n,rfl⟩
    (Nat.le_mul_of_pos_left _ (by unfold r; positivity)) le_rfl hsize
    (dyadicBox_pos _) (dyadicBox_pos _) ν S ε hν₀ hS (Real.sqrt_nonneg _)
    (multiplierPlaquette m) (measurable_multiplierPlaquette m) (memLp_multiplierPlaquette m)
    (multiplierPlaquette_antisymm m) translateMeasurableEquiv measurePreserving_translate
    (multiplierPlaquette_shift m) s
  have hM := hmax hdim (l+n) S ν hν hS (short_cutoff_range hν hS hgap hrange.2)
  have hrem := short_contraction_error hν hS hlog (meanStepT_bounds hν hS dfix).1
    (by positivity) hratio (Real.sqrt_nonneg _) hM hprob
  exact sum_adjoint_estimate l n hν₀ m s hC hb hd₀ he.le hrem
    (fun p => hdecay p hshape V hV hVsize hm (hbound.trans he.ge))

end OrientedLines
