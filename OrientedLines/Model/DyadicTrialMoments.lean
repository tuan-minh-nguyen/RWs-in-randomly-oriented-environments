module

public import OrientedLines.Model.FineEnergyMoments

/-! # Fine and projected energy estimates in Lemma 4.5 at real moment orders -/

@[expose] public section
open MeasureTheory ProbabilityTheory Finset Filter Matrix
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0 < 2 * Real.pi) := ⟨by positivity⟩

private theorem projected_moment_bound {c S ν k b δ r d : ℝ} (hc : 0 < c)
    (hS : 864*(Real.exp 3)^2 ≤ S) (hν : 3 ≤ ν) (hνs : ν ≤ S)
    (hk : 2 ≤ k) (hr : 0 ≤ r) (hrk : r ≤ 2*k) (hb : 0 ≤ b) (hb' : b ≤ 1)
    (hδ : 0 ≤ δ) (hd' : d ≤ 3) :
    let A := 8*(Real.exp 2)^2
    let C := 216*(Real.exp 3)^2*(20+potentialBoundConstant c)*A*(1+A*(864*Real.pi^2))
    let D := 4*(Real.exp 2)^2*r
    4/ν * d * (18*(Real.exp 3)^2 * (4/S^7 +
      (20*δ/ν+potentialBoundConstant c/S) * (D * (1+D*(864*Real.pi^2*b))))) ≤
      C*k^2*((ν*S)⁻¹+δ/ν^2) + 1/S^6 := by
  intro A C D
  have hν₀ : 0 < ν := by linarith
  have hs : 0 < S := hν₀.trans_le hνs
  have hk₀ : 0 < k := by linarith
  have ha : 0 ≤ A := by unfold A; positivity
  have hc₀ : 0 ≤ potentialBoundConstant c := by unfold potentialBoundConstant; positivity
  have hD : 0 ≤ D := by unfold D; positivity
  have hD' : D ≤ A*k := by
    unfold D A
    linarith only [mul_le_mul_of_nonneg_left hrk (sq_nonneg (Real.exp 2))]
  have hW : 1 + D * (864*Real.pi^2*b) ≤ k * (1 + A*(864*Real.pi^2)) := by
    have hw := mul_le_of_le_one_right (show 0 ≤ 864*Real.pi^2 by positivity) hb'
    have h := mul_le_mul hD' hw (by positivity) (by positivity)
    linarith only [h,hk]
  have hE : 20*δ/ν+potentialBoundConstant c/S ≤
      (20+potentialBoundConstant c)*(δ/ν+1/S) := by
    have h := mul_nonneg hc₀ (show 0 ≤ δ/ν by positivity)
    have h' : 0 ≤ 20/S := by positivity
    simp only [div_eq_mul_inv] at h h' ⊢
    linarith only [h,h']
  have hfac : 4/ν*d ≤ 12/ν := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_right (by linarith) hν₀.le
  have herr : 4/ν*d*(18*(Real.exp 3)^2*(4/S^7)) ≤ 1/S^6 := by
    have hf : 4/ν*d ≤ 12 := hfac.trans (div_le_self (by norm_num) (by linarith))
    refine (mul_le_mul_of_nonneg_right hf (by positivity)).trans ?_
    field_simp
    linarith only [hS]
  rw [mul_add,mul_add,add_comm]
  refine add_le_add ?_ herr
  refine (mul_le_mul hfac (mul_le_mul_of_nonneg_left
    (mul_le_mul hE (mul_le_mul hD' hW (by positivity) (by positivity)) (by positivity) (by positivity))
    (by positivity)) (by positivity) (by positivity)).trans_eq ?_
  unfold C
  field_simp
  ring

private theorem fine_moment_bound {S k b δ r : ℝ} (hS : 324 ≤ S) (hk : 2 ≤ k)
    (hr : 0 ≤ r) (hrk : r ≤ 2*k) (hb : 0 ≤ b) :
    δ + 2*Real.exp 2*Real.sqrt r*Real.sqrt (864*Real.pi^2*b) +
      2*(Real.exp 2)^2*r*(864*Real.pi^2*b) + 324/S^7 ≤
    δ + (2*Real.exp 2*Real.sqrt (2*864*Real.pi^2))*Real.sqrt (k*b) +
      (4*(Real.exp 2)^2*(864*Real.pi^2))*(k*b) + 1/S^6 := by
  have hs : 0 < S := by linarith
  have hk₀ : 0 < k := by linarith
  refine add_le_add (add_le_add (add_le_add le_rfl ?_) ?_) ?_
  · rw [mul_assoc (2*Real.exp 2),mul_assoc (2*Real.exp 2),
      ← Real.sqrt_mul hr,← Real.sqrt_mul (by positivity)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact Real.sqrt_le_sqrt ((mul_le_mul_of_nonneg_right hrk (by positivity :
      0 ≤ 864*Real.pi^2*b)).trans_eq (by ring))
  · rw [mul_assoc (2*(Real.exp 2)^2)]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hrk (by positivity :
      0 ≤ 864*Real.pi^2*b)) (by positivity : 0 ≤ 2*(Real.exp 2)^2)).trans_eq (by ring)
  · field_simp
    exact hS

/-- The estimates (moment.fine) and (moment.projection) of Lemma 4.5 for
dyadic cutoffs, with real moment orders. We allow any reference cube Q of
the same size as the cells. The length ratio in the first two directions
is at least the 193rd power of the fine diffusivity. -/
theorem exists_dyadic_trial_moments
    (C₀ c₀ : ℝ) (hC₀ : 0<C₀) (hc₀ : 0<c₀) :
    ∃ S₀ : ℝ, 100000000≤S₀ ∧ ∀
      {dfix : ℕ} (hdim : dfix=2 ∨ dfix=3) (e : ℕ ≃ LineIndex dfix)
      {U : Box 3} (P : Partition U) (M N R : ℕ) (hR : 2≤R)
      (hsize : ∀ k j,(P.cell k).size j=R)
      (hcorner : ∀ k j,(P.cell k).corner j=U.corner j+(R:ℤ)*(k j).val)
      (h0 : (P.grid 0).m=M) (h1 : (P.grid 1).m=M) (h2 : (P.grid 2).m=N)
      (β : ℝ) (hβ : 1≤β) (hrel : (N:ℝ)*β=M)
      (S ν : ℝ) (hν : 3≤ν) (hS : ν≤S) (hlarge : S₀≤S) (hβs : β≤2*Real.sqrt S)
      (hℓ : (R:ℝ)*S^193≤(M:ℝ)*R)
      (hRange : if dfix=2 then 1+Real.log (R:ℝ)≤C₀*Real.sqrt ν*S^(3/2:ℝ)
        else 1+Real.log (R:ℝ)≤C₀*S^2)
      (hRangeLower : c₀*S^(3/2:ℝ)≤1+Real.log (R:ℝ))
      (k : ℝ) (hk : 2 ≤ k) (hk' : k ≤ 2*Real.log S)
      (l n : ℕ) (hdyad : R = 2^l) (hlog : Real.log ((2:ℝ)^(l+n)) ≤ C₀*S^2)
      (Q : Box 3) (hQ : ∀ i, Q.size i = R)
      (p q : Axis → ℝ) (hpq : ∑ i, (p i)^2 + ∑ i, (q i)^2 ≤ 1),
      let μ := environmentLaw dfix
      let hν₀ := (by linarith : 0 < ν)
      let hQ₀ := Q.volume_pos_iff.mpr (fun i => by rw [hQ]; omega)
      let a := fun i : Axis => if i.val < dfix then S else ν
      let σ := lineStreamDiagonal dfix S ν
      let hσ := lineStreamDiagonal_pos (dfix:=dfix) (by linarith : 0 < S) hν₀
      let m₀ := dyadicStreamCutoff σ hσ l
      let m := dyadicStreamCutoff σ hσ (l+n) - m₀
      let δ := Q.meanGradientDefect hQ₀ hν₀ m₀ a
      let b := 2*((n:ℝ)*Real.log 2)*ν*meanStepT dfix S ν/(Real.pi*S)
      let A := 8*(Real.exp 2)^2
      let C := 216*(Real.exp 3)^2*(20+potentialBoundConstant c₀)*A*(1+A*(864*Real.pi^2))
      Q.CanonicalMean hQ₀ hν₀ m₀ a → b ≤ 1 →
      let F := fun ω => (Fintype.card P.Index:ℝ)⁻¹ * (∑ j,
          (P.cell j).shiftedFineEnergy (P.cell_volume_pos j) hν₀ m₀ m a p q ω) -
          (∑ i, (p i)^2 + ∑ i, (q i)^2)
      let Y := fun ω => (Fintype.card P.Index:ℝ)⁻¹ *
        ∑ j, (P.cell j).projectionEnergy (P.cell_volume_pos j) hν₀ m₀ m a p q ω
      (MemLp F (ENNReal.ofReal k) μ ∧ lpNorm F (ENNReal.ofReal k) μ ≤
        δ + (2*Real.exp 2*Real.sqrt (2*864*Real.pi^2))*Real.sqrt (k*b) +
          (4*(Real.exp 2)^2*(864*Real.pi^2))*(k*b) + 1/S^6) ∧
      (MemLp Y (ENNReal.ofReal k) μ ∧ lpNorm Y (ENNReal.ofReal k) μ ≤
        C*k^2*((ν*S)⁻¹+δ/ν^2) + 1/S^6) := by
  obtain ⟨S₁,hS₁,hfine⟩ := exists_cutoff_rectangle_shifted_fine_energy C₀ c₀ hC₀ hc₀ 7 4 (by norm_num)
  obtain ⟨S₂,_,hproj⟩ := exists_cutoff_rectangle_projection C₀ c₀ hC₀ hc₀ 7 4 (by norm_num)
  let S₀ := max (max S₁ S₂) (max (Real.pi*(C₀+Real.log 5)/8) (864*(Real.exp 3)^2))
  refine ⟨S₀,hS₁.trans ((le_max_left _ _).trans (le_max_left _ _)),?_⟩
  intro dfix hdim e U P M N R hR hsize hcorner h0 h1 h2 β hβ hrel S ν hν hS hlarge hβs hℓ
    hRange hRangeLower k hk hk' l n hdyad hlog Q hQ p q hpq μ hν₀ hQ₀ a σ hσ m₀ m δ b A C hcan hb F Y
  obtain ⟨⟨hs₁,hs₂⟩,hbig,hexp⟩ := (show (S₁ ≤ S ∧ S₂ ≤ S) ∧
      Real.pi*(C₀+Real.log 5)/8 ≤ S ∧ 864*(Real.exp 3)^2 ≤ S by
    simpa only [S₀,max_le_iff] using hlarge)
  have hs : 1 ≤ S := by linarith only [hν,hS]
  have hr : 1 ≤ R := by omega
  have hR₁ : 1 ≤ (R:ℝ) := by exact_mod_cast hr
  have hR₀ := zero_lt_one.trans_le hR₁
  let L := (2:ℝ)^(l+n)
  have hRL : (R:ℝ) ≤ L := by
    rw [hdyad]
    push_cast
    exact pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (by omega)
  have hL₀ := hR₀.trans_le hRL
  have hm₀ : dyadicStreamCutoff σ hσ l = lineCutoffMultipliers σ hσ (inv_pos.mpr hR₀) := by
    unfold dyadicStreamCutoff
    congr 1
    rw [hdyad]
    push_cast
    rw [inv_pow]
  have hm₁ : dyadicStreamCutoff σ hσ (l+n) = lineCutoffMultipliers σ hσ (inv_pos.mpr hL₀) := by
    unfold dyadicStreamCutoff L
    congr 1
    rw [inv_pow]
  have hsize' (j : P.Index) : Q.size = (P.cell j).size := funext fun i => by rw [hsize,hQ]
  have hp : ∑ i, (p i)^2 ≤ 1 :=
    le_trans (le_add_of_nonneg_right (sum_nonneg fun _ _ => sq_nonneg _)) hpq
  have hb₀ : 0 ≤ b := by unfold b meanStepT; split <;> positivity
  let V := 864*Real.pi^2*b
  let E := 20*δ/ν + potentialBoundConstant c₀/S
  have hV (j : P.Index) : (∫ ω, ∑ i, ((P.cell j).bandShift m a p ω i)^2 ∂μ) ≤ V :=
    integral_bandShift_dyadic_le (P.cell j) (P.cell_volume_pos j) l n hν hS hdim p hp
  let r := ⌈k⌉₊
  have hkr : k ≤ (r:ℝ) := Nat.le_ceil k
  have hrk : (r:ℝ) ≤ 2*k := by linarith only [Nat.ceil_lt_add_one (by linarith : 0 ≤ k),hk]
  have hr₀ : 2 ≤ r := by exact_mod_cast (hk.trans hkr)
  have hr₁ : (r:ℝ) ≤ 4*Real.log S := by linarith only [hrk,hk']
  have horder : ENNReal.ofReal k ≤ (r:ℝ≥0∞) := by
    simpa only [ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal hkr
  constructor
  · have ha (i : Axis) : 1 ≤ a i := by unfold a; split <;> linarith only [hν,hS]
    have hσ₁ (i j) : 1 ≤ σ i j := ha _
    have hσs (i j) : σ i j ≤ S := by unfold σ lineStreamDiagonal; split <;> linarith only [hS]
    have hm {T : ℝ} (hT : 1 ≤ T) (ht : T ≤ L) (i j) :
        ‖lineCutoffMultipliers σ hσ (inv_pos.mpr (zero_lt_one.trans_le hT)) i j‖ ≤ S^4 := by
      have hc := cutoff_multipliers_sq_le_power σ hσ₁ hσs hs hT hC₀.le
        ((Real.log_le_log (zero_lt_one.trans_le hT) ht).trans hlog) hbig i j
      exact (sq_le_sq₀ (norm_nonneg _) (by positivity : 0 ≤ S^4)).mp
        (hc.trans (le_self_pow₀ (one_le_pow₀ hs) (by norm_num)))
    have hℓ' : (R:ℝ)*S^172 ≤ (M:ℝ)*R := (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hs (by decide : 172 ≤ 193)) hR₀.le).trans hℓ
    have hf := hfine hdim e P M N R hR hsize hcorner h0 h1 h2 β hβ hrel S ν
      (by linarith only [hν]) hS hs₁ hβs hℓ' hRange hRangeLower (one_div_pos.mpr hR₀)
      (r:ℝ) (by exact_mod_cast hr₀) hr₁ L hRL p q hpq
    simp only [one_div,ENNReal.ofReal_natCast] at hf
    have hcent := hf (hm hR₁ hRL) (hm (hR₁.trans hRL) le_rfl)
    have h := lpNorm_shiftedFineEnergy_sub_le P Q hQ₀ hsize' hν₀ m₀ m a
      (fun i => zero_lt_one.trans_le (ha i)) hcan p q hpq (k:=r) (by omega) (V:=V) (ε:=324/S^7) hV
    have ht : MemLp F r μ ∧ lpNorm F r μ ≤ δ +
        2*Real.exp 2*Real.sqrt r*Real.sqrt V + 2*(Real.exp 2)^2*r*V + 324/S^7 := by
      apply h
      unfold m m₀
      rw [hm₀,hm₁]
      exact hcent
    exact lpNorm_le_of_order_le horder ⟨ht.1,ht.2.trans
      (fine_moment_bound (by linarith only [hS₁,hs₁]) hk (by positivity) hrk hb₀)⟩
  · have hpot (T : Box 3) (hT : 0 < T.volume) (ht : ∀ i,T.size i=R) :=
      integral_potentialMass_canonical (dfix:=dfix) T hT R hr ht hc₀ hν hS hRangeLower
    have hcan' := hcan
    unfold m₀ at hcan'
    rw [hm₀] at hcan'
    have hδ : 0 ≤ δ := by
      unfold δ m₀
      rw [hm₀]
      exact (hpot Q hQ₀ hQ hcan').1
    have hE (j : P.Index) :
        (∫ ω, (P.cell j).potentialMass (P.cell_volume_pos j) hν₀ (multiplierPlaquette m₀ ω) a R ∂μ) ≤ E := by
      obtain ⟨hc,he⟩ := Q.canonicalMean_of_size_eq hQ₀ hν₀ m₀ a (P.cell j)
        (P.cell_volume_pos j) (hsize' j) hcan
      unfold E δ
      rw [← he]
      unfold m₀ at hc ⊢
      rw [hm₀] at hc ⊢
      exact (hpot _ _ (hsize j) hc).2
    have ho := hproj hdim e P M N R hR hsize hcorner h0 h1 h2 β hβ hrel S ν hν hS hs₂ hβs hℓ
      hRange hRangeLower r hr₀ hr₁ L hRL hlog p q hpq E V
      (by unfold E potentialBoundConstant; positivity) (by unfold V; positivity)
    let D := 4*(Real.exp 2)^2*r
    have ht : MemLp Y r μ ∧ lpNorm Y r μ ≤ 4/ν * (Fintype.card (OrientedAxis dfix):ℝ) *
        (18*(Real.exp 3)^2*(4/S^7 + E*(D*(1+D*V)))) := by
      unfold Y m m₀
      rw [hm₀,hm₁]
      apply ho
      · unfold m₀ at hE
        rw [hm₀] at hE
        exact hE
      · unfold m m₀ at hV
        rw [hm₀,hm₁] at hV
        exact hV
    have hd : (Fintype.card (OrientedAxis dfix):ℝ) ≤ 3 := by
      exact_mod_cast (Fintype.card_subtype_le (fun i : Axis => (i:ℕ)<dfix))
    exact lpNorm_le_of_order_le horder ⟨ht.1,ht.2.trans
      (projected_moment_bound hc₀ hexp hν hS hk (by positivity) hrk hb₀ hb hδ hd)⟩

end OrientedLines
