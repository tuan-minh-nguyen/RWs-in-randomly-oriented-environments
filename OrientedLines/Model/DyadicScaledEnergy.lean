module

public import OrientedLines.Model.ScaledBandProjection
public import OrientedLines.Model.WideLowPolynomial

/-! # Fine and projected energies at dyadic cell scales -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}

open Matrix MvPolynomial

/-- The range bound controls the fine cutoff variance by the same fixed
power of the reference parameter as in Lemma 4.4. -/
theorem dyadic_range_log_le {s ν c C : ℝ} {l : ℕ} (d : ℕ)
    (hv : 3 ≤ ν) (hs : ν ≤ s) (hC : 0 ≤ C)
    (hr : dyadicRange d c C s ν l) : Real.log ((2:ℝ)^l) ≤ C*s^2 := by
  have h := hr.2
  split at h
  · have he : s^(3/2:ℝ) = s*Real.sqrt s := by
      rw [show (3/2:ℝ)=1+1/2 by norm_num,Real.rpow_add (by linarith),Real.rpow_one,Real.sqrt_eq_rpow]
    rw [he] at h
    have hh : Real.sqrt ν*(s*Real.sqrt s) ≤ s^2 := by
      calc
        _ ≤ Real.sqrt s*(s*Real.sqrt s) := mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt hs) (mul_nonneg (by linarith) (Real.sqrt_nonneg _))
        _ = s^2 := by rw [← mul_assoc, mul_comm (Real.sqrt s) s, mul_assoc, Real.mul_self_sqrt (by linarith)]; ring
    linarith only [h,mul_le_mul_of_nonneg_left hh hC]
  · linarith

theorem dyadicMultipliers_eq_cutoff (d : ℕ) {s ν : ℝ} (hs : 0 < s) (hv : 0 < ν) (l : ℕ) :
    dyadicMultipliers d hs hv l =
      lineCutoffMultipliers (lineStreamDiagonal d s ν) (lineStreamDiagonal_pos hs hv)
        (inv_pos.mpr (show 0 < (2:ℝ)^l by positivity)) := by
  unfold dyadicMultipliers dyadicStreamCutoff
  congr 1
  rw [inv_pow]

/-- Absorption of the remainders in the fine and projected estimates,
for the same scaled polynomial in both estimates. -/
theorem exists_dyadic_scaled_energy (d : ℕ) (c C Cstar : ℝ) (hc : 0 < c)
    (hC : 0 < C) (hstar : 0 < Cstar) :
    ∃ S₀ H : ℝ, 1 ≤ S₀ ∧ 0 < H ∧
      ∀ {s ν : ℝ} (hs : 0 < s) (hv : 0 < ν) (_hv₃ : 3 ≤ ν) (_hsv : ν ≤ s),
      S₀ ≤ s → ∀ l n : ℕ, dyadicRange d c C s ν l →
      ∀ (Q : Box 3) (hQ : 0 < Q.volume), (∀ i,Q.size i=2^l) →
      let μ := environmentLaw d
      let m₀ := dyadicMultipliers d hs hv l
      let m₁ := dyadicMultipliers d hs hv (l+n)
      let a₀ := lineWeights d s ν
      let δ := Q.meanGradientDefect hQ hv m₀ a₀
      let t := meanStepT d s ν
      Q.CanonicalMean hQ hv m₀ a₀ → δ ≤ 1 → δ ≤ Cstar*meanStepF d s ν →
      ∀ (_e : ℕ ≃ LineIndex d) {K : Type} [Fintype K] [DecidableEq K]
      (a : K → lp (fun _ : LineIndex d => ℝ) 2) (p : (Axis⊕Axis) → MvPolynomial K ℝ),
      (∀ k, ‖a k‖^2≤1) → (∀ k b, |a k b|≤((2:ℝ)^l)⁻¹) →
      (∀ k (q : ↥Q.plaquettes),⟪a k,streamLineCoeffs m₀ q.val.1 q.val.2.1 q.val.2.2⟫=0) →
      (∀ i,(p i).totalDegree≤2) → (∀ i,coeffAbsSum (p i)≤s^3) →
      ∀ (r : ℝ) (X : Environment d → Axis⊕Axis → ℝ),
      (∀ᵐ ω ∂μ, ∀ i,X ω i=r*eval (fun j=>lineField d (a j) ω) (p i)) →
      let F := fun ω=>‖Q.fineResponse hQ hv (multiplierPlaquette m₀ ω)
        (datumEquiv 3 (Box.normalizationWeight a₀*X ω))‖^2
      let G := fun ω=>Q.bandProjectionDatum hQ hv m₀ m₁ a₀ ω (X ω)
      let M := ∫ ω,∑ i,(X ω i)^2 ∂μ
      (∀ i,MemLp (fun ω=>X ω i) 4 μ) ∧ Integrable F μ ∧ Integrable G μ ∧
      (∫ ω,F ω ∂μ)≤(1+δ)*M+36*r^2*t ∧
      (∫ ω,G ω ∂μ)≤H*t*(M+r^2) := by
  obtain ⟨S₁,h₁,habs⟩ := exists_scale_absorption c 1 hc zero_le_one 120000 4
  let S₀ := max S₁ (max 100000000 (Real.pi*(C+Real.log 5)/8))
  let A := 20*Cstar+potentialBoundConstant c
  let H := 12*(405*(Real.exp 3)^2*15*A + (6*Real.exp 3)^2*4)
  have hA : 0 ≤ A := by unfold A potentialBoundConstant; positivity
  refine ⟨S₀,H,h₁.trans (le_max_left _ _),by unfold H; positivity,?_⟩
  intro s ν hs hv hv₃ hsv hlarge l n hr Q hQ hsize μ m₀ m₁ a₀ δ t hcan hδ hδf
    e K _ _ a p ha ha' hcancel hp hp' r X hX F G M
  have hs₁ : 1 ≤ s := by linarith
  let R : ℕ := 2^l
  let L : ℝ := 2^(l+n)
  let S := s^4
  have hR : 1 ≤ R := by
    have : 0 < R := by unfold R; positivity
    omega
  have hR' : 1 ≤ (R:ℝ) := by exact_mod_cast hR
  have hRL : (R:ℝ) ≤ L := by
    unfold R L
    push_cast
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  have hsS : s ≤ S := by unfold S; exact le_self_pow₀ hs₁ (by decide)
  have hS : 100000000 ≤ S :=
    ((le_max_left _ _).trans ((le_max_right _ _).trans hlarge)).trans hsS
  have hσ₁ (i j) : 1 ≤ lineStreamDiagonal d s ν i j := by unfold lineStreamDiagonal; split <;> linarith
  have hσs (i j) : lineStreamDiagonal d s ν i j ≤ s := by unfold lineStreamDiagonal; split <;> linarith
  have hbig : Real.pi*(C+Real.log 5)/8 ≤ s :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hlarge)
  have hm (i j) : ‖m₀ i j‖^2 ≤ S := by
    unfold m₀
    rw [dyadicMultipliers_eq_cutoff]
    exact cutoff_multipliers_sq_le_power (lineStreamDiagonal d s ν) hσ₁ hσs hs₁
      (one_le_pow₀ (by norm_num)) hC.le (dyadic_range_log_le d hv₃ hsv hC.le hr) hbig i j
  have hweights (i : Axis) : 1≤a₀ i ∧ a₀ i≤S := by unfold a₀ lineWeights; split <;> constructor <;> linarith
  have hpS (i : Axis⊕Axis) : coeffAbsSum (p i)≤S^3 :=
    (hp' i).trans (pow_le_pow_left₀ hs.le hsS 3)
  have hrange : c*s^(3/2:ℝ)≤1+Real.log (R:ℝ) := by simpa [R] using hr.1
  have hε : S^30000*(R:ℝ)^(-(1:ℝ)/2) ≤ (s^4)⁻¹ := by
    have h := habs s (R:ℝ) ((le_max_left _ _).trans hlarge) hR' hrange
    simpa only [one_mul,S,← pow_mul,show (4:ℕ)*30000=120000 by decide] using h
  have ht₀ := meanStepT_bounds hv₃ hsv d
  have ht : 0 < t := lt_of_lt_of_le (by positivity : 0<(s^2)⁻¹) ht₀.1
  have ht₁ : t ≤ 1 := ht₀.2.2
  have hε' : ∀ j : ℕ, j≤30000 → S^j*(R:ℝ)^(-(1:ℝ)/2) ≤ t := by
    intro j hj
    refine (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith : 1≤S) hj)
      (by positivity : 0≤(R:ℝ)^(-(1:ℝ)/2))).trans (hε.trans ?_)
    exact ((inv_le_inv₀ (by positivity) (by positivity)).mpr
      (pow_le_pow_right₀ hs₁ (by decide : 2≤4))).trans ht₀.1
  have hfine := integral_scaled_fine_energy_le e m₀ Q hQ (show 1≤ν by linarith)
    (show 0≤S by linarith) hm a₀ a ha (one_le_pow₀ (by norm_num) : 1≤(2:ℝ)^l)
    ha' hcancel hS (hsv.trans hsS) le_rfl hweights p 3 hp hpS r X hX hcan hδ
  change (∀ i,MemLp (fun ω=>X ω i) 4 μ) ∧ Integrable F μ ∧
    (∫ ω,F ω ∂μ)≤(1+δ)*M+r^2*(36*S^(3+3+1+19802)*((2:ℝ)^l)^(-(1:ℝ)/2)) at hfine
  have hfg : (∫ ω,F ω ∂μ) ≤ (1+δ)*M+36*r^2*t := by
    refine hfine.2.2.trans (add_le_add le_rfl ?_)
    have h := hε' (3+3+1+19802) (by decide)
    have hh := mul_le_mul_of_nonneg_left h (show 0≤36*r^2 by positivity)
    unfold R at hh
    push_cast at hh
    linarith only [hh]
  have hcut₀ : m₀=lineCutoffMultipliers (lineStreamDiagonal d s ν)
    (lineStreamDiagonal_pos hs hv) (inv_pos.mpr (show 0<(R:ℝ) by positivity)) := by
    unfold m₀ dyadicMultipliers dyadicStreamCutoff R
    congr 1
    push_cast
    rw [inv_pow]
  have hcut₁ : m₁=lineCutoffMultipliers (lineStreamDiagonal d s ν)
    (lineStreamDiagonal_pos hs hv) (inv_pos.mpr (show 0<L by unfold L; positivity)) :=
    dyadicMultipliers_eq_cutoff d hs hv (l+n)
  have hproj := integral_scaled_band_projection_le e Q R hR hsize hQ hc hv₃ hsv hrange L hRL hS hsS
    a ha (by simpa [R] using ha') p 3 hp hpS r X hX
  dsimp only at hproj
  rw [←hcut₀,←hcut₁] at hproj
  have hproj := hproj hm hcancel hcan
  let E := 20*δ/ν+potentialBoundConstant c/s
  change 0≤δ ∧ Integrable G μ ∧ (∫ ω,G ω ∂μ)≤12/ν*
    (405*(Real.exp 3)^2*(9*(∑ i,∫ ω,(X ω i)^2 ∂μ)+
      r^2*(6*S^(3+3+19802)*(R:ℝ)^(-(1:ℝ)/2)))*E+
      (6*Real.exp 3)^2*(r^2*(4*S^(3+3+26402)*(R:ℝ)^(-(1:ℝ)/2)))) at hproj
  have hE : 0 ≤ E := by unfold E potentialBoundConstant; have := hproj.1; positivity
  have hE' : E/ν ≤ A*t := by
    have hd : δ/ν^2 ≤ Cstar*t := by
      refine (div_le_div_of_nonneg_right hδf (sq_nonneg ν)).trans ?_
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left (meanStepF_le_sqrt d hv₃ hsv).2 hstar.le
    have hp := mul_le_mul_of_nonneg_left ht₀.2.1 (show 0≤potentialBoundConstant c by unfold potentialBoundConstant; positivity)
    calc
      _ = 20*(δ/ν^2)+potentialBoundConstant c*(ν*s)⁻¹ := by unfold E; ring
      _ ≤ 20*(Cstar*t)+potentialBoundConstant c*t := add_le_add (mul_le_mul_of_nonneg_left hd (by norm_num)) hp
      _ = _ := by unfold A; ring
  have hM : 0 ≤ M := integral_nonneg fun ω=>Finset.sum_nonneg fun _ _=>sq_nonneg _
  have hsum : (∑ i,∫ ω,(X ω i)^2 ∂μ)=M :=
    (integral_finsetSum _ (fun i _ => ((hfine.1 i).mono_exponent (by norm_num : (2:ℝ≥0∞)≤4)).integrable_sq)).symm
  rw [hsum] at hproj
  have hmain := hproj.2.2
  refine ⟨hfine.1,hfine.2.1,hproj.2.1,hfg,hmain.trans ?_⟩
  have hε₁ := hε' (3+3+19802) (by decide)
  have hε₂ := hε' (3+3+26402) (by decide)
  have hleft : 9*M+r^2*(6*S^(3+3+19802)*(R:ℝ)^(-(1:ℝ)/2)) ≤ 15*(M+r^2) := by
    have h := mul_le_mul_of_nonneg_left (hε₁.trans ht₁) (show 0≤6*r^2 by positivity)
    nlinarith only [h,hM,sq_nonneg r]
  have hright : r^2*(4*S^(3+3+26402)*(R:ℝ)^(-(1:ℝ)/2))/ν ≤ 4*t*(M+r^2) := by
    calc
      _ ≤ r^2*(4*S^(3+3+26402)*(R:ℝ)^(-(1:ℝ)/2)) := div_le_self (by positivity) (by linarith)
      _ ≤ 4*t*r^2 := by
        have h := mul_le_mul_of_nonneg_left hε₂ (show 0≤4*r^2 by positivity)
        linarith only [h]
      _ ≤ _ := by gcongr; linarith
  calc
    _ = 12*(405*(Real.exp 3)^2*(9*M+r^2*(6*S^(3+3+19802)*(R:ℝ)^(-(1:ℝ)/2)))*(E/ν)+
      (6*Real.exp 3)^2*(r^2*(4*S^(3+3+26402)*(R:ℝ)^(-(1:ℝ)/2))/ν)) := by ring
    _ ≤ 12*(405*(Real.exp 3)^2*(15*(M+r^2))*(A*t)+(6*Real.exp 3)^2*(4*t*(M+r^2))) := by
      gcongr
    _ = _ := by unfold H; ring

end OrientedLines

