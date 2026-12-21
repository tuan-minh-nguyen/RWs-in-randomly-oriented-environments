module

public import OrientedLines.Model.LargeIterationScale

/-! # Successive scales in the large-rate iteration -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}


/-- The range and defect bound imposed at every selected dyadic length. -/
def largeIterationRange (hd : 0<dfix) {v : ℝ} (hv : 0<v) (Cstar : ℝ) (l : ℕ) : Prop :=
  let s := dyadicDiffusivity hd hv l
  4*s^(3/2:ℝ)≤Real.log ((2:ℝ)^l) ∧
  Real.log ((2:ℝ)^l)≤2*iterationHeight dfix s v ∧
  dyadicDefect hd hv l≤Cstar*meanStepF dfix s v

theorem largeIterationRange_to_range (hd : 0<dfix) {v : ℝ} (hv : 0<v) (hv3 : 3≤v)
    {Cstar : ℝ} {l : ℕ} (h : largeIterationRange hd hv Cstar l) :
    dyadicRange dfix 1 16 (dyadicDiffusivity hd hv l) v l := by
  let s := dyadicDiffusivity hd hv l
  have hs := dyadicDiffusivity_ge hd hv l
  have hs₀ := dyadicDiffusivity_pos hd hv l
  have hs1 : 1≤s := by linarith
  have hv1 : 1≤v := by linarith
  obtain ⟨hlo,hhi,_⟩ := h
  unfold dyadicRange
  refine ⟨by linarith [show 0≤s^(3/2:ℝ) by positivity],?_⟩
  unfold iterationHeight at hhi
  split at hhi <;> rename_i hdim
  · rw [if_pos hdim]
    have hroot : 1≤Real.sqrt v := by simpa using Real.sqrt_le_sqrt hv1
    have hpow := Real.one_le_rpow hs1 (by norm_num : (0:ℝ)≤3/2)
    have hprod : 1≤Real.sqrt v*s^(3/2:ℝ) := by nlinarith only [hroot,hpow,mul_le_mul hroot hpow (by norm_num) (by positivity : 0≤Real.sqrt v)]
    have hpi := mul_le_mul_of_nonneg_right (show Real.pi/3≤2 by linarith [Real.pi_lt_four])
      (show 0≤Real.sqrt v*s^(3/2:ℝ) by positivity)
    linarith only [hhi,hpi,hprod]
  · rw [if_neg hdim]
    have hpow := one_le_pow₀ hs1 (n:=2)
    have hpi := mul_le_mul_of_nonneg_right (show Real.pi/4≤1 by linarith [Real.pi_lt_four]) (sq_nonneg s)
    linarith only [hhi,hpi,hpow]

theorem dyadicLog_sub {l r : ℕ} (h : l≤r) :
    Real.log ((2:ℝ)^r)-Real.log ((2:ℝ)^l) = ((r-l:ℕ):ℝ)*Real.log 2 := by
  rw [Real.log_pow,Real.log_pow,Nat.cast_sub h]
  ring

/-- The initial good scale and one complete wide/short step, including the
estimates at every intermediate dyadic length. All thresholds are uniform
in the rate and in the starting scale. -/
theorem exists_large_iteration_data (hdim : dfix=2∨dfix=3) :
    ∃ v₀ C E Cstar : ℝ, 128≤v₀ ∧ 0<C ∧ 0<E ∧ 0<Cstar ∧
      ∀ {v : ℝ} (hv : 0<v), v₀≤v →
      let hd : 0<dfix := by omega
      let s := dyadicDiffusivity hd hv
      let δ := dyadicDefect hd hv
      let p := iterationPower dfix
      let a := iterationExponent dfix
      let L := iterationLambda dfix v
      let G := largeIterationRange hd hv Cstar
      (∃ l₀, s l₀≤4*v ∧ Real.log ((2:ℝ)^l₀)≤v^(7/4:ℝ)+1+4*C*(Real.log v)^2 ∧ G l₀) ∧
      ∀ l, G l → ∃ j, l<j ∧ G j ∧ s l<s j ∧
        (s l)^(p-a)≤Real.log ((2:ℝ)^j)-Real.log ((2:ℝ)^l) ∧
        (Real.log ((2:ℝ)^j)-Real.log ((2:ℝ)^l))/2≤L*((s j)^p-(s l)^p) ∧
        L*((s j)^p-(s l)^p)≤2*(Real.log ((2:ℝ)^j)-Real.log ((2:ℝ)^l)) ∧
        ∀ r, l≤r → r≤j →
          s l/2≤s r ∧ s r≤2*s l ∧
          |L*((s r)^p-(s l)^p)-(Real.log ((2:ℝ)^r)-Real.log ((2:ℝ)^l))|≤E*(s l)^(p-2*a) ∧
          L*δ r≤E*(s l)^(-2*a) := by
  have hd : 0<dfix := by omega
  obtain ⟨v₁,C,Cstar,hv₁,hC,hstar,hshort⟩ := lemma_4_8 hdim
  obtain ⟨v₂,J,hv₂,hJ,hwide⟩ := proposition_4_2_wide hdim 1 16 Cstar (by norm_num) (by norm_num) hstar
  obtain ⟨v₃,D,hv₃,hD,hpower⟩ := exists_wide_power_increment hJ
  obtain ⟨v₄,hv₄,ha⟩ := exists_after_wide_threshold D
  obtain ⟨v₅,E,hv₅,hE,hDE,hafter⟩ := exists_after_short_power hC hD
  obtain ⟨v₆,hv₆,hpreserve⟩ := exists_large_range_preservation E
  obtain ⟨v₇,hv₇,hstart⟩ := exists_large_iteration_start hd (Cstar:=Cstar) hC
  let v₀ := v₁+v₂+v₃+v₄+v₅+v₆+v₇
  have hv₀ : 128≤v₀ := by unfold v₀; linarith only [hv₁,hv₂,hv₃,hv₄,hv₅,hv₆,hv₇]
  refine ⟨v₀,C,E,Cstar,hv₀,hC,hE,hstar,?_⟩
  intro v hv hvlarge s_hd s δ p a L G
  have hv1 : v₁≤v := by unfold v₀ at hvlarge; linarith only [hvlarge,hv₁,hv₂,hv₃,hv₄,hv₅,hv₆,hv₇]
  have hv2 : v₂≤v := by unfold v₀ at hvlarge; linarith only [hvlarge,hv₁,hv₂,hv₃,hv₄,hv₅,hv₆,hv₇]
  have hv3 : v₃≤v := by unfold v₀ at hvlarge; linarith only [hvlarge,hv₁,hv₂,hv₃,hv₄,hv₅,hv₆,hv₇]
  have hv4 : v₄≤v := by unfold v₀ at hvlarge; linarith only [hvlarge,hv₁,hv₂,hv₃,hv₄,hv₅,hv₆,hv₇]
  have hv5 : v₅≤v := by unfold v₀ at hvlarge; linarith only [hvlarge,hv₁,hv₂,hv₃,hv₄,hv₅,hv₆,hv₇]
  have hv6 : v₆≤v := by unfold v₀ at hvlarge; linarith only [hvlarge,hv₁,hv₂,hv₃,hv₄,hv₅,hv₆,hv₇]
  have hv7 : v₇≤v := by unfold v₀ at hvlarge; linarith only [hvlarge,hv₁,hv₂,hv₃,hv₄,hv₅,hv₆,hv₇]
  have hvlarge' : 3≤v := hv₁.trans hv1
  have hsv (l : ℕ) : v≤s l := dyadicDiffusivity_ge hd hv l
  have hs₀ (l : ℕ) : 0<s l := dyadicDiffusivity_pos hd hv l
  have hδ (l : ℕ) : 0≤δ l := dyadicDefect_nonneg hd hv l
  constructor
  · exact hstart hv hv7 (fun l h₁ h₂ h₃ => by
      obtain ⟨j,hj,hlen,hgood,hclose⟩ := hshort hv hv1 l h₁ h₂ (by simpa only [show -(1/6:ℝ) = -1/6 by ring] using h₃)
      refine ⟨j,hj,hlen,hgood,?_⟩
      have h := hclose j hj le_rfl
      linarith only [h,hδ j])
  intro l hG
  have hrange := largeIterationRange_to_range hd hv hvlarge' hG
  obtain ⟨hlo,hhi,hgood⟩ := hG
  let S := s l
  have hS : 0<S := hs₀ l
  obtain ⟨n,hn,hn'⟩ := exists_dyadic_log_ge (S^(p-a)) (by positivity)
  have hn'' : (n:ℝ)*Real.log 2≤wideGap dfix S := by
    rw [Real.log_pow] at hn'
    rw [wideGap_eq]
    exact hn'
  let k := l+n
  have hlk : l≤k := by unfold k; omega
  have hlog (r : ℕ) (hr : l≤r) : 0≤Real.log ((2:ℝ)^r)-Real.log ((2:ℝ)^l) := by
    rw [dyadicLog_sub hr]
    positivity
  have hW (r : ℕ) (hr : l≤r) (hr' : r≤k) :
      |s r/S-1|≤1/4 ∧ L*|s r/S-1|≤D*S^(-a) ∧
      |L*((s r)^p-S^p)-(Real.log ((2:ℝ)^r)-Real.log ((2:ℝ)^l))|≤D*S^(p-2*a) ∧
      L*δ r≤D*S^(-2*a) := by
    have hgap : ((r-l:ℕ):ℝ)*Real.log 2≤wideGap dfix S := by
      refine le_trans ?_ hn''
      apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by norm_num))
      exact_mod_cast (show r-l≤n by unfold k at hr'; omega)
    have h := hwide hv hv2 l (r-l) hrange hgood hgap
    rw [Nat.add_sub_of_le hr] at h
    rw [meanStepB_eq_iteration dfix (hs₀ l) hv] at h
    rw [dyadicLog_sub hr]
    exact hpower dfix hvlarge' (hsv l) (hv3.trans (hsv l)) (hsv r) (hδ r)
      (by positivity) hgap h
  obtain ⟨hknear,_,hkpower,hkdef⟩ := hW k hlk le_rfl
  have hgapk : Real.log ((2:ℝ)^k)-Real.log ((2:ℝ)^l)≤wideGap dfix S := by
    rw [dyadicLog_sub hlk]
    simpa [k] using hn''
  obtain ⟨hr1,hr2,hr3⟩ := ha dfix hvlarge' (hsv l) (hv4.trans (hsv l)) (hsv k)
    (hδ k) (hlog k hlk) hgapk hlo hhi hknear hkdef
  have heq (r : ℕ) : Real.log ((2:ℝ)^l)+(Real.log ((2:ℝ)^r)-Real.log ((2:ℝ)^l))=Real.log ((2:ℝ)^r) := by ring
  rw [heq k] at hr1 hr2
  obtain ⟨j,hkj,hlen,hgoodj,hshortj⟩ := hshort hv hv1 k hr1 hr2 (by simpa only [show -(1/6:ℝ) = -1/6 by ring] using hr3)
  have hlj := hlk.trans hkj
  have hgapj : S^(p-a)≤Real.log ((2:ℝ)^j)-Real.log ((2:ℝ)^l) := by
    rw [Real.log_pow] at hn
    have hklog := dyadicLog_sub hlk
    simp only [k,Nat.add_sub_cancel_left] at hklog
    linarith only [hn,hklog,hlog k hlk,dyadicLog_sub hkj,
      show 0≤((j-k:ℕ):ℝ)*Real.log 2 by positivity]
  have hlj' : l<j := by
    by_contra! h
    have he : l=j := le_antisymm hlj h
    rw [← he,sub_self] at hgapj
    exact (not_le_of_gt (Real.rpow_pos_of_pos (hs₀ l) _)) hgapj
  have hR (r : ℕ) (hr : l≤r) (hr' : r≤j) :
      S/2≤s r ∧ s r≤2*S ∧
      |L*((s r)^p-S^p)-(Real.log ((2:ℝ)^r)-Real.log ((2:ℝ)^l))|≤E*S^(p-2*a) ∧
      L*δ r≤E*S^(-2*a) := by
    rcases le_total r k with hrk|hkr
    · obtain ⟨hnear,_,hp,hd'⟩ := hW r hr hrk
      have hh := abs_le.mp hnear
      refine ⟨?_,?_,hp.trans (mul_le_mul_of_nonneg_right hDE (Real.rpow_nonneg hS.le _)),
        hd'.trans (mul_le_mul_of_nonneg_right hDE (Real.rpow_nonneg hS.le _))⟩
      · have h := (le_div_iff₀ (hs₀ l)).mp (show (1/2:ℝ)≤s r/S by linarith only [hh.1])
        linarith only [h]
      · exact (div_le_iff₀ (hs₀ l)).mp (by linarith only [hh.2])
    · have hlen' : Real.log ((2:ℝ)^r)-Real.log ((2:ℝ)^k)≤C*(Real.log (s k))^2 := by
        rw [Real.log_div (by positivity) (by positivity)] at hlen
        have hh : Real.log ((2:ℝ)^r)≤Real.log ((2:ℝ)^j) := by rw [Real.log_pow,Real.log_pow]; gcongr
        linarith only [hh,hlen]
      have hkrlog : 0≤Real.log ((2:ℝ)^r)-Real.log ((2:ℝ)^k) := by
        rw [dyadicLog_sub hkr]; positivity
      obtain ⟨hlo',hhi',hp,hd'⟩ := hafter dfix hv5 (hsv l) (hsv k) (hsv r) (hδ r) hkrlog
        hknear hkpower hkdef (hshortj r hkr hr') hlen'
      refine ⟨hlo',hhi',?_,hd'⟩
      rw [show (Real.log ((2:ℝ)^k)-Real.log ((2:ℝ)^l))+
          (Real.log ((2:ℝ)^r)-Real.log ((2:ℝ)^k))=
          Real.log ((2:ℝ)^r)-Real.log ((2:ℝ)^l) by ring] at hp
      exact hp
  obtain ⟨_,_,hjpower,_⟩ := hR j hlj le_rfl
  obtain ⟨hstrict,hinc1,hinc2,hnewlo,hnewhi⟩ := hpreserve dfix hv6 (hsv l) (hsv j)
    hlo hhi hgapj hjpower
  rw [heq j] at hnewlo hnewhi
  exact ⟨j,hlj',⟨hnewlo,hnewhi,hgoodj⟩,hstrict,hgapj,hinc1,hinc2,hR⟩

end OrientedLines

