module

public import OrientedLines.Model.LargeIteration

/-! # Summation over the selected dyadic scales -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}


/-- A strictly increasing sequence of integer indices covers every integer
at or above its initial value by consecutive intervals. -/
private theorem exists_nat_interval (N : ℕ→ℕ) (hN : ∀ n, N n<N (n+1)) (r : ℕ) (hr : N 0≤r) :
    ∃ n, N n≤r ∧ r≤N (n+1) := by
  induction r, hr using Nat.le_induction with
  | base => exact ⟨0,le_rfl,(hN 0).le⟩
  | succ r hr ih =>
    obtain ⟨n,hn,hn'⟩ := ih
    by_cases h : r+1≤N (n+1)
    · exact ⟨n,hn.trans (Nat.le_succ _),h⟩
    · exact ⟨n+1,by omega,by have := hN (n+1); omega⟩

/-- The power bound summing one interval of the iteration. -/
private theorem large_error_step {s T p a L E h : ℝ} (hs : 0<s) (hT : s≤T)
    (hT2 : T≤2*s) (ha : 0≤a) (ha1 : a≤1) (hp : 2*a≤p) (hL : 0<L) (hE : 0<E)
    (hgap : s^(p-a)≤h) (hinc : h/2≤L*(T^p-s^p)) :
    E*s^(p-2*a)≤6*E*L*(T^(p-a)-s^(p-a)) := by
  have h := iteration_error_sum_step hs hT hT2 ha ha1 hp
  have h' := mul_le_mul_of_nonneg_left h (show 0≤2*E*L by positivity)
  have hm := mul_le_mul_of_nonneg_left (show s^(p-a)≤2*L*(T^p-s^p) by linarith only [hinc,hgap])
    (show 0≤E*s^(-a) by positivity)
  rw [mul_assoc,← Real.rpow_add hs,show -a+(p-a)=p-2*a by ring] at hm
  linarith only [h',hm]

/-- The error and the increment estimates telescope along any selected
sequence. The lower increment bound also controls its effective coefficient
in terms of the logarithm of the side length. -/
private theorem sum_large_intervals {p a L E : ℝ} (hp : 2*a≤p) (ha : 0≤a)
    (ha1 : a≤1) (hL : 0<L) (hE : 0<E)
    (S t : ℕ→ℝ) (hs : ∀ n, 0<S n)
    (hstep : ∀ n, S n≤S (n+1) ∧ S (n+1)≤2*S n ∧
      (S n)^(p-a)≤t (n+1)-t n ∧
      (t (n+1)-t n)/2≤L*((S (n+1))^p-(S n)^p) ∧
      L*((S (n+1))^p-(S n)^p)≤2*(t (n+1)-t n) ∧
      |L*((S (n+1))^p-(S n)^p)-(t (n+1)-t n)|≤E*(S n)^(p-2*a)) :
    ∀ n, |L*((S n)^p-(S 0)^p)-(t n-t 0)|≤
      6*E*L*((S n)^(p-a)-(S 0)^(p-a)) ∧
      L*((S n)^p-(S 0)^p)≤2*(t n-t 0) := by
  intro n
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨hmono,hnear,hgap,hinc,hinc',herr⟩ := hstep n
    have hb := large_error_step (hs n) hmono hnear ha ha1 hp hL hE hgap hinc
    have he : L*((S (n+1))^p-(S 0)^p)-(t (n+1)-t 0)=
        (L*((S n)^p-(S 0)^p)-(t n-t 0))+
          (L*((S (n+1))^p-(S n)^p)-(t (n+1)-t n)) := by ring
    refine ⟨?_,?_⟩
    · rw [he]
      refine (abs_add_le _ _).trans ?_
      linarith only [ih.1,herr,hb]
    · linarith only [ih.2,hinc']

/-- Selecting successive indices with a prescribed relation. -/
private theorem exists_selected_sequence (G : ℕ→Prop) (P : ℕ→ℕ→Prop) (l₀ : ℕ)
    (hG₀ : G l₀) (hstep : ∀ l, G l → ∃ j, G j ∧ P l j) :
    ∃ N : ℕ→ℕ, N 0=l₀ ∧ (∀ n, G (N n)) ∧ ∀ n, P (N n) (N (n+1)) := by
  classical
  let next (l : ℕ) := if h : G l then Classical.choose (hstep l h) else l+1
  let N : ℕ→ℕ := Nat.rec l₀ (fun _ l => next l)
  have hN_succ (n : ℕ) : N (n+1)=next (N n) := rfl
  have hN_good (n : ℕ) : G (N n) := by
    induction n with
    | zero => exact hG₀
    | succ n ih =>
      rw [hN_succ]
      unfold next
      rw [dif_pos ih]
      exact (Classical.choose_spec (hstep (N n) ih)).1
  refine ⟨N,rfl,hN_good,?_⟩
  intro n
  rw [hN_succ]
  unfold next
  rw [dif_pos (hN_good n)]
  exact (Classical.choose_spec (hstep (N n) (hN_good n))).2

private theorem rpow_le_four {s T p : ℝ} (hs : 0<s) (hT : 0<T) (hnear : T≤2*s)
    (hp₀ : 0≤p) (hp₂ : p≤2) : T^p≤4*s^p := by
  refine (Real.rpow_le_rpow hT.le hnear hp₀).trans ?_
  rw [Real.mul_rpow (by norm_num : 0≤(2:ℝ)) hs.le]
  exact mul_le_mul_of_nonneg_right
    ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤2) hp₂).trans (by norm_num))
    (Real.rpow_nonneg hs.le _)

/-- A quantitative form of Lemma 4.9 before taking roots. The chosen-scale
coefficient S is comparable to the coefficient at every intermediate scale.
The logarithm lies between bounds obtained directly by summing the endpoint
increments, so no asymptotic comparison is assumed. -/
theorem exists_large_iteration_summed (hdim : dfix=2∨dfix=3) :
    ∃ v₀ C E : ℝ, 128≤v₀ ∧ 0<C ∧ 0<E ∧
      ∀ {v : ℝ} (hv : 0<v), v₀≤v →
      let hd : 0<dfix := by omega
      let s := dyadicDiffusivity hd hv
      let δ := dyadicDefect hd hv
      let p := iterationPower dfix
      let a := iterationExponent dfix
      let L := iterationLambda dfix v
      ∃ l₀, let S₀ := s l₀
        S₀≤4*v ∧ Real.log ((2:ℝ)^l₀)≤v^(7/4:ℝ)+1+4*C*(Real.log v)^2 ∧
        ∀ r, l₀≤r → ∃ S : ℝ, v≤S ∧ S/2≤s r ∧ s r≤2*S ∧
          L*S^p≤2*Real.log ((2:ℝ)^r)+L*S₀^p ∧
          Real.log ((2:ℝ)^r)≤8*L*S^p ∧
          |L*(s r)^p-Real.log ((2:ℝ)^r)|≤
            |L*S₀^p-Real.log ((2:ℝ)^l₀)|+(6*E*L+E)*S^(p-a) ∧
          L*δ r≤E*S^(-2*a) := by
  obtain ⟨v₀,C,E,Cstar,hv₀,hC,hE,hstar,hdata⟩ := exists_large_iteration_data hdim
  refine ⟨v₀,C,E,hv₀,hC,hE,?_⟩
  intro v hv hvlarge hd s δ p a L
  obtain ⟨⟨l₀,hS₀,hlog₀,hG₀⟩,hstep⟩ := hdata hv hvlarge
  let G := largeIterationRange hd hv Cstar
  let P (l j : ℕ) : Prop :=
    l<j ∧ s l<s j ∧
    (s l)^(p-a)≤Real.log ((2:ℝ)^j)-Real.log ((2:ℝ)^l) ∧
    (Real.log ((2:ℝ)^j)-Real.log ((2:ℝ)^l))/2≤L*((s j)^p-(s l)^p) ∧
    L*((s j)^p-(s l)^p)≤2*(Real.log ((2:ℝ)^j)-Real.log ((2:ℝ)^l)) ∧
    ∀ r, l≤r → r≤j →
      s l/2≤s r ∧ s r≤2*s l ∧
      |L*((s r)^p-(s l)^p)-(Real.log ((2:ℝ)^r)-Real.log ((2:ℝ)^l))|≤E*(s l)^(p-2*a) ∧
      L*δ r≤E*(s l)^(-2*a)
  obtain ⟨N,hN₀,hN_good,hstep'⟩ := exists_selected_sequence G P l₀ hG₀ (fun l hl => by
    obtain ⟨j,hlt,hG,hmono,hgap,hinc,hinc',hinterval⟩ := hstep l hl
    exact ⟨j,hG,hlt,hmono,hgap,hinc,hinc',hinterval⟩)
  dsimp only [P] at hstep'
  let S := fun n => s (N n)
  let t := fun n => Real.log ((2:ℝ)^(N n))
  have hS (n : ℕ) : v≤S n := dyadicDiffusivity_ge hd hv (N n)
  have hSpos (n : ℕ) : 0<S n := hv.trans_le (hS n)
  have hv128 : 128≤v := hv₀.trans hvlarge
  have hL : 0<L := iterationLambda_pos dfix (by linarith only [hv128] : 1≤v)
  have hp := iterationPower_bounds dfix
  have ha := iterationExponent_bounds dfix
  change 3/2≤p ∧ p≤2 at hp
  change 1/8≤a ∧ a≤1/4 at ha
  have hNstrict (n : ℕ) : N n<N (n+1) := (hstep' n).1
  have hsum := sum_large_intervals (p:=p) (a:=a) (L:=L) (E:=E) (by linarith only [hp.1,ha.2]) (by linarith only [ha.1])
    (by linarith only [ha.2]) hL hE S t hSpos (fun n => by
      obtain ⟨hn,hmono,hgap,hinc,hinc',hinterval⟩ := hstep' n
      have hh := hinterval (N (n+1)) hn.le le_rfl
      exact ⟨hmono.le,hh.2.1,hgap,hinc,hinc',hh.2.2.1⟩)
  refine ⟨l₀,hS₀,hlog₀,?_⟩
  intro r hr
  obtain ⟨n,hn,hn'⟩ := exists_nat_interval N hNstrict r (by simpa only [hN₀] using hr)
  obtain ⟨hlo,hhi,herr,hdef⟩ := (hstep' n).2.2.2.2.2 r hn hn'
  have hloglow : t n≤Real.log ((2:ℝ)^r) := by
    change Real.log ((2:ℝ)^(N n))≤_
    rw [Real.log_pow,Real.log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn) (Real.log_nonneg (by norm_num))
  have hloghigh : Real.log ((2:ℝ)^r)≤t (n+1) := by
    change _≤Real.log ((2:ℝ)^(N (n+1)))
    rw [Real.log_pow,Real.log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hn') (Real.log_nonneg (by norm_num))
  have hlog₀' : 0≤t 0 := Real.log_nonneg (one_le_pow₀ (by norm_num))
  have hLlow : L*(S n)^p≤2*Real.log ((2:ℝ)^r)+L*(s l₀)^p := by
    have hh := (hsum n).2
    have hS₀' : S 0=s l₀ := by simp only [S,hN₀]
    rw [hS₀'] at hh
    linarith only [hh,hloglow,hlog₀']
  have hLhigh : Real.log ((2:ℝ)^r)≤8*L*(S n)^p := by
    have hg := (hN_good (n+1)).2.1
    rw [iterationHeight_eq] at hg
    change t (n+1)≤2*(L*(S (n+1))^p) at hg
    have hh := ((hstep' n).2.2.2.2.2 (N (n+1)) (hNstrict n).le le_rfl).2.1
    change S (n+1)≤2*S n at hh
    have hp₀ : 0≤p := by linarith only [hp.1]
    have hpow := rpow_le_four (hSpos n) (hSpos (n+1)) hh hp₀ hp.2
    linarith only [hloghigh,hg,mul_le_mul_of_nonneg_left hpow hL.le]
  have herror : |L*(s r)^p-Real.log ((2:ℝ)^r)|≤
      |L*(s l₀)^p-Real.log ((2:ℝ)^l₀)|+(6*E*L+E)*(S n)^(p-a) := by
    let X := L*(s l₀)^p-Real.log ((2:ℝ)^l₀)
    let Y := L*((S n)^p-(s l₀)^p)-(t n-Real.log ((2:ℝ)^l₀))
    let Z := L*((s r)^p-(S n)^p)-(Real.log ((2:ℝ)^r)-t n)
    have he : L*(s r)^p-Real.log ((2:ℝ)^r)=X+Y+Z := by unfold X Y Z; ring
    rw [he]
    refine (abs_add_le (X+Y) Z).trans ((add_le_add (abs_add_le X Y) le_rfl).trans ?_)
    have hY := (hsum n).1
    have hS₀' : S 0=s l₀ := by simp only [S,hN₀]
    have ht₀ : t 0=Real.log ((2:ℝ)^l₀) := by simp only [t,hN₀]
    rw [hS₀',ht₀] at hY
    change |Y|≤6*E*L*((S n)^(p-a)-(s l₀)^(p-a)) at hY
    change |Z|≤E*(S n)^(p-2*a) at herr
    have hpow : (S n)^(p-2*a)≤(S n)^(p-a) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith only [hS n,hv128]) (by linarith only [ha.1])
    have hn₀ : 0≤6*E*L*(s l₀)^(p-a) :=
      mul_nonneg (by positivity) (Real.rpow_nonneg (dyadicDiffusivity_pos hd hv l₀).le _)
    change |X|+|Y|+|Z|≤|X|+_
    linarith only [hY,herr,hn₀,mul_le_mul_of_nonneg_left hpow hE.le]
  exact ⟨S n,hS n,hlo,hhi,hLlow,hLhigh,herror,hdef⟩


/-- For p ≥ 1, taking the positive p-th root does not enlarge the error
relative to 1. -/
private theorem abs_sub_one_le_abs_rpow_sub_one {x p : ℝ} (hx : 0<x) (hp : 1≤p) :
    |x-1|≤|x^p-1| := by
  rcases le_total x 1 with hlo|hhi
  · have hm := Real.rpow_le_rpow_of_exponent_ge hx hlo hp
    rw [Real.rpow_one] at hm
    rw [abs_of_nonpos (sub_nonpos.mpr hlo),abs_of_nonpos (sub_nonpos.mpr (hm.trans hlo))]
    linarith
  · have hm := Real.rpow_le_rpow_of_exponent_le hhi hp
    rw [Real.rpow_one] at hm
    rw [abs_of_nonneg (sub_nonneg.mpr hhi),abs_of_nonneg (sub_nonneg.mpr (hhi.trans hm))]
    linarith

/-- Reading off the two asymptotic estimates from the summed bound,
using only the uniform upper and lower bounds on λν. -/
theorem large_asymptotic_scalar {s T W L M B E δ p a : ℝ}
    (hs : 0<s) (hT : 0<T) (hW : 1≤W) (hL : (3/4:ℝ)≤L) (hLM : L≤M)
    (hM : 1≤M) (hB : 0≤B) (hE : 0<E) (hδ : 0≤δ)
    (hp : 3/2≤p) (ha : 0≤a) (ha' : a≤1/4)
    (hlo : L*s^p≤3*W) (hhi : W≤8*L*s^p)
    (herr : |L*T^p-W|≤B+(6*E*L+E)*s^(p-a)) (hdef : L*δ≤E*s^(-2*a)) :
    |T/W^(1/p)-L^(-1/p)|≤2*(B+4*(6*E*M+E))*W^(-a/p) ∧
    δ≤16*E*M*W^(-2*a/p) := by
  have hW₀ : 0<W := by linarith
  have hL₀ : 0<L := by linarith
  have hp₀ : 0<p := by linarith
  have hp₁ : 1≤p := by linarith
  have hap : 0≤a/p ∧ a/p≤1 := ⟨by positivity,(div_le_one₀ hp₀).mpr (by linarith)⟩
  have ha2p : 0≤2*a/p ∧ 2*a/p≤1 := ⟨by positivity,(div_le_one₀ hp₀).mpr (by linarith)⟩
  have hsp : s^p≤4*W := by
    linarith only [hlo,mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hs.le p)]
  have hpow : s^(p-a)≤4*W^(1-a/p) := by
    have he : s^(p-a)=(s^p)^(1-a/p) := by
      rw [← Real.rpow_mul hs.le]
      congr 1
      field_simp
    rw [he]
    refine (Real.rpow_le_rpow (by positivity : 0≤s^p) hsp (by linarith : 0≤1-a/p)).trans ?_
    rw [Real.mul_rpow (by norm_num : 0≤(4:ℝ)) hW₀.le]
    exact mul_le_mul_of_nonneg_right
      ((Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ)≤4) (by linarith : 1-a/p≤1)).trans_eq (Real.rpow_one _))
      (by positivity)
  have hM' : 0≤6*E*M+E := by positivity
  have herr' : |L*T^p-W|≤B+4*(6*E*M+E)*W^(1-a/p) := by
    refine herr.trans (add_le_add (le_refl B) ?_)
    calc
      _ ≤ (6*E*M+E)*s^(p-a) := by gcongr
      _ ≤ (6*E*M+E)*(4*W^(1-a/p)) := mul_le_mul_of_nonneg_left hpow hM'
      _ = _ := by ring
  have hratio : |L*T^p/W-1|≤(B+4*(6*E*M+E))*W^(-a/p) := by
    rw [show L*T^p/W-1=(L*T^p-W)/W by field_simp,abs_div,abs_of_pos hW₀]
    refine (div_le_div_of_nonneg_right herr' hW₀.le).trans ?_
    have he : W^(1-a/p)/W = W^(-a/p) := by
      calc
        _ = W^(1-a/p)/W^(1:ℝ) := by rw [Real.rpow_one]
        _ = _ := by rw [← Real.rpow_sub hW₀,show 1-a/p-1 = -a/p by ring]
    rw [add_div,mul_div_assoc,he]
    have hh : B/W≤B*W^(-a/p) := by
      rw [div_eq_mul_inv,← Real.rpow_neg_one]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hW (by rw [neg_div]; linarith only [hap.2] : (-1:ℝ)≤ -a/p)) hB
    linarith only [hh]
  have hlampow : L^(-1/p)≤2 := by
    refine (Real.rpow_le_rpow_of_nonpos (by norm_num : (0:ℝ)<3/4) hL (div_nonpos_of_nonpos_of_nonneg (by norm_num) hp₀.le)).trans ?_
    have h := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ)<3/4)
      (by norm_num) (show (-1:ℝ)≤ -1/p by
        rw [le_div_iff₀ hp₀]; linarith)
    exact h.trans (by norm_num [Real.rpow_neg_one])
  have hroot : |T/W^(1/p)-L^(-1/p)|≤2*(B+4*(6*E*M+E))*W^(-a/p) := by
    let x := T/W^(1/p)/L^(-1/p)
    have hx : 0<x := by unfold x; positivity
    have he : x^p=L*T^p/W := by
      unfold x
      rw [Real.div_rpow (by positivity) (by positivity),Real.div_rpow hT.le (by positivity),
        ← Real.rpow_mul hW₀.le,← Real.rpow_mul hL₀.le,
        show (1/p)*p=1 by field_simp,show (-1/p)*p= -1 by field_simp,
        Real.rpow_one,Real.rpow_neg_one,div_inv_eq_mul]
      ring
    have hx' := abs_sub_one_le_abs_rpow_sub_one hx hp₁
    rw [he] at hx'
    have he' : T/W^(1/p)-L^(-1/p)=L^(-1/p)*(x-1) := by
      unfold x
      field_simp
    rw [he',abs_mul,abs_of_nonneg (by positivity : 0≤L^(-1/p))]
    calc
      _ ≤ 2*|x-1| := by gcongr
      _ ≤ _ := by linarith [mul_le_mul_of_nonneg_left (hx'.trans hratio) (by norm_num : (0:ℝ)≤2)]
  have hδ' : δ≤16*E*M*W^(-2*a/p) := by
    have hsp' : W/(8*M)≤s^p := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hhi,mul_le_mul_of_nonneg_right hLM (show 0≤8*s^p by positivity)]
    have hpow' : s^(-2*a)≤8*M*W^(-2*a/p) := by
      have he : s^(-2*a)=(s^p)^(-2*a/p) := by
        rw [← Real.rpow_mul hs.le]
        congr 1
        field_simp
      rw [he]
      refine (Real.rpow_le_rpow_of_nonpos (by positivity : 0<W/(8*M)) hsp' (by
        have := ha2p.1; rw [show -2*a/p= -(2*a/p) by ring]; linarith)).trans ?_
      rw [Real.div_rpow hW₀.le (by positivity),show -2*a/p= -(2*a/p) by ring,
        Real.rpow_neg (by positivity : 0≤8*M),div_inv_eq_mul]
      have hh := Real.rpow_le_rpow_of_exponent_le (show 1≤8*M by linarith) ha2p.2
      rw [Real.rpow_one] at hh
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_right hh (by positivity)
    have hm := mul_le_mul_of_nonneg_right hL hδ
    linarith only [hm,hdef,mul_le_mul_of_nonneg_left hpow' hE.le,
      show 0≤E*M*W^(-2*a/p) by positivity]
  exact ⟨hroot,hδ'⟩


/-- Lemma 4.9. Both asymptotic estimates hold uniformly on every compact
interval of sufficiently large jump rates, with a single constant and a
single lower dyadic length on the interval. -/
theorem lemma_4_9 (hdim : dfix=2∨dfix=3) :
    ∃ v₀ : ℝ, 128≤v₀ ∧ ∀ V : ℝ, v₀≤V →
      ∃ K : ℝ, 0<K ∧ ∃ lmin : ℕ, ∀ {v : ℝ} (hv : 0<v), v₀≤v → v≤V →
        ∀ l, lmin≤l →
        let hd : 0<dfix := by omega
        let s := dyadicDiffusivity hd hv l
        let δ := dyadicDefect hd hv l
        let p := iterationPower dfix
        let a := iterationExponent dfix
        let L := iterationLambda dfix v
        |s/(Real.log ((2:ℝ)^l))^(1/p)-L^(-1/p)|≤K*(Real.log ((2:ℝ)^l))^(-a/p) ∧
        δ≤K*(Real.log ((2:ℝ)^l))^(-2*a/p) := by
  obtain ⟨v₀,C,E,hv₀,hC,hE,hsummed⟩ := exists_large_iteration_summed hdim
  refine ⟨v₀,hv₀,?_⟩
  intro V hV
  have hV128 : 128≤V := hv₀.trans hV
  have hV₀ : 0<V := by linarith only [hV128]
  have hV1 : 1≤V := by linarith only [hV128]
  let M := Real.pi*(1+Real.sqrt V)
  have hM : 1≤M := by
    unfold M
    nlinarith only [Real.pi_gt_three,mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg V)]
  have hM₀ : 0<M := by linarith only [hM]
  let B := M*(4*V)^2+V^(7/4:ℝ)+1+4*C*(Real.log V)^2
  have hB : 0<B := by unfold B; positivity
  let K := 2*(B+4*(6*E*M+E))+16*E*M
  have hK : 0<K := by unfold K; positivity
  obtain ⟨lmin,hlmin,_⟩ := exists_dyadic_log_ge (B+1) (by positivity)
  refine ⟨K,hK,lmin,?_⟩
  intro v hv hvlarge hvV l hl hd s δ p a L
  have hv128 : 128≤v := hv₀.trans hvlarge
  have hv1 : 1≤v := by linarith only [hv128]
  have hL := iterationLambda_lower dfix hv1
  change (3/4:ℝ)≤L at hL
  have hL₀ : 0<L := by linarith only [hL]
  have hLM : L≤M := by
    unfold L iterationLambda M
    split
    · have h := Real.sqrt_le_sqrt hvV
      have h' := mul_le_mul_of_nonneg_left h Real.pi_pos.le
      have h'' := mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg v)
      linarith only [h',h'',Real.pi_pos]
    · have h := mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg V)
      linarith only [h,Real.pi_pos]
  have hp := iterationPower_bounds dfix
  have ha := iterationExponent_bounds dfix
  change 3/2≤p ∧ p≤2 at hp
  change 1/8≤a ∧ a≤1/4 at ha
  have hp₀ : 0≤p := by linarith only [hp.1]
  obtain ⟨l₀,hS₀,hlog₀,hrest⟩ := hsummed hv hvlarge
  let S₀ := dyadicDiffusivity hd hv l₀
  have hS₀pos : 0<S₀ := dyadicDiffusivity_pos hd hv l₀
  have hS₀' : S₀≤4*V := hS₀.trans (by linarith only [hvV])
  have hpow : S₀^p≤(4*V)^2 :=
    (Real.rpow_le_rpow hS₀pos.le hS₀' hp₀).trans (by
      rw [← Real.rpow_two]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith only [hV1]) hp.2)
  have hpowv := Real.rpow_le_rpow hv.le hvV (by norm_num : (0:ℝ)≤7/4)
  have hlogv := Real.log_le_log hv hvV
  have hlogv2 := pow_le_pow_left₀ (Real.log_nonneg hv1) hlogv 2
  have hlog₀' : Real.log ((2:ℝ)^l₀)≤V^(7/4:ℝ)+1+4*C*(Real.log V)^2 := by
    linarith only [hlog₀,hpowv,mul_le_mul_of_nonneg_left hlogv2 (show 0≤4*C by positivity)]
  have hB₀ : L*S₀^p+Real.log ((2:ℝ)^l₀)≤B := by
    have h := mul_le_mul hLM hpow (Real.rpow_nonneg hS₀pos.le _) hM₀.le
    unfold B
    linarith only [h,hlog₀']
  have hlog₀nonneg : 0≤Real.log ((2:ℝ)^l₀) := Real.log_nonneg (one_le_pow₀ (by norm_num))
  have hLS₀ : L*S₀^p≤B := by linarith only [hB₀,hlog₀nonneg]
  have hBerror : |L*S₀^p-Real.log ((2:ℝ)^l₀)|≤B := by
    refine (abs_sub _ _).trans ?_
    rw [abs_of_nonneg (mul_nonneg hL₀.le (Real.rpow_nonneg hS₀pos.le _)),abs_of_nonneg hlog₀nonneg]
    exact hB₀
  let W := Real.log ((2:ℝ)^l)
  have hW : B+1≤W := by
    refine hlmin.trans ?_
    unfold W
    rw [Real.log_pow,Real.log_pow]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hl) (Real.log_nonneg (by norm_num))
  have hW1 : 1≤W := by linarith only [hW,hB]
  have hl₀ : l₀≤l := by
    have hh : Real.log ((2:ℝ)^l₀)≤W := by
      linarith only [hB₀,hW,mul_nonneg hL₀.le (Real.rpow_nonneg hS₀pos.le p)]
    unfold W at hh
    rw [Real.log_pow,Real.log_pow] at hh
    exact_mod_cast (le_of_mul_le_mul_right hh (Real.log_pos (by norm_num : (1:ℝ)<2)))
  obtain ⟨S,hS,_,_,hlower,hupper,herror,hdef⟩ := hrest l hl₀
  have hSpos := hv.trans_le hS
  change L*S^p≤2*W+L*S₀^p at hlower
  have hlow : L*S^p≤3*W := by linarith only [hlower,hLS₀,hW]
  have herror' : |L*s^p-W|≤B+(6*E*L+E)*S^(p-a) :=
    herror.trans (add_le_add hBerror le_rfl)
  have h := large_asymptotic_scalar hSpos (dyadicDiffusivity_pos hd hv l) hW1 hL hLM hM hB.le hE
    (dyadicDefect_nonneg hd hv l) hp.1 (by linarith only [ha.1]) ha.2 hlow hupper herror' hdef
  refine ⟨h.1.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith : 0≤W) _)),
    h.2.trans (mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg (by linarith : 0≤W) _))⟩
  · unfold K
    have hn : 0≤16*E*M := by positivity
    linarith only [hn]
  · unfold K
    have hn : 0≤2*(B+4*(6*E*M+E)) := by positivity
    linarith only [hn]

end OrientedLines

