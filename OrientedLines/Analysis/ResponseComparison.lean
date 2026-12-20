module

public import OrientedLines.Analysis.CountableStreamEnergy
public import OrientedLines.Analysis.ResponseConjugation
public import OrientedLines.Analysis.IntegralCauchySchwarz

/-! # Product comparison for quadratic responses and dimension-independent polynomial moments -/

@[expose] public section

namespace OrientedLines.Analysis
open MeasureTheory ProbabilityTheory Finset MvPolynomial
open scoped Topology ENNReal NNReal RealInnerProductSpace

theorem abs_prod_le_scaled {I : Type*} (s : Finset I) (a e : I → ℝ)
    (M : ℝ) (_hM : 0≤M) (ha : ∀ i∈s,|a i|≤M*e i) :
    |∏ i∈s,a i|≤M^s.card*∏ i∈s,e i := by
  rw [Finset.abs_prod,← Finset.prod_const,← Finset.prod_mul_distrib]
  exact Finset.prod_le_prod (fun _ _ => abs_nonneg _) ha

theorem abs_prod_sub_prod_le_scaled {I : Type*} (s : Finset I) (a b e : I → ℝ)
    (δ : ℝ) (hδ : 0≤δ) (he : ∀ i∈s,0≤e i)
    (ha : ∀ i∈s,|a i|≤2*e i) (hb : ∀ i∈s,|b i|≤2*e i)
    (hd : ∀ i∈s,|a i-b i|≤δ*e i) :
    |(∏ i∈s,a i)-(∏ i∈s,b i)|≤δ*s.card*2^s.card*∏ i∈s,e i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have he' (j : I) (hj : j∈s) := he j (mem_insert_of_mem hj)
    have ha' (j : I) (hj : j∈s) := ha j (mem_insert_of_mem hj)
    have hb' (j : I) (hj : j∈s) := hb j (mem_insert_of_mem hj)
    have hd' (j : I) (hj : j∈s) := hd j (mem_insert_of_mem hj)
    have hh := ih he' ha' hb' hd'
    simp only [prod_insert hi,card_insert_of_notMem hi,Nat.cast_add,Nat.cast_one,pow_succ]
    rw [show a i*(∏ j∈s,a j)-b i*(∏ j∈s,b j)=
      (a i-b i)*(∏ j∈s,a j)+b i*((∏ j∈s,a j)-(∏ j∈s,b j)) by ring]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul]
    have hp := abs_prod_le_scaled s a e 2 (by norm_num) ha'
    have h1 := mul_le_mul (hd i (mem_insert_self i s)) hp (abs_nonneg _) (mul_nonneg hδ (he i (mem_insert_self i s)))
    have h2 := mul_le_mul (hb i (mem_insert_self i s)) hh (abs_nonneg _) (mul_nonneg (by norm_num) (he i (mem_insert_self i s)))
    calc
      _ ≤ δ*e i*(2^s.card*∏ j∈s,e j)+(2*e i)*(δ*s.card*2^s.card*∏ j∈s,e j) := add_le_add h1 h2
      _ ≤ _ := by
        have hnn : 0≤δ*e i*2^s.card*(∏ j∈s,e j) := mul_nonneg (mul_nonneg (mul_nonneg hδ (he i (mem_insert_self i s))) (by positivity)) (prod_nonneg he')
        nlinarith only [hnn]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

noncomputable def jointMomentDifference (μ : Measure Ω) (q : Ω → ℝ) (g : ℝ) (f : Ω → ℝ) : ℝ :=
  (∫ ω,f ω*q ω ∂μ)-(∫ ω,f ω ∂μ)*g

theorem jointMomentDifference_const_mul (q : Ω → ℝ) (g c : ℝ) (f : Ω → ℝ) :
    jointMomentDifference μ q g (fun ω => c*f ω)=c*jointMomentDifference μ q g f := by
  unfold jointMomentDifference
  simp only [mul_assoc,integral_const_mul]
  ring

theorem jointMomentDifference_finset_sum {I : Type*} (s : Finset I) (q : Ω → ℝ) (g : ℝ) (f : I → Ω → ℝ)
    (hf : ∀ i∈s,Integrable (f i) μ) (hq : ∀ i∈s,Integrable (fun ω => f i ω*q ω) μ) :
    jointMomentDifference μ q g (fun ω => ∑ i∈s,f i ω)=∑ i∈s,jointMomentDifference μ q g (f i) := by
  unfold jointMomentDifference
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ hq,integral_finsetSum _ hf,Finset.sum_mul,← Finset.sum_sub_distrib]

theorem abs_jointMomentDifference_sub_le (q : Ω → ℝ) (g : ℝ) (f h E : Ω → ℝ)
    (hf : Integrable f μ) (hh : Integrable h μ)
    (hfq : Integrable (fun ω => f ω*q ω) μ) (hhq : Integrable (fun ω => h ω*q ω) μ)
    (hE : Integrable E μ) (hEq : Integrable (fun ω => E ω*|q ω|) μ)
    (δ : ℝ) (_hδ : 0≤δ) (hbound : ∀ᵐ ω ∂μ,|f ω-h ω|≤δ*E ω) :
    |jointMomentDifference μ q g f-jointMomentDifference μ q g h|≤
      δ*((∫ ω,E ω*|q ω| ∂μ)+|g| *(∫ ω,E ω ∂μ)) := by
  unfold jointMomentDifference
  rw [show (∫ ω,f ω*q ω ∂μ)-(∫ ω,f ω ∂μ)*g-((∫ ω,h ω*q ω ∂μ)-(∫ ω,h ω ∂μ)*g)=
    ((∫ ω,f ω*q ω ∂μ)-(∫ ω,h ω*q ω ∂μ))-((∫ ω,f ω ∂μ)-(∫ ω,h ω ∂μ))*g by ring,
    ← integral_sub hfq hhq,← integral_sub hf hh]
  refine (show |(∫ ω,f ω*q ω-h ω*q ω ∂μ)-(∫ ω,f ω-h ω ∂μ)*g|≤|∫ ω,f ω*q ω-h ω*q ω ∂μ|+|(∫ ω,f ω-h ω ∂μ)*g| by
    simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (∫ ω,f ω*q ω-h ω*q ω ∂μ) 0 ((∫ ω,f ω-h ω ∂μ)*g)).trans ?_
  rw [abs_mul]
  have h₁ : |∫ ω,f ω*q ω-h ω*q ω ∂μ|≤δ*(∫ ω,E ω*|q ω| ∂μ) := by
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_const_mul]
    apply integral_mono_ae (hfq.sub hhq).abs (hEq.const_mul δ)
    filter_upwards [hbound] with ω hw
    change |f ω*q ω-h ω*q ω|≤δ*(E ω*|q ω|)
    rw [← sub_mul,abs_mul,← mul_assoc]
    exact mul_le_mul_of_nonneg_right hw (abs_nonneg _)
  have h₂ : |∫ ω,f ω-h ω ∂μ|≤δ*(∫ ω,E ω ∂μ) := by
    refine abs_integral_le_integral_abs.trans ?_
    rw [← integral_const_mul]
    exact integral_mono_ae (hf.sub hh).abs (hE.const_mul δ) hbound
  calc
    _ ≤ δ*(∫ ω,E ω*|q ω| ∂μ)+δ*(∫ ω,E ω ∂μ)*|g| := add_le_add h₁ (mul_le_mul_of_nonneg_right h₂ (abs_nonneg _))
    _ = _ := by ring


variable {I : Type*} [Fintype I] [DecidableEq I]

theorem abs_jointMomentDifference_finite_difference (E Et : I → Ω → ℝ)
    (q : Ω → ℝ) (g t err : ℝ) (ht : 0<t) (_herr : 0≤err)
    (hI : ∀ s : Finset I, Integrable (fun ω => ∏ j, if j∈s then E j ω else Et j ω) μ)
    (hqI : ∀ s : Finset I, Integrable (fun ω => (∏ j, if j∈s then E j ω else Et j ω)*q ω) μ)
    (hcomp : ∀ s : Finset I, |jointMomentDifference μ q g
      (fun ω => ∏ j, if j∈s then E j ω else Et j ω)|≤err) :
    |jointMomentDifference μ q g (fun ω => ∏ j,(Et j ω-E j ω)/t)|≤
      2^Fintype.card I*err/t^Fintype.card I := by
  classical
  let F := fun (s : Finset I) ω => ∏ j, if j∈s then E j ω else Et j ω
  let D := fun ω => ∏ j,(Et j ω-E j ω)/t
  let P := (univ : Finset I).powerset
  let c := fun (s : Finset I) => (-1:ℝ)^s.card
  have he (s : Finset I) (ω : Ω) : F s ω=(∏ j∈univ\s,Et j ω)*∏ j∈s,E j ω := by
    change (∏ j, if j∈s then E j ω else Et j ω)=_
    rw [← Finset.prod_filter_mul_prod_filter_not (s:=univ) (p:=fun j => j∈s) (f:=fun j => if j∈s then E j ω else Et j ω)]
    simp only [Finset.filter_mem_eq_inter,univ_inter]
    rw [show Finset.filter (fun j : I => j∉s) univ=univ\s by ext j; simp]
    rw [mul_comm]
    congr 1
    · exact Finset.prod_congr rfl fun j hj => if_neg (Finset.mem_sdiff.mp hj).2
    · exact Finset.prod_congr rfl fun j hj => if_pos hj
  have hD : D=(fun ω => (t^Fintype.card I)⁻¹*∑ s∈P,c s*F s ω) := by
    funext ω
    dsimp [D,P,c]
    rw [Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ,Finset.prod_sub,div_eq_mul_inv,mul_comm]
    congr 1
    apply Finset.sum_congr rfl
    intro s _
    rw [he]
    ring
  change |jointMomentDifference μ q g D|≤_
  rw [hD,jointMomentDifference_const_mul,jointMomentDifference_finset_sum]
  · rw [abs_mul,abs_of_pos (inv_pos.mpr (pow_pos ht _))]
    simp_rw [jointMomentDifference_const_mul]
    refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (inv_nonneg.mpr (pow_nonneg ht.le _))).trans ?_
    have hb : ∑ s∈P,|c s*jointMomentDifference μ q g (F s)|≤2^Fintype.card I*err := by
      calc
        _ ≤ ∑ s∈P,err := sum_le_sum fun s _ => by
          rw [abs_mul,show |c s|=1 by simp [c,abs_pow],one_mul]
          exact hcomp s
        _ = _ := by simp [P,Finset.card_univ]
    rw [div_eq_mul_inv,mul_comm]
    exact mul_le_mul_of_nonneg_right hb (inv_nonneg.mpr (pow_nonneg ht.le _))
  · intro s _
    exact (hI s).const_mul _
  · intro s _
    simpa only [mul_assoc] using (hqI s).const_mul (c s)

omit [MeasurableSpace Ω] [DecidableEq I] in
theorem response_product_difference_bound (E Et R : I → Ω → ℝ) (t : ℝ)
    (ht : 0<t) (ht' : t≤1/4) (hE : ∀ j ω,0≤E j ω)
    (hR : ∀ j ω,|R j ω|≤E j ω)
    (happrox : ∀ j ω,|Et j ω-E j ω-t*R j ω|≤2*t^2*E j ω) (ω : Ω) :
    |(∏ j,R j ω)-(∏ j,(Et j ω-E j ω)/t)|≤
      2*t*Fintype.card I*2^Fintype.card I*(∏ j,E j ω) := by
  have hd (j : I) : |R j ω-(Et j ω-E j ω)/t|≤2*t*E j ω := by
    rw [show R j ω-(Et j ω-E j ω)/t=-(Et j ω-E j ω-t*R j ω)/t by field_simp; ring,
      abs_div,abs_neg,abs_of_pos ht,div_le_iff₀ ht]
    exact (happrox j ω).trans_eq (by ring)
  have hb (j : I) : |(Et j ω-E j ω)/t|≤2*E j ω := by
    calc
      _ = |R j ω-(R j ω-(Et j ω-E j ω)/t)| := by congr 1; ring
      _ ≤ |R j ω|+|R j ω-(Et j ω-E j ω)/t| := by
        simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (R j ω) 0 (R j ω-(Et j ω-E j ω)/t)
      _ ≤ E j ω+2*t*E j ω := add_le_add (hR j ω) (hd j)
      _ ≤ _ := by nlinarith [mul_nonneg (show 0≤1-2*t by linarith) (hE j ω)]
  simpa only [Finset.card_univ] using abs_prod_sub_prod_le_scaled univ
    (fun j => R j ω) (fun j => (Et j ω-E j ω)/t) (fun j => E j ω)
    (2*t) (by positivity) (fun j _ => hE j ω)
    (fun j _ => (hR j ω).trans (by linarith [hE j ω])) (fun j _ => hb j) (fun j _ => hd j)


theorem abs_jointMomentDifference_response (E Et R : I → Ω → ℝ)
    (q : Ω → ℝ) (g t err : ℝ) (ht : 0<t) (ht' : t≤1/4) (herr : 0≤err)
    (hE : ∀ j ω,0≤E j ω) (hR : ∀ j ω,|R j ω|≤E j ω)
    (happrox : ∀ j ω,|Et j ω-E j ω-t*R j ω|≤2*t^2*E j ω)
    (hEm : ∀ j,AEStronglyMeasurable (E j) μ)
    (hEtm : ∀ j,AEStronglyMeasurable (Et j) μ)
    (hRm : ∀ j,AEStronglyMeasurable (R j) μ)
    (hqm : AEStronglyMeasurable q μ)
    (hEt : ∀ j ω,0≤Et j ω ∧ Et j ω≤4*E j ω)
    (hEI : Integrable (fun ω => ∏ j,E j ω) μ)
    (hEqI : Integrable (fun ω => (∏ j,E j ω)*|q ω|) μ)
    (hcomp : ∀ s : Finset I, |jointMomentDifference μ q g
      (fun ω => ∏ j, if j∈s then E j ω else Et j ω)|≤err) :
    |jointMomentDifference μ q g (fun ω => ∏ j,R j ω)|≤
      2*t*Fintype.card I*2^Fintype.card I*((∫ ω,(∏ j,E j ω)*|q ω| ∂μ)+
        |g| *(∫ ω,∏ j,E j ω ∂μ))+2^Fintype.card I*err/t^Fintype.card I := by
  let F := fun ω => ∏ j,R j ω
  let D := fun ω => ∏ j,(Et j ω-E j ω)/t
  let P := fun ω => ∏ j,E j ω
  have hI (f : I → Ω → ℝ) (M : ℝ) (hM : 0≤M) (hf : ∀ j ω,|f j ω|≤M*E j ω)
      (hfm : ∀ j,AEStronglyMeasurable (f j) μ) :
      Integrable (fun ω => ∏ j,f j ω) μ ∧ Integrable (fun ω => (∏ j,f j ω)*q ω) μ := by
    have hpm := Finset.aestronglyMeasurable_fun_prod univ (fun j _ => hfm j)
    have hpt (ω : Ω) : |∏ j,f j ω|≤M^Fintype.card I*P ω := by
      simpa [P] using abs_prod_le_scaled univ (fun j => f j ω) (fun j => E j ω) M hM (fun j _ => hf j ω)
    refine ⟨(hEI.const_mul (M^Fintype.card I)).mono' hpm (Filter.Eventually.of_forall fun ω => by
      simpa only [Real.norm_eq_abs,P,Finset.abs_prod] using hpt ω),?_⟩
    apply (hEqI.const_mul (M^Fintype.card I)).mono' (hpm.mul hqm)
    filter_upwards with ω
    change |(∏ j,f j ω)*q ω|≤_
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_right (hpt ω) (abs_nonneg _)).trans_eq (by ring)
  have hF := hI R 1 (by norm_num) (fun j ω => by simpa using hR j ω) hRm
  have hD := hI (fun j ω => (Et j ω-E j ω)/t) (5/t) (by positivity) (fun j ω => by
    rw [abs_div,abs_of_pos ht,div_mul_eq_mul_div,div_le_div_iff_of_pos_right ht]
    have h := abs_sub_le (Et j ω) 0 (E j ω)
    simp only [sub_zero,zero_sub,abs_neg,abs_of_nonneg (hEt j ω).1,abs_of_nonneg (hE j ω)] at h
    linarith [hEt j ω |>.2]) (fun j => by
    simp only [div_eq_mul_inv]
    exact ((hEtm j).sub (hEm j)).mul aestronglyMeasurable_const)
  have hchoice (s : Finset I) := hI (fun j ω => if j∈s then E j ω else Et j ω) 4 (by norm_num)
    (fun j ω => by
      by_cases hs : j∈s
      · rw [if_pos hs,abs_of_nonneg (hE j ω)]
        linarith [hE j ω]
      · rw [if_neg hs,abs_of_nonneg (hEt j ω).1]
        exact (hEt j ω).2)
    (fun j => by by_cases hs : j∈s <;> simp [hs,hEm,hEtm])
  have hFD := abs_jointMomentDifference_sub_le q g F D P hF.1 hD.1 hF.2 hD.2 hEI hEqI
    (2*t*Fintype.card I*2^Fintype.card I) (by positivity)
    (Filter.Eventually.of_forall (response_product_difference_bound E Et R t ht ht' hE hR happrox))
  have hDD := abs_jointMomentDifference_finite_difference E Et q g t err ht herr (fun s => (hchoice s).1)
    (fun s => (hchoice s).2) hcomp
  have htri : |jointMomentDifference μ q g F|≤
      |jointMomentDifference μ q g F-jointMomentDifference μ q g D|+|jointMomentDifference μ q g D| := by
    simpa only [sub_zero] using abs_sub_le (jointMomentDifference μ q g F) (jointMomentDifference μ q g D) 0
  exact htri.trans (add_le_add hFD hDD)

end OrientedLines.Analysis

namespace OrientedLines.Analysis
open MeasureTheory ProbabilityTheory Finset Filter MvPolynomial
open scoped Topology ENNReal NNReal

variable {K Ω : Type*} [Fintype K] [DecidableEq K] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [DecidableEq K] in
theorem abs_eval_sq_le_weighted_monomial_squares (p : MvPolynomial K ℝ) (z : K → ℝ)
    (hc : ∑ d∈p.support,|p.coeff d|≤1) :
    (eval z p)^2≤∑ d∈p.support,|p.coeff d| *(eval z (monomial d 1))^2 := by
  have he : eval z p=∑ d∈p.support,p.coeff d*eval z (monomial d 1) := by
    conv_lhs => rw [p.as_sum]
    rw [eval_sum]
    apply sum_congr rfl
    intro d _
    simp [eval_monomial]
  rw [he]
  have h := sum_sq_le_sum_mul_sum_of_sq_le_mul p.support
    (f:=fun d => |p.coeff d|) (g:=fun d => |p.coeff d| *(eval z (monomial d 1))^2)
    (r:=fun d => p.coeff d*eval z (monomial d 1))
    (fun _ _ => abs_nonneg _) (fun _ _ => by positivity)
    (fun d _ => by rw [mul_pow,← mul_assoc,← pow_two,sq_abs])
  refine h.trans ?_
  have hh := mul_le_mul_of_nonneg_right hc (sum_nonneg (s:=p.support) (f:=fun d => |p.coeff d| *(eval z (monomial d 1))^2) fun _ _ => mul_nonneg (abs_nonneg _) (sq_nonneg _))
  simpa only [one_mul] using hh

omit [Fintype K] [DecidableEq K] in
theorem integral_sq_monomial_le (Z : Ω → K → ℝ) (hZ : AEStronglyMeasurable Z μ)
    (d : K →₀ ℕ) (m : ℕ) (hm : 1≤m) (hd : d.sum (fun _ a => a)≤m)
    (R : ℝ) (hR : 0≤R) (hZI : ∀ j,Integrable (fun ω => |Z ω j|^(2*m)) μ)
    (hZR : ∀ j,∫ ω,|Z ω j|^(2*m) ∂μ≤R) :
    Integrable (fun ω => (eval (Z ω) (monomial d 1))^2) μ ∧
      (∫ ω,(eval (Z ω) (monomial d 1))^2 ∂μ)≤(m+1:ℝ)^(2*m-1)*(1+m*R) := by
  let J := ↥d.support
  let a := fun (j : J) (ω : Ω) => |Z ω j|
  let D := fun ω => 1+∑ j : J,a j ω
  have hD (ω : Ω) : 1≤D ω := by
    dsimp [D,a]; linarith [Finset.sum_nonneg (s:=univ) fun (j:J) _ => abs_nonneg (Z ω j)]
  have hb (ω : Ω) : (eval (Z ω) (monomial d 1))^2≤D ω^(2*m) := by
    have hmono : |eval (Z ω) (monomial d 1)|≤D ω^m := by
      rw [eval_monomial,one_mul,Finsupp.prod,abs_prod]
      simp only [abs_pow]
      calc
        _ ≤ ∏ j∈d.support,D ω^(d j) := by
          apply prod_le_prod (fun _ _ => by positivity)
          intro j hj
          apply pow_le_pow_left₀ (abs_nonneg _)
          have h := Finset.single_le_sum (s:=univ) (f:=fun j : J => a j ω) (fun _ _ => abs_nonneg _) (mem_univ ⟨j,hj⟩)
          dsimp [D,a] at *
          linarith
        _ = D ω^(d.sum (fun _ a => a)) := by rw [Finsupp.sum,prod_pow_eq_pow_sum]
        _ ≤ _ := pow_le_pow_right₀ (hD ω) hd
    simpa only [sq_abs,← pow_mul,mul_comm m 2] using pow_le_pow_left₀ (abs_nonneg _) hmono 2
  have hDint := integral_one_add_sum_pow_le a
    (fun j => by simpa only [Real.norm_eq_abs] using ((continuous_apply (j:K)).comp_aestronglyMeasurable hZ).norm)
    (fun _ _ => abs_nonneg _) (2*m) (by omega) R (fun j => hZI j) (fun j => hZR j)
  have hfa : AEStronglyMeasurable (fun ω => (eval (Z ω) (monomial d 1))^2) μ :=
    ((MvPolynomial.continuous_eval (monomial d 1)).comp_aestronglyMeasurable hZ).pow 2
  have hfi : Integrable (fun ω => (eval (Z ω) (monomial d 1))^2) μ :=
    hDint.1.mono' hfa (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact hb ω)
  refine ⟨hfi,(integral_mono hfi hDint.1 hb).trans (hDint.2.trans ?_)⟩
  have hcard : Fintype.card J≤m := by
    change Fintype.card ↥d.support≤m
    rw [Fintype.card_coe]
    exact (card_support_le_degree d).trans hd
  have hcard' : (Fintype.card J:ℝ)≤m := by exact_mod_cast hcard
  gcongr

theorem integral_sq_polynomial_le (Z : Ω → K → ℝ) (hZ : AEStronglyMeasurable Z μ)
    (p : MvPolynomial K ℝ) (m : ℕ) (hm : 1≤m) (hp : p.totalDegree≤m)
    (hc : ∑ d∈p.support,|p.coeff d|≤1)
    (R : ℝ) (hR : 0≤R) (hZI : ∀ j,Integrable (fun ω => |Z ω j|^(2*m)) μ)
    (hZR : ∀ j,∫ ω,|Z ω j|^(2*m) ∂μ≤R) :
    Integrable (fun ω => (eval (Z ω) p)^2) μ ∧
      (∫ ω,(eval (Z ω) p)^2 ∂μ)≤(m+1:ℝ)^(2*m-1)*(1+m*R) := by
  let M := (m+1:ℝ)^(2*m-1)*(1+m*R)
  let F := fun d ω => |p.coeff d| *(eval (Z ω) (monomial d 1))^2
  have hF (d : K →₀ ℕ) (hd : d∈p.support) :=
    integral_sq_monomial_le Z hZ d m hm ((le_totalDegree hd).trans hp) R hR hZI hZR
  have hFI (d : K →₀ ℕ) (hd : d∈p.support) : Integrable (F d) μ := (hF d hd).1.const_mul _
  have hSum := integrable_finsetSum _ hFI
  have hfa := ((MvPolynomial.continuous_eval p).comp_aestronglyMeasurable hZ).pow 2
  have hI : Integrable (fun ω => (eval (Z ω) p)^2) μ :=
    hSum.mono' hfa (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
      exact abs_eval_sq_le_weighted_monomial_squares p (Z ω) hc)
  refine ⟨hI,(integral_mono hI hSum (fun ω => abs_eval_sq_le_weighted_monomial_squares p (Z ω) hc)).trans ?_⟩
  rw [integral_finsetSum _ hFI]
  calc
    _ ≤ ∑ d∈p.support,|p.coeff d| *M := sum_le_sum fun d hd => by
      change (∫ ω,|p.coeff d| *(eval (Z ω) (monomial d 1))^2 ∂μ)≤_
      rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hF d hd).2 (abs_nonneg _)
    _ = (∑ d∈p.support,|p.coeff d|)*M := by rw [sum_mul]
    _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hc (show 0≤M by dsimp [M]; positivity)

end OrientedLines.Analysis

namespace OrientedLines.Analysis
open MeasureTheory Finset
open scoped ENNReal NNReal
variable {Ω Ω' I : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] {μ : Measure Ω} {ρ : Measure Ω'}
variable [IsProbabilityMeasure μ] [IsProbabilityMeasure ρ] [Fintype I]

theorem integral_sq_energy_product_le (E : I → Ω → ℝ) (hE : ∀ j,AEStronglyMeasurable (E j) μ)
    (hE₀ : ∀ j ω,0≤E j ω) (hn : 1≤Fintype.card I) (Q : ℝ)
    (hEI : ∀ j,Integrable (fun ω => E j ω^(2*Fintype.card I)) μ)
    (hEQ : ∀ j,∫ ω,E j ω^(2*Fintype.card I) ∂μ≤Q) :
    Integrable (fun ω => (∏ j,E j ω)^2) μ ∧
      (∫ ω,(∏ j,E j ω)^2 ∂μ)≤(Fintype.card I+1:ℝ)^(2*Fintype.card I-1)*(1+Fintype.card I*Q) := by
  let D := fun ω => 1+∑ j,E j ω
  have hD (ω : Ω) : 0≤D ω := add_nonneg (by norm_num) (sum_nonneg fun j _ => hE₀ j ω)
  have hpt (ω : Ω) : (∏ j,E j ω)^2≤D ω^(2*Fintype.card I) := by
    have hh : ∏ j,E j ω≤D ω^Fintype.card I := by
      calc
        _ ≤ ∏ _j : I,D ω := prod_le_prod (fun j _ => hE₀ j ω) (fun j _ => by
          have h := single_le_sum (s:=univ) (f:=fun j => E j ω) (fun j _ => hE₀ j ω) (mem_univ j)
          dsimp [D]; linarith)
        _ = _ := by simp
    simpa only [← pow_mul,mul_comm (Fintype.card I) 2] using pow_le_pow_left₀ (prod_nonneg fun j _ => hE₀ j ω) hh 2
  have hDI := integral_one_add_sum_pow_le E hE hE₀ (2*Fintype.card I) (by omega) Q hEI hEQ
  have hI : Integrable (fun ω => (∏ j,E j ω)^2) μ :=
    hDI.1.mono' ((Finset.aestronglyMeasurable_fun_prod univ (fun j _ => hE j)).pow 2)
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
        exact hpt ω)
  exact ⟨hI,(integral_mono hI hDI.1 hpt).trans hDI.2⟩

theorem integral_joint_response_envelope (F q : Ω → ℝ) (g : Ω' → ℝ)
    (hFm : AEStronglyMeasurable F μ) (hqm : AEStronglyMeasurable q μ)
    (hgm : AEStronglyMeasurable g ρ) (hF₀ : ∀ ω,0≤F ω)
    (M W : ℝ) (hM : 0≤M) (hW : 0≤W)
    (hFI : Integrable (fun ω => F ω^2) μ)
    (hqI : Integrable (fun ω => q ω^2) μ)
    (hgI : Integrable (fun ω => g ω^2) ρ)
    (hFM : ∫ ω,F ω^2 ∂μ≤M) (hqW : ∫ ω,q ω^2 ∂μ≤W)
    (hgW : ∫ ω,g ω^2 ∂ρ≤W) :
    Integrable F μ ∧ Integrable (fun ω => F ω*|q ω|) μ ∧
      (∫ ω,F ω*|q ω| ∂μ)+|∫ ω,g ω ∂ρ| *(∫ ω,F ω ∂μ)≤2*Real.sqrt M*Real.sqrt W := by
  let : ENNReal.HolderTriple 2 2 1 := ⟨by
    rw [← ENNReal.ofReal_ofNat 2, ← ENNReal.ofReal_inv_of_pos (by norm_num : (0:ℝ)<2), ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hF : MemLp F 2 μ := (memLp_two_iff_integrable_sq hFm).mpr hFI
  have hq : MemLp q 2 μ := (memLp_two_iff_integrable_sq hqm).mpr hqI
  have hg : MemLp g 2 ρ := (memLp_two_iff_integrable_sq hgm).mpr hgI
  have hFI' := hF.integrable (by norm_num)
  have hqI' : Integrable (fun ω => F ω*|q ω|) μ := by
    exact (show Integrable (F * fun ω => |q ω|) μ by simpa only [Real.norm_eq_abs] using hF.integrable_mul hq.norm)
  have h₁ := abs_integral_mul_le (f:=F) (g:=fun ω => |q ω|) hFI
    (by simpa only [sq_abs] using hqI) hqI'
  have h₂ := abs_integral_mul_le (f:=F) (g:=fun _ => 1) hFI
    (by simp) (by simpa using hFI')
  have h₃ := abs_integral_mul_le (f:=g) (g:=fun _ => 1) hgI
    (by simp) (by simpa using hg.integrable (by norm_num))
  simp only [mul_one,one_pow,integral_const,probReal_univ,smul_eq_mul,Real.sqrt_one] at h₂ h₃
  have h₁' : (∫ ω,F ω*|q ω| ∂μ)≤Real.sqrt M*Real.sqrt W :=
    (le_abs_self _).trans (h₁.trans (by rw [show (∫ ω,|q ω|^2 ∂μ)=(∫ ω,q ω^2 ∂μ) by simp only [sq_abs]]; gcongr))
  have h₂' : (∫ ω,F ω ∂μ)≤Real.sqrt M := (le_abs_self _).trans (h₂.trans (Real.sqrt_le_sqrt hFM))
  have h₃' : |∫ ω,g ω ∂ρ|≤Real.sqrt W := h₃.trans (Real.sqrt_le_sqrt hgW)
  refine ⟨hFI',hqI',?_⟩
  calc
    _ ≤ Real.sqrt M*Real.sqrt W+Real.sqrt W*Real.sqrt M := add_le_add h₁'
      (mul_le_mul h₃' h₂' (integral_nonneg hF₀) (Real.sqrt_nonneg _))
    _ = _ := by ring
end OrientedLines.Analysis

namespace OrientedLines.Analysis

theorem response_rate_balance (n : ℕ) (R : ℝ) (hR : 1≤R) :
    let u := R^(-(1:ℝ)/(n+1))
    let t := u/4
    0<t ∧ t≤1/4 ∧ R⁻¹/t^n=4^n*u := by
  dsimp only
  let u := R^(-(1:ℝ)/(n+1))
  have hR₀ : 0<R := by linarith
  have hu : 0<u := Real.rpow_pos_of_pos hR₀ _
  have hu₁ : u≤1 := by
    dsimp [u]
    exact Real.rpow_le_one_of_one_le_of_nonpos hR (div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity))
  have hpow : u^(n+1)=R⁻¹ := by
    dsimp [u]
    rw [← Real.rpow_natCast,← Real.rpow_mul hR₀.le]
    have hn : (n:ℝ)+1≠0 := by positivity
    rw [Nat.cast_add,Nat.cast_one,show (-(1:ℝ)/(n+1))*((n:ℝ)+1)=(-1) by field_simp,Real.rpow_neg_one]
  refine ⟨by positivity,by linarith,?_⟩
  change R⁻¹/(u/4)^n=4^n*u
  rw [← hpow,pow_succ,div_pow]
  field_simp

theorem response_rate_of_all_small_t (n : ℕ) {R a b K F : ℝ}
    (hR : 1≤R) (_ha : 0≤a) (_hb : 0≤b) (_hK : 0≤K)
    (h : ∀ t : ℝ, 0<t → t≤1/4 → |F|≤a*t+b*(K/R)/t^n) :
    |F|≤(a/4+b*K*4^n)*R^(-(1:ℝ)/(n+1)) := by
  let u := R^(-(1:ℝ)/(n+1))
  let t := u/4
  obtain ⟨ht,ht',he⟩ := response_rate_balance n R hR
  change 0<t at ht
  change t≤1/4 at ht'
  change R⁻¹/t^n=4^n*u at he
  calc
    _ ≤ a*t+b*(K/R)/t^n := h t ht ht'
    _ = a*t+b*K*(R⁻¹/t^n) := by ring
    _ = _ := by rw [he]; dsimp [t,u]; ring
end OrientedLines.Analysis
