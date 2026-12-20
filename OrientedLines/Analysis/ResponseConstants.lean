module

public import OrientedLines.Analysis.CountableResponse

/-! # Uniform dependence of the comparison constants on degree and energy moments -/

@[expose] public section
namespace OrientedLines.Analysis
open MeasureTheory
open scoped NNReal
set_option maxHeartbeats 2000000

private theorem pow_bound_add {K a b : ℝ} {r s : ℕ} (hK : 2≤K)
    (ha : a≤K^r) (hb : b≤K^s) : a+b≤K^(max r s+1) := by
  have h₁ : a≤K^(max r s) := ha.trans (pow_le_pow_right₀ (by linarith) (le_max_left _ _))
  have h₂ : b≤K^(max r s) := hb.trans (pow_le_pow_right₀ (by linarith) (le_max_right _ _))
  rw [pow_succ]
  nlinarith [pow_nonneg (by linarith : 0≤K) (max r s)]

private theorem pow_bound_mul {K a b : ℝ} {r s : ℕ} (hb₁ : 0≤b)
    (ha : a≤K^r) (hb : b≤K^s) (ha₀ : 0≤K^r) : a*b≤K^(r+s) := by
  rw [pow_add]
  exact mul_le_mul ha hb hb₁ ha₀

private theorem sqrt_pow_bound {K a : ℝ} {r : ℕ} (hK : 1≤K) (ha : a≤K^r) :
    Real.sqrt a≤K^r := by
  refine (Real.sqrt_le_sqrt ha).trans ?_
  have h : 1≤K^r := one_le_pow₀ hK
  nlinarith [Real.sq_sqrt (show 0≤K^r by positivity),Real.sqrt_nonneg (K^r)]

theorem streamProductMoment_le_power {n : ℕ} (hn : 1≤n) {K C D Q : ℝ}
    (hK : 100000000≤K) (hnK : (n:ℝ)+1≤K)
    (hC : 0≤C) (hD : 0≤D) (hQ : 0≤Q)
    (hCK : C≤K^2) (hDK : D≤K^2) (hQK : Q≤K^(4*n)) :
    streamProductMoment C D Q n≤K^(250*n+4) := by
  have hK₀ : 0≤K := by linarith
  have hK₁ : 1≤K := by linarith
  have hK₂ : 2≤K := by linarith
  have hB : 1+2*C≤K^3 := by
    calc
      1+2*C ≤ 3*K^2 := by nlinarith [one_le_pow₀ hK₁ (n:=2)]
      _ ≤ K^3 := by rw [show K^3=K*K^2 by ring]; exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg K)
  have h₁ : (1+2*C)^2≤K^6 := by
    simpa only [← pow_mul] using pow_le_pow_left₀ (by positivity : 0≤1+2*C) hB 2
  have h₂ : 2596*(1+2*C)^16*D≤K^51 := by
    calc
      _ ≤ K*(K^3)^16*K^2 := by
        gcongr
        · linarith
      _ = K^51 := by ring
  have h₃ : (2*1298^2)*(1+2*C)^34*D≤K^105 := by
    calc
      _ ≤ K*(K^3)^34*K^2 := by
        gcongr
        · linarith
      _ = K^105 := by ring
  have hx : 1+(1+2*C)^2+2596*(1+2*C)^16*D+(2*1298^2)*(1+2*C)^34*D≤K^106 := by
    have h₁' := h₁.trans (pow_le_pow_right₀ hK₁ (by norm_num : 6≤105))
    have h₂' := h₂.trans (pow_le_pow_right₀ hK₁ (by norm_num : 51≤105))
    have h₀ : 1≤K^105 := one_le_pow₀ hK₁
    rw [pow_succ]
    nlinarith [show 4*K^105≤K^105*K by rw [mul_comm 4 (K^105)]; exact mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hK₀ _)]
  have hk : 8*(1+(1+2*C)^2+2596*(1+2*C)^16*D+(2*1298^2)*(1+2*C)^34*D)≤K^107 := by
    rw [show (107:ℕ)=1+106 by norm_num,pow_add,pow_one]
    gcongr
    linarith
  have hnQ : 1+(n:ℝ)*Q≤K^(4*n+2) := by
    have h := pow_bound_mul hQ (show (n:ℝ)≤K^1 by simpa using (show (n:ℝ)≤K by linarith)) hQK (pow_nonneg hK₀ _)
    have he := pow_bound_add hK₂ (show (1:ℝ)≤K^0 by simp) h
    convert he using 1 <;> congr 1 <;> omega
  unfold streamProductMoment
  calc
    _ ≤ (K^107)^(2*n)*K^(2*n-1)*K^(4*n+2) := by gcongr
    _ = K^(107*(2*n)+(2*n-1)+(4*n+2)) := by rw [← pow_mul,← pow_add,← pow_add]
    _ ≤ K^(250*n+4) := pow_le_pow_right₀ hK₁ (by omega)

theorem affineComparisonMoment_le_power {n m : ℕ} (hm : 1≤m) {K M : ℝ}
    (hK : 100000000≤K) (hExp : 2*Real.exp (1/2)≤K) (hmK : (2*m:ℕ)≤K)
    (hM : M≤K^(250*n+4)) :
    affineComparisonMoment m 1 m M≤K^(250*n+6*m+14) := by
  have hK₀ : 0≤K := by linarith
  have hK₁ : 1≤K := by linarith
  have hK₂ : 2≤K := by linarith
  have hmK' : (m:ℝ)+1≤K := by
    push_cast at hmK
    have : (1:ℝ)≤m := by exact_mod_cast hm
    linarith
  have hfac (j : ℕ) (hj : (j:ℝ)≤K) : (j.factorial:ℝ)≤K^j := by
    exact (by exact_mod_cast Nat.factorial_le_pow j : (j.factorial:ℝ)≤(j:ℝ)^j).trans (pow_le_pow_left₀ (by positivity) hj _)
  have hF₁ : (m.factorial:ℝ)≤K^m := hfac m (by linarith)
  have hF₂ : ((2*m:ℕ).factorial:ℝ)≤K^(2*m) := hfac _ hmK
  have hA (j : ℕ) (hj : (j.factorial:ℝ)≤K^j) :
      (m:ℝ)*(2*Real.exp (1/2)*(j.factorial:ℝ))≤K^(j+2) := by
    calc
      _ ≤ K*(K*K^j) := by gcongr; linarith
      _ = K^(j+2) := by rw [pow_add,pow_two]; ring
  have hB₁ : 1+(m:ℝ)*(2*Real.exp (1/2)*(m.factorial:ℝ))≤K^(m+3) := by
    have h := pow_bound_add hK₂ (show (1:ℝ)≤K^0 by simp) (hA m hF₁)
    simpa only [Nat.zero_max,show m+2+1=m+3 by omega] using h
  have hB₂ : (1+2*(1:ℝ))^(2*m)+(m:ℝ)*(2*Real.exp (1/2)*((2*m:ℕ).factorial:ℝ))≤K^(2*m+3) := by
    have h := pow_bound_add hK₂ (pow_le_pow_left₀ (by norm_num : (0:ℝ)≤1+2*1) (show 1+2*(1:ℝ)≤K by linarith) (2*m)) (hA (2*m) hF₂)
    simpa only [max_eq_right (show 2*m≤2*m+2 by omega),show 2*m+2+1=2*m+3 by omega] using h
  have hW : (m+1:ℝ)^(2*m-1)*((1+2*(1:ℝ))^(2*m)+(m:ℝ)*(2*Real.exp (1/2)*((2*m:ℕ).factorial:ℝ)))≤K^(4*m+3) := by
    calc
      _ ≤ K^(2*m)*K^(2*m+3) := by
        gcongr
        exact (pow_le_pow_left₀ (by positivity : 0≤(m+1:ℝ)) hmK' _).trans (pow_le_pow_right₀ hK₁ (by omega))
      _ = _ := by rw [← pow_add]; congr 1; omega
  unfold affineComparisonMoment
  calc
    _ ≤ K^4*(K^m*K^(m+3))*K^(4*m+3)*K^(250*n+4) := by
      gcongr
      · linarith
      · exact (pow_le_pow_left₀ (by positivity : 0≤(m+1:ℝ)) hmK' _).trans (pow_le_pow_right₀ hK₁ (by omega))
      · exact sqrt_pow_bound hK₁ hW
      · exact sqrt_pow_bound hK₁ hM
    _ = K^(250*n+6*m+14) := by rw [← pow_add,← pow_add,← pow_add,← pow_add]; congr 1; omega

theorem comparison_prefactor_le_power {n m : ℕ} (hm : 1≤m) {K C D Q : ℝ}
    (hK : 100000000≤K) (hExp : 2*Real.exp (1/2)≤K)
    (hnK : (n:ℝ)+1≤K) (hmK : (2*m:ℕ)≤K)
    (hC : 0≤C) (hD : 0≤D) (hQ : 0≤Q)
    (hCK : C≤K^2) (hDK : D≤K^2) (hQK : Q≤K^(4*n)) (hn : 1≤n) :
    (2/3)*((m:ℝ)+3*m^2+3*m^3+m^4)*affineComparisonMoment m 1 m (streamProductMoment C D Q n)≤K^(250*n+6*m+20) := by
  have hK₀ : 0≤K := by linarith
  have hK₁ : 1≤K := by linarith
  have hmK' : (m:ℝ)≤K := by push_cast at hmK; linarith
  have hm₁ : 1≤(m:ℝ) := by exact_mod_cast hm
  have hA : affineComparisonMoment m 1 m (streamProductMoment C D Q n)≤K^(250*n+6*m+14) :=
    affineComparisonMoment_le_power hm hK hExp hmK (streamProductMoment_le_power hn hK hnK hC hD hQ hCK hDK hQK)
  have hB : (2/3)*((m:ℝ)+3*m^2+3*m^3+m^4)≤K^6 := by
    have h₁ : (m:ℝ)≤K^4 :=
      hmK'.trans (by simpa only [pow_one] using pow_le_pow_right₀ hK₁ (show 1≤4 by norm_num))
    have h₂ : (m:ℝ)^2≤K^4 := (pow_le_pow_left₀ (by positivity) hmK' _).trans (pow_le_pow_right₀ hK₁ (by norm_num))
    have h₃ : (m:ℝ)^3≤K^4 := (pow_le_pow_left₀ (by positivity) hmK' _).trans (pow_le_pow_right₀ hK₁ (by norm_num))
    have h₄ : (m:ℝ)^4≤K^4 := pow_le_pow_left₀ (by positivity) hmK' _
    calc
      _ ≤ 8*K^4 := by linarith
      _ ≤ K^6 := by rw [show K^6=K^2*K^4 by ring]; exact mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hK₀ _)
  calc
    _ ≤ K^6*K^(250*n+6*m+14) := by
      apply mul_le_mul hB hA
      · exact affineComparisonMoment_nonneg (by positivity) (by norm_num) _
      · positivity
    _ = _ := by rw [← pow_add]; congr 1; omega

theorem countable_response_prefactor_le_power {n m : ℕ} (hn : 1≤n) (hm : 1≤m)
    {K C D Q A₀ : ℝ} (hK : 100000000≤K) (hExp : 2*Real.exp (1/2)≤K)
    (hnK : (n:ℝ)+1≤K) (hmK : (2*m:ℕ)≤K)
    (hC : 0≤C) (hD : 0≤D) (hQ : 0≤Q) (hA₀ : 0≤A₀)
    (hCK : C≤K) (hDK : D≤K) (hQK : Q≤K^(2*n)) (hAK : A₀≤K) :
    let M := (n+1:ℝ)^(2*n-1)*(1+n*Q)
    let W := (m+1:ℝ)^(2*m-1)*(1+m*(2*Real.exp (1/2)*((2*m:ℕ).factorial:ℝ)))
    let J := (2/3)*((m:ℝ)+3*m^2+3*m^3+m^4)*affineComparisonMoment m 1 m
      (streamProductMoment (4*C) (32*D) (4^(2*n)*Q) n)
    n*2^n*Real.sqrt M*Real.sqrt W+2^n*J*A₀*4^n≤K^(300*(n+m+1)) := by
  dsimp only
  have hK₀ : 0≤K := by linarith
  have hK₁ : 1≤K := by linarith
  have hK₂ : 2≤K := by linarith
  have hmK' : (m:ℝ)+1≤K := by
    push_cast at hmK
    have : (1:ℝ)≤m := by exact_mod_cast hm
    linarith
  have hM : (n+1:ℝ)^(2*n-1)*(1+n*Q)≤K^(4*n+2) := by
    have h₁ : 1+(n:ℝ)*Q≤K^(2*n+2) := by
      have h := pow_bound_mul hQ (show (n:ℝ)≤K^1 by simpa using (show (n:ℝ)≤K by linarith)) hQK (pow_nonneg hK₀ _)
      have he := pow_bound_add hK₂ (show (1:ℝ)≤K^0 by simp) h
      convert he using 1 <;> congr 1 <;> omega
    calc
      _ ≤ K^(2*n)*K^(2*n+2) := by
        gcongr
        exact (pow_le_pow_left₀ (by positivity : 0≤(n+1:ℝ)) hnK _).trans (pow_le_pow_right₀ hK₁ (by omega))
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hW : (m+1:ℝ)^(2*m-1)*(1+m*(2*Real.exp (1/2)*((2*m:ℕ).factorial:ℝ)))≤K^(4*m+3) := by
    have hfac : ((2*m:ℕ).factorial:ℝ)≤K^(2*m) :=
      (by exact_mod_cast Nat.factorial_le_pow (2*m) : ((2*m:ℕ).factorial:ℝ)≤((2*m:ℕ):ℝ)^(2*m)).trans
      (pow_le_pow_left₀ (by positivity) hmK _)
    have h₁ : (m:ℝ)*(2*Real.exp (1/2)*((2*m:ℕ).factorial:ℝ))≤K^(2*m+2) := by
      calc
        _ ≤ K*(K*K^(2*m)) := by gcongr; linarith
        _ = _ := by rw [pow_add,pow_two]; ring
    have h₂ : 1+(m:ℝ)*(2*Real.exp (1/2)*((2*m:ℕ).factorial:ℝ))≤K^(2*m+3) := by
      have h := pow_bound_add hK₂ (show (1:ℝ)≤K^0 by simp) h₁
      simpa only [Nat.zero_max,show 2*m+2+1=2*m+3 by omega] using h
    calc
      _ ≤ K^(2*m)*K^(2*m+3) := by
        gcongr
        exact (pow_le_pow_left₀ (by positivity : 0≤(m+1:ℝ)) hmK' _).trans (pow_le_pow_right₀ hK₁ (by omega))
      _ = _ := by rw [← pow_add]; congr 1; omega
  have hJ := comparison_prefactor_le_power hm hK hExp hnK hmK
    (show 0≤4*C by positivity) (show 0≤32*D by positivity) (show 0≤4^(2*n)*Q by positivity)
    (show 4*C≤K^2 by nlinarith) (show 32*D≤K^2 by nlinarith)
    (show 4^(2*n)*Q≤K^(4*n) by
      calc
        _ ≤ K^(2*n)*K^(2*n) := by gcongr; linarith
        _ = _ := by rw [← pow_add]; congr 1; omega) hn
  have hJ₀ : 0≤(2/3)*((m:ℝ)+3*m^2+3*m^3+m^4)*affineComparisonMoment m 1 m
      (streamProductMoment (4*C) (32*D) (4^(2*n)*Q) n) := by
    have h := affineComparisonMoment_nonneg (M:=streamProductMoment (4*C) (32*D) (4^(2*n)*Q) n) (by positivity : 0≤(m:ℝ)) (by norm_num : (0:ℝ)≤1) m
    positivity
  have h₁ : (n:ℝ)*2^n*Real.sqrt ((n+1:ℝ)^(2*n-1)*(1+n*Q))*Real.sqrt ((m+1:ℝ)^(2*m-1)*(1+m*(2*Real.exp (1/2)*((2*m:ℕ).factorial:ℝ))))≤K^(5*n+4*m+6) := by
    calc
      _ ≤ K*K^n*K^(4*n+2)*K^(4*m+3) := by
        gcongr
        · linarith
        · exact sqrt_pow_bound hK₁ hM
        · exact sqrt_pow_bound hK₁ hW
      _ = _ := by rw [← pow_succ',← pow_add,← pow_add]; congr 1; omega
  have h₂ : (2:ℝ)^n*((2/3)*((m:ℝ)+3*m^2+3*m^3+m^4)*affineComparisonMoment m 1 m
      (streamProductMoment (4*C) (32*D) (4^(2*n)*Q) n))*A₀*4^n≤K^(252*n+6*m+21) := by
    calc
      _ ≤ K^n*K^(250*n+6*m+20)*K*K^n := by gcongr; linarith
      _ = _ := by rw [← pow_add,← pow_succ,← pow_add]; congr 1; omega
  have h := pow_bound_add hK₂ h₁ h₂
  exact h.trans (pow_le_pow_right₀ hK₁ (by omega))
theorem countable_polarisation_prefactor_le_power {n m : ℕ} (hn : 1≤n) (hm : 1≤m)
    {K C D Q A₀ : ℝ} (hK : 100000000≤K) (hExp : 2*Real.exp (1/2)≤K)
    (hnK : (n:ℝ)+1≤K) (hmK : (2*m:ℕ)≤K)
    (hC : 0≤C) (hD : 0≤D) (hQ : 0≤Q) (hA₀ : 0≤A₀)
    (hCK : C≤K) (hDK : D≤K) (hQK : Q≤K^(2*n)) (hAK : A₀≤K) :
    2^n*A₀*((2/3)*((m:ℝ)+3*m^2+3*m^3+m^4)*affineComparisonMoment m 1 m
      (streamProductMoment C D Q n))≤K^(300*(n+m+1)) := by
  have hK₁ : 1≤K := by linarith
  have hJ := comparison_prefactor_le_power hm hK hExp hnK hmK hC hD hQ
    (hCK.trans (by nlinarith)) (hDK.trans (by nlinarith))
    (hQK.trans (pow_le_pow_right₀ hK₁ (by omega))) hn
  have hJ₀ : 0≤(2/3)*((m:ℝ)+3*m^2+3*m^3+m^4)*affineComparisonMoment m 1 m
      (streamProductMoment C D Q n) := by
    have h := affineComparisonMoment_nonneg (M:=streamProductMoment C D Q n) (by positivity : 0≤(m:ℝ)) (by norm_num : (0:ℝ)≤1) m
    positivity
  calc
    _ ≤ K^n*K*K^(250*n+6*m+20) := by gcongr; linarith
    _ = K^(n+1+(250*n+6*m+20)) := by rw [← pow_succ,← pow_add]
    _ ≤ _ := pow_le_pow_right₀ hK₁ (by omega)

theorem jointMomentDifference_of_degree_zero {Ω Ω' K : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    (μ : MeasureTheory.Measure Ω) (ρ : MeasureTheory.Measure Ω') [MeasureTheory.IsProbabilityMeasure ρ]
    (p : MvPolynomial K ℝ) (hp : p.totalDegree≤0) (F : Ω → ℝ)
    (Z : Ω → K → ℝ) (G : Ω' → K → ℝ) :
    jointMomentDifference μ (fun ω => MvPolynomial.eval (Z ω) p)
      (∫ z,MvPolynomial.eval (G z) p ∂ρ) F=0 := by
  classical
  have hc := MvPolynomial.totalDegree_eq_zero_iff_eq_C.mp (Nat.eq_zero_of_le_zero hp)
  rw [hc]
  simp only [MvPolynomial.eval_C,jointMomentDifference,MeasureTheory.integral_const,
    MeasureTheory.probReal_univ,smul_eq_mul,one_mul]
  rw [MeasureTheory.integral_mul_const]
  ring

end OrientedLines.Analysis

namespace OrientedLines.Analysis
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial ContinuousLinearMap
open scoped Topology ENNReal NNReal RealInnerProductSpace
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
variable {K X : Type*} [Fintype K] [DecidableEq K]
variable [TopologicalSpace X] [SecondCountableTopology X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
variable (μ : Measure X) [IsProbabilityMeasure μ]
set_option maxHeartbeats 2000000
theorem abs_countable_quadratic_response_rate_power_bound {n : ℕ} (hn : 1≤n)
    (ξ : X → ℝ) (hξ : Continuous ξ) (hb : ∀ x, |ξ x|≤1)
    (hmean : ∫ x, ξ x ∂μ=0) (hthird : ∫ x, ξ x^3 ∂μ=0)
    (V : Fin n → Submodule ℝ H) (x : Fin n → H)
    (L : Fin n → ℕ → H →L[ℝ] H) (hL : ∀ j b c z,L j b (L j c z)=0)
    (A : K → ℕ → ℝ) (p : MvPolynomial K ℝ) (m : ℕ) (hm : 1≤m)
    (hp : p.totalDegree≤m) (hcoeff : ∑ d∈p.support,|p.coeff d|≤1)
    {C D Q Q' η : ℝ} (hC : 0≤C) (hD : 0≤D) (hQ : 0≤Q) (hQ' : 0≤Q') (hη : 0≤η)
    (hbound : ∀ j b, ‖L j b‖≤C)
    (hsum : ∀ j (S : Finset ℕ) y, ∑ b∈S,(‖L j b y‖^2+‖ContinuousLinearMap.adjoint (L j b) y‖^2)≤D*‖y‖^2)
    (hcancel : ∀ j k,Tendsto (fun N => ∑ b∈range N,A k b • L j b) atTop (𝓝 0))
    (hmom : ∀ N j, ∫ e, (partialStreamEnergy (V j) (x j) (L j) ξ N e)^(2*n) ∂(Measure.infinitePi fun _ : ℕ => μ)≤Q)
    (hmom' : ∀ N j, ∫ e, (partialStreamEnergy (V j) (x j) (L j) ξ N e)^(4*n) ∂(Measure.infinitePi fun _ : ℕ => μ)≤Q')
    (hA : ∀ k b, |A k b|≤η) (hAs : ∀ k,Summable (fun b => (A k b)^2))
    (hA₂ : ∀ k, ∑' b,(A k b)^2≤1)
    (S : (ℕ → X) → Fin n → H →L[ℝ] H) (Z : (ℕ → X) → K → ℝ) (G : (ℕ → ℝ) → K → ℝ)
    (hSt : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => μ) (fun N e j => ∑ b∈range N,ξ (e b) • L j b) atTop S)
    (hZt : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => μ) (fun N e j => ∑ b∈range N,A j b*ξ (e b)) atTop Z)
    (hGt : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
      (fun N z j => ∑ b∈range N,(Real.sqrt (∫ x, ξ x^2 ∂μ)*A j b)*z b) atTop G)
    (B : Fin n → H →L[ℝ] H) (hB : ∀ j,‖B j‖≤1)
    (hsym : ∀ j x y,⟪B j x,y⟫=⟪x,B j y⟫)
    (R₀ A₀ : ℝ) (hR₀ : 1≤R₀) (hA₀ : 0≤A₀) (hηR : η≤A₀/R₀)
    (U : ℝ) (hU : 100000000≤U) (hExp : 2*Real.exp (1/2)≤U)
    (hnU : (n:ℝ)+1≤U) (hmU : (2*m:ℕ)≤U)
    (hCU : C≤U) (hDU : D≤U) (hQU : Q≤U^(2*n)) (hAU : A₀≤U) :
    let ν := Measure.infinitePi fun _ : ℕ => μ
    let ρ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
    let Y := fun e j => transformedMinimizer (V j) (x j) (1+S e j)
    let F := fun e => ∏ j,⟪Y e j,B j (Y e j)⟫
    |jointMomentDifference ν (fun e => eval (Z e) p) (∫ z,eval (G z) p ∂ρ) F|≤
      U^(300*(n+m+1))*R₀^(-(1:ℝ)/(n+1)) := by
  dsimp only
  refine (abs_countable_quadratic_response_rate_of_limits μ hn ξ hξ hb hmean hthird V x L hL
    A p m hm hp hcoeff hC hD hQ hQ' hη hbound hsum hcancel hmom hmom' hA hAs hA₂ S Z G hSt hZt hGt
    B hB hsym R₀ A₀ hR₀ hA₀ hηR).trans ?_
  exact mul_le_mul_of_nonneg_right
    (countable_response_prefactor_le_power hn hm hU hExp hnU hmU hC hD hQ hA₀ hCU hDU hQU hAU)
    (Real.rpow_nonneg (by linarith) _)

theorem abs_countable_polarised_energy_rate_power_bound {n : ℕ} (hn : 1≤n)
    (ξ : X → ℝ) (hξ : Continuous ξ) (hb : ∀ x, |ξ x|≤1)
    (hmean : ∫ x, ξ x ∂μ=0) (hthird : ∫ x, ξ x^3 ∂μ=0)
    (V : Fin n → Submodule ℝ H) (x y : Fin n → H)
    (L : Fin n → ℕ → H →L[ℝ] H) (hL : ∀ j b c z,L j b (L j c z)=0)
    (A : K → ℕ → ℝ) (p : MvPolynomial K ℝ) (m : ℕ) (hm : 1≤m)
    (hp : p.totalDegree≤m) (hcoeff : ∑ d∈p.support,|p.coeff d|≤1)
    {C D Q Q' η : ℝ} (hC : 0≤C) (hD : 0≤D) (hQ : 0≤Q) (hQ' : 0≤Q') (hη : 0≤η)
    (hbound : ∀ j b, ‖L j b‖≤C)
    (hsum : ∀ j (S : Finset ℕ) y, ∑ b∈S,(‖L j b y‖^2+‖ContinuousLinearMap.adjoint (L j b) y‖^2)≤D*‖y‖^2)
    (hcancel : ∀ j k,Tendsto (fun N => ∑ b∈range N,A k b • L j b) atTop (𝓝 0))
    (hmom : ∀ N j (b : Bool), ∫ e, (partialStreamEnergy (V j) ((1/2:ℝ) • (if b then x j+y j else x j-y j)) (L j) ξ N e)^(2*n) ∂(Measure.infinitePi fun _ : ℕ => μ)≤Q)
    (hmom' : ∀ N j (b : Bool), ∫ e, (partialStreamEnergy (V j) ((1/2:ℝ) • (if b then x j+y j else x j-y j)) (L j) ξ N e)^(4*n) ∂(Measure.infinitePi fun _ : ℕ => μ)≤Q')
    (hA : ∀ k b, |A k b|≤η) (hAs : ∀ k,Summable (fun b => (A k b)^2))
    (hA₂ : ∀ k, ∑' b,(A k b)^2≤1)
    (S : (ℕ → X) → Fin n → H →L[ℝ] H) (Z : (ℕ → X) → K → ℝ) (G : (ℕ → ℝ) → K → ℝ)
    (hSt : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => μ) (fun N e j => ∑ b∈range N,ξ (e b) • L j b) atTop S)
    (hZt : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => μ) (fun N e j => ∑ b∈range N,A j b*ξ (e b)) atTop Z)
    (hGt : TendstoInMeasure (Measure.infinitePi fun _ : ℕ => gaussianReal 0 1)
      (fun N z j => ∑ b∈range N,(Real.sqrt (∫ x, ξ x^2 ∂μ)*A j b)*z b) atTop G)
    (R₀ A₀ : ℝ) (hR₀ : 1≤R₀) (hA₀ : 0≤A₀) (hηR : η≤A₀/R₀)
    (U : ℝ) (hU : 100000000≤U) (hExp : 2*Real.exp (1/2)≤U)
    (hnU : (n:ℝ)+1≤U) (hmU : (2*m:ℕ)≤U)
    (hCU : C≤U) (hDU : D≤U) (hQU : Q≤U^(2*n)) (hAU : A₀≤U) :
      let ν := Measure.infinitePi fun _ : ℕ => μ
      let ρ := Measure.infinitePi fun _ : ℕ => gaussianReal 0 1
      let F := fun e => ∏ j,⟪transformedMinimizer (V j) (x j) (1+S e j),
          transformedMinimizer (V j) (y j) (1+S e j)⟫
      |jointMomentDifference ν (fun e => eval (Z e) p) (∫ z,eval (G z) p ∂ρ) F|≤
        U^(300*(n+m+1))/R₀ := by
  dsimp only
  let J := (2/3)*((m:ℝ)+3*m^2+3*m^3+m^4)*affineComparisonMoment m 1 m (streamProductMoment C D Q n)
  have hJ : 0≤J := by
    have h := affineComparisonMoment_nonneg (M:=streamProductMoment C D Q n) (by positivity : 0≤(m:ℝ)) (by norm_num : (0:ℝ)≤1) m
    dsimp [J]; positivity
  refine (abs_countable_polarised_energy_comparison_of_limits μ hn ξ hξ hb hmean hthird V x y L hL
    A p m hm hp hcoeff hC hD hQ hQ' hη hbound hsum hcancel hmom hmom' hA hAs hA₂ S Z G hSt hZt hGt).trans ?_
  change 2^n*(η*J)≤_
  calc
    _ ≤ 2^n*(A₀/R₀*J) := by gcongr
    _ = (2^n*A₀*J)/R₀ := by ring
    _ ≤ _ := div_le_div_of_nonneg_right
      (countable_polarisation_prefactor_le_power hn hm hU hExp hnU hmU hC hD hQ hA₀ hCU hDU hQU hAU)
      (by linarith)
end OrientedLines.Analysis
