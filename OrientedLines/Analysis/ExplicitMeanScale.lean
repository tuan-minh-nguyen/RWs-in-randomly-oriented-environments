module

public import OrientedLines.Analysis.ScaleAbsorption
/-! # Explicit error terms at the manuscript scales -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset Matrix
open scoped RealInnerProductSpace ENNReal NNReal Topology
namespace OrientedLines.Analysis
set_option maxHeartbeats 1500000 in
theorem explicit_mean_remainders_le (c s ν t b δ S R n : ℝ)
    (hc : 0<c) (hs₀ : 0<s) (_hs₁ : 1≤s) (hν : 3≤ν) (hν₀ : 0<ν)
    (hS : 100000000≤S) (hR : 1≤R) (hn : 0≤n)
    (ht : 0<t) (ht₁ : t≤1) (ht₂ : (ν*s)⁻¹≤t) (htlower : (s^2)⁻¹≤t)
    (hδ₀ : 0≤δ) (hδ : δ≤1) (hb : b=2*(n*Real.log 2)*ν*t/(Real.pi*s))
    (habs : 100000*Real.exp 3*S^30000*R^(-(1:ℝ)/2)≤(s^4)⁻¹) :
    let Cₑ := 20+(30+2688*(2/c)*(3*(2/c)+3*(2/c)^2+884736*(2/c)*(2+Real.pi^2)))
    let K := 1+864*Real.pi^2+10368*(2*Real.pi*Real.log 2)+
      12*405*(Real.exp 3)^2*9*Cₑ+12*405*(Real.exp 3)^2*6*Cₑ+12*(6*Real.exp 3)^2*4
    let V := 2*Real.pi*Real.log 2*ν*t/s
    let B₀ := 864*n*V
    let T₀ := 10368*V*(s/ν)
    let γ := t+δ/ν^2
    let E := 20*δ/ν+(Cₑ-20)/s
    let G := fun w : ℝ=>12/ν*
      (405*(Real.exp 3)^2*(9*w+6*S^(4+19802)*R^(-(1:ℝ)/2))*E+
        (6*Real.exp 3)^2*(4*S^(4+26402)*R^(-(1:ℝ)/2)))
    let ε := 36*S^(4+1+19802)*R^(-(1:ℝ)/2)
    let ρ := ((2*Real.sqrt S+1)*324+12)/Real.sqrt ν*Real.exp 3*S^9900*R^(-(1:ℝ)/2)
    0≤K ∧ 2*(B₀+ε)+8*max T₀ (G (1+B₀))+4*ρ+2*Real.sqrt 2*Real.sqrt (G B₀)≤100*K^2*(b+γ) := by
  dsimp only
  let A := 100000*Real.exp 3
  have hA : 1≤A := by dsimp [A]; linarith [Real.one_le_exp (by norm_num : 0≤(3:ℝ))]
  let Cₑ := 20+(30+2688*(2/c)*(3*(2/c)+3*(2/c)^2+884736*(2/c)*(2+Real.pi^2)))
  let K := 1+864*Real.pi^2+10368*(2*Real.pi*Real.log 2)+
    12*405*(Real.exp 3)^2*9*Cₑ+12*405*(Real.exp 3)^2*6*Cₑ+12*(6*Real.exp 3)^2*4
  have hCₑ : 0≤Cₑ := by dsimp [Cₑ]; positivity
  have hK : 1≤K := by apply sub_nonneg.mp; dsimp [K]; ring_nf; positivity
  let V := 2*Real.pi*Real.log 2*ν*t/s
  let B₀ := 864*n*V
  let T₀ := 10368*V*(s/ν)
  let γ := t+δ/ν^2
  let E := 20*δ/ν+(Cₑ-20)/s
  let G := fun w : ℝ=>12/ν*
    (405*(Real.exp 3)^2*(9*w+6*S^(4+19802)*R^(-(1:ℝ)/2))*E+
      (6*Real.exp 3)^2*(4*S^(4+26402)*R^(-(1:ℝ)/2)))
  let ε := 36*S^(4+1+19802)*R^(-(1:ℝ)/2)
  let ρ := ((2*Real.sqrt S+1)*324+12)/Real.sqrt ν*Real.exp 3*S^9900*R^(-(1:ℝ)/2)
  have hγ : t≤γ := le_add_of_nonneg_right (by positivity)
  have hγ₂ : γ≤2 := by
    have hh : δ/ν^2≤1 := by rw [div_le_iff₀ (by positivity : 0<ν^2)]; nlinarith
    dsimp only [γ]; linarith
  have hb₀ : 0≤b := by rw [hb]; positivity
  have het : (s^4)⁻¹≤t^2 := by
    have hh := pow_le_pow_left₀ (by positivity : 0≤(s^2)⁻¹) htlower 2
    simpa only [inv_pow,←pow_mul,show (2:ℕ)*2=4 by decide] using hh
  have hPow (k : ℕ) (hk : k≤30000) : A*S^k*R^(-(1:ℝ)/2)≤t^2 :=
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith : 1≤S) hk) (by linarith)) (by positivity)).trans (habs.trans het)
  have hPow' (k : ℕ) (hk : k≤30000) : S^k*R^(-(1:ℝ)/2)≤t^2 := by
    calc _ ≤ A*S^k*R^(-(1:ℝ)/2) := by
           have h := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA (by positivity : 0≤S^k)) (by positivity : 0≤R^(-(1:ℝ)/2))
           simpa only [one_mul] using h
         _ ≤ _ := hPow k hk
  have hε : ε≤t := by
    have h := hPow (4+1+19802) (by omega)
    have hA36 : 36≤A := by dsimp [A]; linarith [Real.one_le_exp (by norm_num : (0:ℝ)≤3)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA36 (by positivity : 0≤S^(4+1+19802:ℕ))) (by positivity : 0≤R^(-(1:ℝ)/2))).trans (h.trans ?_)
    nlinarith only [ht.le,ht₁]
  have hρ : ρ≤t := by
    have hroot : Real.sqrt S≤S := by rw [Real.sqrt_le_iff]; constructor <;> nlinarith only [hS]
    have hνsqrt : 1≤Real.sqrt ν := Real.one_le_sqrt.mpr (by linarith)
    have hc' : ((2*Real.sqrt S+1)*324+12)/Real.sqrt ν≤100000*S := by
      apply (div_le_iff₀ (Real.sqrt_pos.2 hν₀)).mpr
      have hh := mul_le_mul_of_nonneg_left hνsqrt (by positivity : 0≤100000*S)
      nlinarith only [hh,hroot,hS]
    refine le_trans ?_ (hPow 9901 (by omega) |>.trans (by nlinarith only [ht.le,ht₁]))
    dsimp [ρ,A]
    calc
      _≤100000*S*Real.exp 3*S^9900*R^(-(1:ℝ)/2) := by gcongr
      _=100000*Real.exp 3*S^9901*R^(-(1:ℝ)/2) := by rw [pow_succ]; ring
  have hCe' : 0≤Cₑ-20 := by dsimp [Cₑ]; ring_nf; positivity
  have hE₀ : 0≤E := by dsimp [E]; positivity
  have hEγ : E/ν≤Cₑ*γ := by
    have he : E/ν=20*(δ/ν^2)+(Cₑ-20)*(ν*s)⁻¹ := by dsimp [E]; field_simp
    rw [he]
    calc
      _≤20*(δ/ν^2)+(Cₑ-20)*t := by gcongr
      _≤_ := by dsimp [γ]; nlinarith only [mul_nonneg hCe' (show 0≤δ/ν^2 by positivity),ht.le]
  have hE₁ : E/ν≤Cₑ := by
    have he : E/ν=20*(δ/ν^2)+(Cₑ-20)*(ν*s)⁻¹ := by dsimp [E]; field_simp
    rw [he]
    have hδν : δ/ν^2≤1 := by rw [div_le_iff₀ (by positivity : 0<ν^2)]; nlinarith
    have hνs' : (ν*s)⁻¹≤1 := ht₂.trans ht₁
    nlinarith only [hδν,mul_le_mul_of_nonneg_left hνs' hCe']
  have hG (w : ℝ) (hw : 0≤w) : G w≤K*(w*γ+t^2) := by
    have h₁ := hPow' (4+19802) (by omega)
    have h₂ := hPow' (4+26402) (by omega)
    have hνinv : ν⁻¹≤1 := inv_le_one_of_one_le₀ (by linarith)
    have hG' : G w=12*405*(Real.exp 3)^2*9*w*(E/ν)+
      12*405*(Real.exp 3)^2*6*(S^(4+19802)*R^(-(1:ℝ)/2))*(E/ν)+
      12*(6*Real.exp 3)^2*4*(S^(4+26402)*R^(-(1:ℝ)/2))*ν⁻¹ := by dsimp [G]; ring
    rw [hG']
    calc
      _ ≤ 12*405*(Real.exp 3)^2*9*w*(Cₑ*γ)+12*405*(Real.exp 3)^2*6*t^2*Cₑ+
          12*(6*Real.exp 3)^2*4*t^2*1 := by gcongr
      _ = (12*405*(Real.exp 3)^2*9*Cₑ)*(w*γ)+
          (12*405*(Real.exp 3)^2*6*Cₑ+12*(6*Real.exp 3)^2*4)*t^2 := by ring
      _ ≤ K*(w*γ)+K*t^2 := by
        apply add_le_add
        · apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply sub_nonneg.mp; dsimp [K]; ring_nf; positivity
        · apply mul_le_mul_of_nonneg_right _ (by positivity)
          apply sub_nonneg.mp; dsimp [K]; ring_nf; positivity
      _ = _ := by ring
  have hB : B₀≤K*b := by
    have he : B₀=864*Real.pi^2*b := by rw [hb]; dsimp [B₀,V]; field_simp
    rw [he]; gcongr
    apply sub_nonneg.mp; dsimp [K]; ring_nf; positivity
  have hT : T₀≤K*t := by
    have he : T₀=10368*(2*Real.pi*Real.log 2)*t := by dsimp [T₀,V]; field_simp
    rw [he]; gcongr
    apply sub_nonneg.mp; dsimp [K]; ring_nf; positivity
  exact ⟨by linarith,mean_comparison_error_le hb₀ ht.le hγ ht₁ hγ₂ hK (by positivity : 0≤B₀) hB hT hε hρ G hG⟩
end OrientedLines.Analysis
