module
public import OrientedLines.Model.RectangleReplacement
public import OrientedLines.Model.LineProfiles
public import OrientedLines.Model.SpatialMultiplication
public import OrientedLines.Model.FourierProjection

/-! # Concentration for spatially varying low-frequency forms -/
@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial
open scoped RealInnerProductSpace ENNReal NNReal Topology
namespace OrientedLines
open Analysis Discrete
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}

noncomputable def profileFactorial (a : ℕ×ℕ×ℕ) : ℝ :=
  1/a.1.factorial/a.2.1.factorial/a.2.2.factorial

theorem profileFactorial_pos (a : ℕ×ℕ×ℕ) : 0<profileFactorial a := by
  unfold profileFactorial
  positivity

/-- A quadratic form depending linearly on a deterministic spatial weight. -/
theorem centered_spatialQuadratic_eq_sum {E H Ω : Type*} [Fintype E] [DecidableEq E]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [MeasurableSpace Ω]
    (μ : Measure Ω) (Y : Ω→H) (B : (E→ℝ)→ₗ[ℝ] (H→L[ℝ] H))
    (hI : ∀ e,Integrable (fun ω=>⟪Y ω,B (Pi.single e 1) (Y ω)⟫) μ)
    (c : E→ℝ) (ω : Ω) :
    ⟪Y ω,B c (Y ω)⟫-(∫ z,⟪Y z,B c (Y z)⟫ ∂μ)=
      ∑ e,c e*(⟪Y ω,B (Pi.single e 1) (Y ω)⟫-(∫ z,⟪Y z,B (Pi.single e 1) (Y z)⟫ ∂μ)) := by
  have hc : (∑ e,c e • Pi.single e (1:ℝ))=c := by
    ext x
    simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
    rw [sum_eq_single x]
    · simp
    · intro e _ he; simp [Pi.single_eq_of_ne (Ne.symm he)]
    · simp
  have hB (z : Ω) : ⟪Y z,B c (Y z)⟫=∑ e,c e*⟪Y z,B (Pi.single e 1) (Y z)⟫ := by
    conv_lhs => rw [←hc]
    simp only [map_sum,map_smul,_root_.sum_apply,smul_apply,inner_sum,real_inner_smul_right]
  rw [hB]
  simp_rw [hB]
  rw [integral_finsetSum _ (fun e _=>(hI e).const_mul (c e))]
  simp_rw [integral_const_mul,mul_sub,sum_sub_distrib]

set_option maxHeartbeats 3000000 in
/-- The inverse-power estimate for an arbitrary product of spatial profiles. The
spatial weights enter the quadratic form linearly, with the operator bound
required for every deterministic weight of modulus at most one. The Fourier
profile bounds and covariance cancellation are the only requirements on the
line coefficients. -/
theorem exists_cutoff_rectangle_spatial_profile_inverse_power
    (C₀ c₀ : ℝ) (hC₀ : 0<C₀) (hc₀ : 0<c₀)
    (r b N₀ : ℕ) (hr₀ : 1≤r) (K₁ : ℝ) (hK₁ : 0<K₁) :
    ∃ S₀ : ℝ, 2≤S₀ ∧ ∀ {dfix : ℕ} (hdim : dfix=2 ∨ dfix=3) (e : ℕ ≃ LineIndex dfix)
      {U : Box 3} (P : Partition U) (M N R : ℕ) (hR : 2≤R)
      (hsize : ∀ k j,(P.cell k).size j=R)
      (hcorner : ∀ k j,(P.cell k).corner j=U.corner j+(R:ℤ)*(k j).val)
      (h0 : (P.grid 0).m=M) (h1 : (P.grid 1).m=M) (h2 : (P.grid 2).m=N)
      (β : ℝ) (hβ : 1≤β) (hrel : (N:ℝ)*β=M)
      (S ν : ℝ) (hν : 1≤ν) (hS : ν≤S) (hlarge : S₀≤S) (hβs : β≤2*Real.sqrt S)
      (hℓ : (R:ℝ)*S^(2*(7*r+17+(N₀+b*r+2)+2)+(7*r+17)+(N₀+b*r+2)+3)≤(M:ℝ)*R)
      (hRange : if dfix=2 then 1+Real.log (R:ℝ)≤C₀*Real.sqrt ν*S^(3/2:ℝ)
        else 1+Real.log (R:ℝ)≤C₀*S^2)
      (hRangeLower : c₀*S^(3/2:ℝ)≤1+Real.log (R:ℝ))
      (hr : 0<1/(R:ℝ)) (k₀ : ℝ) (hk₀ : 2≤k₀) (hk₁ : k₀≤K₁*Real.log S)
      {J E : P.Index → Type} [∀ k,Fintype (J k)] [∀ k,DecidableEq (J k)]
      [∀ k,Fintype (E k)] [∀ k,DecidableEq (E k)]
      (p q : (k : P.Index) → J k → Axis→ℝ)
      (_hc : ∀ k, ∑ j, ((∑ i,p k j i^2)+(∑ i,q k j i^2))≤1)
      (B : (k : P.Index) → (E k→ℝ) →ₗ[ℝ]
        (ConstantResponseSpace (ResponseDirectSum (fun _ : J k => (P.cell k).ResponseSpace)) →L[ℝ]
        ConstantResponseSpace (ResponseDirectSum (fun _ : J k => (P.cell k).ResponseSpace))))
      (_hB : ∀ k c,(∀ x, |c x|≤1) → ‖B k c‖≤1)
      (_hsym : ∀ k c x y,⟪B k c x,y⟫=⟪x,B k c y⟫)
      (ζ : P.Index→Fin r→(ℕ×ℕ×ℕ)→lp (fun _ : LineIndex dfix => ℝ) 2)
      (_hζ₂ : ∀ k j a,‖ζ k j a‖≤S^b*profileFactorial a)
      (_hζ : ∀ k j a l,|ζ k j a l|≤S^b*profileFactorial a/(R:ℝ))
      (c : (k : P.Index)→E k→Fin r→(ℕ×ℕ×ℕ)→ℝ)
      (_hc₁ : ∀ k x j a,|c k x j a|≤1),
      let a := fun j : Axis => if j.val<dfix then S else ν
      let K := fun i : OrientedAxis dfix => ballComplCutoff (T:=2*Real.pi)
        (σ:=fun j : {j : Axis // j≠i.1} => a j.val)
        (fun j => by change 0 < (if j.val.val<dfix then S else ν); split <;> linarith) hr
      let K₀ : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
      (∀ l k j a (p : ↥(P.cell l).plaquettes),⟪ζ k j a,streamLineCoeffs K₀ p.val.1 p.val.2.1 p.val.2.2⟫=0) →
      let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (K₀ i j)))
      let data : (k : P.Index) → J k → Datum 3 := fun k j =>
        (fun i => p k j i/Real.sqrt (a i),fun i => Real.sqrt (a i)*q k j i)
      let Y := fun k ω => constantResponseDatum (WithLp.toLp 2 (fun j => transformedMinimizer
        ((P.cell k).responseVariations ν) ((P.cell k).responseBase ν (data k j))
        (1+(P.cell k).responseCoefficient ν (κ ω))))
      let X := fun k (x:E k) ω => ⟪Y k ω,B k (Pi.single x 1) (Y k ω)⟫
      let Z := fun k (x:E k) j => ∑' a,c k x j a • lineField dfix (ζ k j a)
      let F := fun ω=>(Fintype.card P.Index:ℝ)⁻¹ * ∑ k,∑ x:E k,
        (X k x ω-∫ v,X k x v ∂environmentLaw dfix)*∏ j,Z k x j ω
      MemLp F (ENNReal.ofReal k₀) (environmentLaw dfix) ∧
      lpNorm F (ENNReal.ofReal k₀) (environmentLaw dfix)≤1/S^N₀ := by
  classical
  let n := N₀+b*r+1
  obtain ⟨S₁,hS₁,hconc⟩ := exists_cutoff_rectangle_augmented_dependent_inverse_power C₀ c₀ hC₀ hc₀
    r 0 0 n hr₀ K₁ hK₁
  obtain ⟨C,L,hC,hL,hmom⟩ := exists_cutoff_augmented_quadratic_moment_bounds C₀ hC₀
  refine ⟨S₁+Real.exp (3*r),by linarith [Real.exp_pos (3*r)],?_⟩
  intro dfix hdim e U P M N R hR hsize hcorner h0 h1 h2 β hβ hrel S ν hν hS hlarge hβs hℓ hRange hRangeLower hr k₀ hk₀ hk₁ J E instJ instJ' instE instE' p q hc B hB hsym ζ hζ₂ hζ c hc₁
  dsimp only
  intro hcancel
  let a := fun j : Axis => if j.val<dfix then S else ν
  let K := fun i : OrientedAxis dfix => ballComplCutoff (T:=2*Real.pi)
    (σ:=fun j : {j : Axis // j≠i.1} => a j.val)
    (fun j => by change 0 < (if j.val.val<dfix then S else ν); split <;> linarith) hr
  let K₀ : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
  let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (K₀ i j)))
  let data : (k : P.Index) → J k → Datum 3 := fun k j =>
    (fun i => p k j i/Real.sqrt (a i),fun i => Real.sqrt (a i)*q k j i)
  let Y := fun k ω => constantResponseDatum (WithLp.toLp 2 (fun j => transformedMinimizer
    ((P.cell k).responseVariations ν) ((P.cell k).responseBase ν (data k j))
    (1+(P.cell k).responseCoefficient ν (κ ω))))
  let μ := environmentLaw dfix
  let X := fun k (x:E k) ω => ⟪Y k ω,B k (Pi.single x 1) (Y k ω)⟫
  have hS₁' : S₁≤S := by linarith [Real.exp_pos (3*r)]
  have hExp : Real.exp (3*r)≤S := by linarith
  have hS₀ : 1≤S := hν.trans hS
  have hSpos : 0<S := by linarith
  have hI (k : P.Index) (x : E k) : Integrable (X k x) μ := by
    have hb : ‖B k (Pi.single x 1)‖≤1 := hB k _ (fun y=>by
      by_cases h : y=x
      · subst y; simp
      · simp [Pi.single_eq_of_ne h])
    have hh := hmom hdim (P.cell k) R hR (hsize k)
      ((P.cell k).plaquettes_nonempty_of_size_pos (fun j=>by rw [hsize];omega))
      S ν (4*R) hν hS le_rfl hRange hr 1 le_rfl (p k) (q k) (hc k) (B k (Pi.single x 1)) hb
    exact memLp_one_iff_integrable.mp (by simpa only [Nat.cast_one] using hh.1)
  let F (z : (k : P.Index)×E k) (j : Fin r) (a : ℕ×ℕ×ℕ) := c z.1 z.2 j a • lineField dfix (ζ z.1 j a)
  let v z j := ∑' a,F z j a
  let W (z : (k : P.Index)×E k) ω := (Fintype.card P.Index:ℝ)⁻¹*(X z.1 z.2 ω-∫ w,X z.1 z.2 w ∂μ)
  have hnorm (z : (k : P.Index)×E k) (j : Fin r) : Summable (fun a=>‖F z j a‖) := by
    apply Summable.of_nonneg_of_le (fun _=>norm_nonneg _)
      (fun a=>?_ ) ((hasSum_profile_factorial.summable).mul_left (S^b))
    rw [show ‖F z j a‖=|c z.1 z.2 j a| * ‖ζ z.1 j a‖ by simp [F,norm_smul,Real.norm_eq_abs]]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hc₁ _ _ _ _)).trans (hζ₂ _ _ _)
  have hterm (a' : Fin r→ℕ×ℕ×ℕ) :
      MemLp (fun ω=>∑ z,W z ω*∏ j,F z j (a' j) ω) (ENNReal.ofReal k₀) μ ∧
      lpNorm (fun ω=>∑ z,W z ω*∏ j,F z j (a' j) ω) (ENNReal.ofReal k₀) μ ≤
        (S^b)^r*(1/S^(N₀+b*r+1))*∏ j,profileFactorial (a' j) := by
    let t (j : Fin r) := S^b*profileFactorial (a' j)
    have ht (j : Fin r) : 0<t j := mul_pos (pow_pos hSpos _) (profileFactorial_pos _)
    let η (kj : P.Index×Fin r) := (t kj.2)⁻¹ • ζ kj.1 kj.2 (a' kj.2)
    have hη₂ (kj : P.Index×Fin r) : ‖η kj‖^2≤1 := by
      have hnorm : ‖η kj‖≤1 := by
        rw [show ‖η kj‖=‖ζ kj.1 kj.2 (a' kj.2)‖/t kj.2 by
          simp [η,norm_smul,Real.norm_eq_abs,abs_of_pos (ht _),div_eq_mul_inv,mul_comm]]
        exact (div_le_one (ht _)).2 (hζ₂ _ _ _)
      nlinarith [norm_nonneg (η kj)]
    have hη (kj : P.Index×Fin r) l : |η kj l|≤S^0/(R:ℝ) := by
      change |(t kj.2)⁻¹*ζ kj.1 kj.2 (a' kj.2) l|≤_
      rw [abs_mul,abs_inv,abs_of_pos (ht _),pow_zero]
      calc
        _ ≤ (t kj.2)⁻¹*(t kj.2/(R:ℝ)) := mul_le_mul_of_nonneg_left (hζ _ _ _ _) (inv_nonneg.mpr (ht _).le)
        _ = _ := by field_simp [(ht _).ne',show (R:ℝ)≠0 by positivity]
    let B' (k : P.Index) := B k (fun x=>∏ j,c k x j (a' j))
    have hB' (k : P.Index) : ‖B' k‖≤1 := hB k _ (fun x=>by
      rw [abs_prod]; exact prod_le_one (fun _ _=>abs_nonneg _) (fun j _=>hc₁ k x j (a' j)))
    let poly (k : P.Index) : MvPolynomial (P.Index×Fin r) ℝ := ∏ j,MvPolynomial.X (k,j)
    have hp (k : P.Index) : (poly k).totalDegree≤r := by
      refine (totalDegree_prod_le _ _).trans ?_
      simp [totalDegree_X]
    have hpc (k : P.Index) : coeffAbsSum (poly k)≤S^0 := by
      refine (coeffAbsSum_prod_le _ _).trans ?_
      have h (j : Fin r) : coeffAbsSum (MvPolynomial.X (k,j):MvPolynomial (P.Index×Fin r) ℝ)=1 := by
        rw [MvPolynomial.X,coeffAbsSum_monomial]; norm_num
      simp [h]
    have hℓ' : (R:ℝ)*S^(2*(0+7*r+17+(n+1)+2)+(0+7*r+17)+(n+1)+3)≤(M:ℝ)*R := by
      simpa only [zero_add,n,show N₀+b*r+1+1=N₀+b*r+2 by omega] using hℓ
    have h := hconc hdim e P M N R hR hsize hcorner h0 h1 h2 β hβ hrel S ν hν hS hS₁' hβs
      hℓ' hRange hRangeLower hr k₀ hk₀ hk₁ p q hc B' hB' (fun k=>hsym k _) η hη₂ hη poly hp hpc
      (fun l kj z=>by
        change ⟪(t kj.2)⁻¹ • ζ kj.1 kj.2 (a' kj.2),_⟫=0
        rw [real_inner_smul_left,hcancel,mul_zero])
    let V := dependentCenteredAverage (fun k ω=>⟪Y k ω,B' k (Y k ω)⟫)
      (fun k ω=>eval (fun j=>lineField dfix (η j) ω) (poly k)) μ
    have hv : MemLp V (ENNReal.ofReal k₀) μ ∧ lpNorm V (ENNReal.ofReal k₀) μ≤1/S^n := h
    have hAE : ∀ᵐ ω ∂μ,∀ z : (k : P.Index)×E k,∀ j : Fin r,
        F z j (a' j) ω = c z.1 z.2 j (a' j)*t j*lineField dfix (η (z.1,j)) ω := by
      refine ae_all_iff.2 fun z=>ae_all_iff.2 fun j=>?_
      have he : F z j (a' j) = (c z.1 z.2 j (a' j)*t j) • lineField dfix (η (z.1,j)) := by
        unfold F η
        rw [map_smul,smul_smul]
        congr 1
        field_simp [(ht j).ne']
      rw [he]
      exact Lp.coeFn_smul _ _
    have hae : (fun ω=>∑ z,W z ω*∏ j,F z j (a' j) ω)=ᵐ[μ]
        fun ω=>(∏ j,t j)*V ω := by
      filter_upwards [hAE] with ω hw
      let d := ∏ j,t j
      let w (k : P.Index) := ∏ j,lineField dfix (η (k,j)) ω
      have hh (k : P.Index) (x : E k) :
          (∏ j,F ⟨k,x⟩ j (a' j) ω)=d*(∏ j,c k x j (a' j))*w k := by
        simp_rw [hw,prod_mul_distrib]
        dsimp only [d,w]
        ring
      change (∑ z,W z ω*∏ j,F z j (a' j) ω)=d*V ω
      rw [Fintype.sum_sigma (fun z => W z ω*∏ j,F z j (a' j) ω)]
      simp only [W]
      simp_rw [hh]
      change (∑ k,∑ x:E k,(Fintype.card P.Index:ℝ)⁻¹*(X k x ω-∫ v,X k x v ∂μ)*
        (d*(∏ j,c k x j (a' j))*w k))=d*V ω
      have hcell (k : P.Index) :
          (∑ x:E k,(Fintype.card P.Index:ℝ)⁻¹*(X k x ω-∫ v,X k x v ∂μ)*
            (d*(∏ j,c k x j (a' j))*w k))=
          d*(Fintype.card P.Index:ℝ)⁻¹*((⟪Y k ω,B' k (Y k ω)⟫-
            ∫ v,⟪Y k v,B' k (Y k v)⟫ ∂μ)*w k) := by
        rw [show (⟪Y k ω,B' k (Y k ω)⟫-∫ v,⟪Y k v,B' k (Y k v)⟫ ∂μ)=
          ∑ x:E k,(∏ j,c k x j (a' j))*(X k x ω-∫ v,X k x v ∂μ) from
          centered_spatialQuadratic_eq_sum μ (Y k) (B k) (hI k) _ ω]
        rw [sum_mul,mul_sum]
        apply sum_congr rfl
        intro x _
        ring
      simp_rw [hcell]
      unfold V dependentCenteredAverage
      simp only [poly,map_prod,eval_X]
      simp only [Finset.mul_sum,w]
      apply sum_congr rfl
      intro k _
      ring
    have hconst : 0 ≤ ∏ j,t j := prod_nonneg (fun j _=>(ht j).le)
    have hm := hv.1.const_mul (∏ j,t j)
    refine ⟨(memLp_congr_ae hae).2 hm,?_⟩
    rw [← toReal_eLpNorm ((memLp_congr_ae hae).2 hm).aestronglyMeasurable,
      eLpNorm_congr_ae hae,toReal_eLpNorm hm.aestronglyMeasurable]
    change lpNorm ((∏ j,t j) • V) _ μ ≤ _
    rw [lpNorm_const_smul]
    change ‖∏ j,t j‖ * lpNorm V _ μ ≤ _
    rw [Real.norm_eq_abs,abs_of_nonneg hconst]
    have he : (∏ j,t j)=(S^b)^r*∏ j,profileFactorial (a' j) := by simp [t,prod_mul_distrib]
    rw [he]
    exact (mul_le_mul_of_nonneg_left hv.2 (mul_nonneg (by positivity) (prod_nonneg (fun j _=>(profileFactorial_pos _).le)))).trans_eq (by dsimp [n];ring)
  have hs := lpNorm_weighted_profile_products_inverse_power_le (μ:=μ)
    (ENNReal.one_le_ofReal.mpr (by linarith : 1≤k₀)) r b N₀ S (S^b) hS₀ (by positivity) le_rfl hExp F v
    (fun z j=>(hnorm z j).of_norm.hasSum) hnorm W (fun a=>(hterm a).1) (fun a=>(hterm a).2)
  have he : (fun ω=>∑ z,W z ω*∏ j,v z j ω)=
      (fun ω=>(Fintype.card P.Index:ℝ)⁻¹*∑ k,∑ x:E k,
        (X k x ω-∫ v,X k x v ∂μ)*∏ j,(∑' a,c k x j a • lineField dfix (ζ k j a)) ω) := by
    funext ω
    rw [Fintype.sum_sigma (fun z => W z ω*∏ j,v z j ω),mul_sum]
    apply sum_congr rfl
    intro k _
    rw [mul_sum]
    apply sum_congr rfl
    intro x _
    dsimp only [W,v,F]
    ring
  rw [he] at hs
  exact hs

/-- The Fourier expansion on every translated cell, without normalizing the
multiplier. Cancellation holds against the fine stream on every cell. -/
theorem exists_box_line_profile_expansion
    (m₀ : StreamMultipliers dfix (2*Real.pi)) (U : Box 3)
    (R : ℝ) (hR : 1≤R) (hsize : ∀ j,(U.size j:ℝ)≤R)
    (i : OrientedAxis dfix)
    (m : Lp ℂ 2 (torusMeasure {j : Axis // j≠i.1} (2*Real.pi)))
    (hms : ∀ᵐ θ ∂torusMeasure {j : Axis // j≠i.1} (2*Real.pi), (R⁻¹)^2≤∑ j,‖θ j‖^2 → m θ=0)
    (hreal : ∀ j k,(torusCoeff (m₀ i j) k).im=0)
    (hhigh : ∀ j,∀ᵐ θ ∂torusMeasure {j : Axis // j≠i.1} (2*Real.pi),
      ∑ j,‖θ j‖^2<(R⁻¹)^2 → m₀ i j θ=0) :
    ∃ (a : (ℕ×ℕ×ℕ)→lp (fun _ : LineIndex dfix=>ℝ) 2)
      (w : ↥U.vertices→(ℕ×ℕ×ℕ)→ℝ),
      (∀ j,‖a j‖≤‖m‖*profileFactorial j) ∧
      (∀ j b,|a j b|≤‖m‖*profileFactorial j/R) ∧
      (∀ j x l r,⟪a j,streamLineCoeffs m₀ x l r⟫=0) ∧
      (∀ x j,|w x j|≤1) ∧
      (∀ x : ↥U.vertices, HasSum (fun j=>w x j • lineField dfix (a j))
        (realPartLp (translateLpC x.val (multiplierField i m)))) := by
  let e' : Fin 2 ≃ {j : Axis // j≠i.1} := Fintype.equivOfCardEq (by simp)
  let m' := charMul (transversePart i.1 U.corner) m
  have hm' : ‖m'‖=‖m‖ := by
    rw [←norm_multiplierField_eq (i:=i),show multiplierField i m'=translateLpC U.corner (multiplierField i m) by rw [translateLpC_multiplierField],
      (translateLpC U.corner).norm_map,norm_multiplierField_eq]
  have hms' : ∀ᵐ θ ∂torusMeasure {j : Axis // j≠i.1} (2*Real.pi), (R⁻¹)^2≤∑ j,‖θ j‖^2 → m' θ=0 := by
    filter_upwards [coeFn_charMul (transversePart i.1 U.corner) m,hms] with θ h₁ h₂ hθ
    rw [show m' θ = _ from h₁,h₂ hθ,mul_zero]
  obtain ⟨g,hgs,hg,hgn,hga,hSum⟩ := exists_line_profile_expansion i e' m' hR hms'
  let a := fun j=>multiplierLineCoeffs i (g j)
  have hnorm (j : ℕ×ℕ×ℕ) : ‖g j‖≤‖m‖*profileFactorial j := by
    have hh := hg j
    rw [hm'] at hh
    simpa only [profileFactorial,mul_comm] using hh
  have hcan (j : ℕ×ℕ×ℕ) (x : Site 3) (l r : Axis) : ⟪a j,streamLineCoeffs m₀ x l r⟫=0 := by
    have hss : ∀ᵐ θ ∂torusMeasure {j : Axis // j≠i.1} (2*Real.pi),
        (R⁻¹)^2≤∑ j,‖θ j‖^2 → (g j) θ=0 := by
      filter_upwards [hgs j,hms'] with θ h₁ h₂ h₃
      exact h₁ (h₂ h₃)
    exact inner_lineProfile_stream_eq_zero i m₀ _ R hss hreal hhigh x l r
  let w := fun (x : ↥U.vertices) (j : ℕ×ℕ×ℕ)=>(((x.val-U.corner) (e' 0).val:ℝ)/R)^j.1*
    (((x.val-U.corner) (e' 1).val:ℝ)/R)^j.2.1*(0:ℝ)^j.2.2
  have hx (x : ↥U.vertices) (j : Axis) : |((x.val-U.corner) j:ℝ)|≤R := by
    have hv := U.mem_vertices.mp x.property j
    simp only [Pi.sub_apply,Int.cast_sub]
    have h₁ : (U.corner j:ℝ)≤x.val j := by exact_mod_cast hv.1
    have h₂ : (x.val j:ℝ)≤(U.corner j:ℝ)+(U.size j:ℝ) := by exact_mod_cast hv.2
    rw [abs_of_nonneg (sub_nonneg.mpr h₁)]
    linarith [hsize j]
  have hw (x : ↥U.vertices) (j : ℕ×ℕ×ℕ) : |w x j|≤1 := by
    dsimp [w]
    simp only [abs_mul,abs_pow,abs_div,abs_zero,abs_of_nonneg (show 0≤R by linarith)]
    have h₀ : |((x.val-U.corner) (e' 0).val:ℝ)|/R≤1 := by rw [div_le_iff₀ (by linarith),one_mul]; exact hx x _
    have h₁ : |((x.val-U.corner) (e' 1).val:ℝ)|/R≤1 := by rw [div_le_iff₀ (by linarith),one_mul]; exact hx x _
    refine (mul_le_mul (mul_le_mul (pow_le_one₀ (by positivity) h₀) (pow_le_one₀ (by positivity) h₁) (by positivity) zero_le_one)
      (pow_le_one₀ (show (0:ℝ)≤0 by norm_num) zero_le_one) (by positivity) (by positivity)).trans_eq (by norm_num)
  refine ⟨a,w,fun j=>(hgn j).trans (hnorm j),fun j b=>(hga j b).trans
    (div_le_div_of_nonneg_right (hnorm j) (by linarith)),hcan,hw,?_⟩
  intro x
  have h := hSum (x.val-U.corner) (hx x)
  have hshift : realPartLp (translateLpC (x.val-U.corner) (multiplierField i m'))=
      realPartLp (translateLpC x.val (multiplierField i m)) := by
    dsimp [m']
    simp only [translateLpC_multiplierField,charMul_charMul]
    congr 4
    funext j
    simp [transversePart]
  rw [hshift] at h
  exact h


set_option maxHeartbeats 3000000 in
/-- Concentration for arbitrary products of low-frequency Fourier multipliers on translated cells. -/
theorem exists_cutoff_rectangle_fourier_profile_inverse_power
    (C₀ c₀ : ℝ) (hC₀ : 0<C₀) (hc₀ : 0<c₀)
    (r b N₀ : ℕ) (hr₀ : 1≤r) (K₁ : ℝ) (hK₁ : 0<K₁) :
    ∃ S₀ : ℝ, 2≤S₀ ∧ ∀ {dfix : ℕ} (hdim : dfix=2 ∨ dfix=3) (e : ℕ ≃ LineIndex dfix)
      {U : Box 3} (P : Partition U) (M N R : ℕ) (hR : 2≤R)
      (hsize : ∀ k j,(P.cell k).size j=R)
      (hcorner : ∀ k j,(P.cell k).corner j=U.corner j+(R:ℤ)*(k j).val)
      (h0 : (P.grid 0).m=M) (h1 : (P.grid 1).m=M) (h2 : (P.grid 2).m=N)
      (β : ℝ) (hβ : 1≤β) (hrel : (N:ℝ)*β=M)
      (S ν : ℝ) (hν : 1≤ν) (hS : ν≤S) (hlarge : S₀≤S) (hβs : β≤2*Real.sqrt S)
      (hℓ : (R:ℝ)*S^(2*(7*r+17+(N₀+b*r+2)+2)+(7*r+17)+(N₀+b*r+2)+3)≤(M:ℝ)*R)
      (hRange : if dfix=2 then 1+Real.log (R:ℝ)≤C₀*Real.sqrt ν*S^(3/2:ℝ)
        else 1+Real.log (R:ℝ)≤C₀*S^2)
      (hRangeLower : c₀*S^(3/2:ℝ)≤1+Real.log (R:ℝ))
      (hr : 0<1/(R:ℝ)) (k₀ : ℝ) (hk₀ : 2≤k₀) (hk₁ : k₀≤K₁*Real.log S)
      {J : P.Index → Type} [∀ k,Fintype (J k)] [∀ k,DecidableEq (J k)]
      (p q : (k : P.Index) → J k → Axis→ℝ)
      (_hc : ∀ k, ∑ j, ((∑ i,p k j i^2)+(∑ i,q k j i^2))≤1)
      (B : (k : P.Index) → (↥(P.cell k).vertices→ℝ) →ₗ[ℝ]
        (ConstantResponseSpace (ResponseDirectSum (fun _ : J k => (P.cell k).ResponseSpace)) →L[ℝ]
        ConstantResponseSpace (ResponseDirectSum (fun _ : J k => (P.cell k).ResponseSpace))))
      (_hB : ∀ k c,(∀ x, |c x|≤1) → ‖B k c‖≤1)
      (_hsym : ∀ k c x y,⟪B k c x,y⟫=⟪x,B k c y⟫)
      (i : P.Index→Fin r→OrientedAxis dfix)
      (m : (k : P.Index)→(j : Fin r)→Lp ℂ 2
        (torusMeasure {l : Axis // l≠(i k j).1} (2*Real.pi)))
      (hm : ∀ k j,‖m k j‖≤S^b)
      (_hms : ∀ k j,∀ᵐ θ ∂torusMeasure {l : Axis // l≠(i k j).1} (2*Real.pi),
        ((R:ℝ)⁻¹)^2≤∑ l,‖θ l‖^2 → m k j θ=0),
      let a := fun j : Axis => if j.val<dfix then S else ν
      let K := fun i : OrientedAxis dfix => ballComplCutoff (T:=2*Real.pi)
        (σ:=fun j : {j : Axis // j≠i.1} => a j.val)
        (fun j => by change 0 < (if j.val.val<dfix then S else ν); split <;> linarith) hr
      let K₀ : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
      let κ := stationaryPlaquette (streamCoeff (fun i j => multiplierField i (K₀ i j)))
      let data : (k : P.Index) → J k → Datum 3 := fun k j =>
        (fun i => p k j i/Real.sqrt (a i),fun i => Real.sqrt (a i)*q k j i)
      let Y := fun k ω => constantResponseDatum (WithLp.toLp 2 (fun j => transformedMinimizer
        ((P.cell k).responseVariations ν) ((P.cell k).responseBase ν (data k j))
        (1+(P.cell k).responseCoefficient ν (κ ω))))
      let X := fun k (x:↥(P.cell k).vertices) ω => ⟪Y k ω,B k (Pi.single x 1) (Y k ω)⟫
      let Z := fun k (x:↥(P.cell k).vertices) j => realPartLp (translateLpC x.val (multiplierField (i k j) (m k j)))
      let F := fun ω=>(Fintype.card P.Index:ℝ)⁻¹ * ∑ k,∑ x:↥(P.cell k).vertices,
        (X k x ω-∫ v,X k x v ∂environmentLaw dfix)*∏ j,Z k x j ω
      MemLp F (ENNReal.ofReal k₀) (environmentLaw dfix) ∧
      lpNorm F (ENNReal.ofReal k₀) (environmentLaw dfix)≤1/S^N₀ := by
  classical
  obtain ⟨S₀,hS₀,hconc⟩ := exists_cutoff_rectangle_spatial_profile_inverse_power C₀ c₀ hC₀ hc₀ r b N₀ hr₀ K₁ hK₁
  refine ⟨S₀,hS₀,?_⟩
  intro dfix hdim e U P M N R hR hsize hcorner h0 h1 h2 β hβ hrel S ν hν hS hlarge hβs hℓ hRange hRangeLower hr k₀ hk₀ hk₁ J instJ instJ' p q hc B hB hsym i m hm hms
  dsimp only
  let a := fun j : Axis => if j.val<dfix then S else ν
  let K := fun i : OrientedAxis dfix => ballComplCutoff (T:=2*Real.pi)
    (σ:=fun j : {j : Axis // j≠i.1} => a j.val)
    (fun j => by change 0 < (if j.val.val<dfix then S else ν); split <;> linarith) hr
  let K₀ : StreamMultipliers dfix (2*Real.pi) := fun i j => cutLp (K i) j
  have hreal (i' : OrientedAxis dfix) (j) k : (torusCoeff (K₀ i' j) k).im=0 :=
    cutLp_coeff_real _ (ballComplCutoff_neg_mem _ hr) j k
  have hhigh (i' : OrientedAxis dfix) (j : {l : Axis // l≠i'.1}) :
      ∀ᵐ θ ∂torusMeasure {l : Axis // l≠i'.1} (2*Real.pi),∑ l,‖θ l‖^2<((R:ℝ)⁻¹)^2→K₀ i' j θ=0 := by
    filter_upwards [(memLp_cutMul _ (K i').measurableSet' (K i').bound_pos (K i').le_denom j 2).coeFn_toLp]
      with θ hθ hθ'
    rw [show K₀ i' j θ=_ from hθ,cutMul,Set.indicator_of_notMem]
    simpa only [K,ballComplCutoff_set,Set.mem_ofPred_eq,one_div] using not_le_of_gt hθ'
  have hprofile (k : P.Index) (j : Fin r) :=
    exists_box_line_profile_expansion K₀ (P.cell k) (R:ℝ) (by exact_mod_cast (show 1≤R by omega))
      (fun l=>by rw [hsize]) (i k j) (m k j) (hms k j) (hreal _) (hhigh _)
  choose ζ w hζ₂ hζ hcan hw hs using hprofile
  let c := fun k x j a=>w k j x a
  have h := hconc hdim e P M N R hR hsize hcorner h0 h1 h2 β hβ hrel S ν hν hS hlarge hβs hℓ
    hRange hRangeLower hr k₀ hk₀ hk₁ p q hc B hB hsym ζ
    (fun k j a=>(hζ₂ k j a).trans (mul_le_mul_of_nonneg_right (hm k j) (profileFactorial_pos _).le))
    (fun k j a l=>(hζ k j a l).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (hm k j) (profileFactorial_pos _).le) (by positivity)))
    c (fun k x j a=>hw k j x a) (fun l k j a p=>hcan k j a p.val.1 p.val.2.1 p.val.2.2)
  simp only [show ∀ k x j,(∑' a,c k x j a • lineField dfix (ζ k j a))=
    realPartLp (translateLpC x.val (multiplierField (i k j) (m k j))) from
    fun k x j=>(hs k j x).tsum_eq] at h
  exact h

end OrientedLines
