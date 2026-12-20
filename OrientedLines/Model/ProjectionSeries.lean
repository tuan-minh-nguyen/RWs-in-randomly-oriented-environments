module

public import OrientedLines.Model.ProjectionProfile
public import OrientedLines.Model.LineProfiles

/-! # Projection estimates for summable spatial profiles -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset MvPolynomial
open scoped RealInnerProductSpace ENNReal NNReal Topology
namespace OrientedLines.Analysis
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Passage to a nonnegative almost-everywhere limit under a uniform
integral bound, including integrability of the limiting function. -/
theorem integrable_integral_le_of_ae_tendsto_nonneg
    (F : ℕ→Ω→ℝ) (f : Ω→ℝ) (hF : ∀ n,Integrable (F n) μ)
    (hn : ∀ n ω,0≤F n ω) (hf : ∀ ω,0≤f ω)
    (ht : ∀ᵐ ω ∂μ,Tendsto (fun n=>F n ω) atTop (𝓝 (f ω)))
    {C : ℝ} (hC : 0≤C) (hb : ∀ n,∫ ω,F n ω ∂μ≤C) :
    Integrable f μ ∧ (∫ ω,f ω ∂μ)≤C := by
  have hB (n : ℕ) : (∫⁻ ω,ENNReal.ofReal (F n ω) ∂μ)≤ENNReal.ofReal C := by
    rw [←ofReal_integral_eq_lintegral_ofReal (hF n) (Eventually.of_forall (hn n))]
    exact ENNReal.ofReal_le_ofReal (hb n)
  have hlim : (∫⁻ ω,ENNReal.ofReal (f ω) ∂μ)≤ENNReal.ofReal C := by
    calc
      _ = ∫⁻ ω,liminf (fun n=>ENNReal.ofReal (F n ω)) atTop ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [ht] with ω hω
        exact ((ENNReal.continuous_ofReal.tendsto _).comp hω).liminf_eq.symm
      _ ≤ liminf (fun n=>∫⁻ ω,ENNReal.ofReal (F n ω) ∂μ) atTop :=
        lintegral_liminf_le' (fun n=>(hF n).aemeasurable.ennreal_ofReal)
      _ ≤ _ := by
        apply liminf_le_of_le (by isBoundedDefault)
        intro b hb
        obtain ⟨n,hn⟩ := hb.exists
        exact hn.trans (hB n)
  have hfi : Integrable f μ := ⟨aestronglyMeasurable_of_tendsto_ae _ (fun n=>(hF n).1) ht,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hf)).2 (hlim.trans_lt ENNReal.ofReal_lt_top)⟩
  refine ⟨hfi,?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hfi (Eventually.of_forall hf)] at hlim
  exact (ENNReal.ofReal_le_ofReal_iff hC).1 hlim

variable {K L : Type*} [DecidableEq K] [DecidableEq L]
omit [DecidableEq K] in
theorem coeffAbsSum_rename_of_injective (p : MvPolynomial K ℝ) (f : K→L) (hf : Function.Injective f) :
    coeffAbsSum (rename f p)=coeffAbsSum p := by
  rw [coeffAbsSum,coeffAbsSum,support_rename_of_injective hf,Finset.sum_image]
  · exact Finset.sum_congr rfl fun d _=>by rw [coeff_rename_mapDomain f hf]
  · exact fun _ _ _ _ h=>Finsupp.mapDomain_injective hf h
end OrientedLines.Analysis

namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {K I J : Type*} [Fintype K] [DecidableEq K] [Fintype I] [Fintype J]
set_option maxHeartbeats 1000000 in
/-- Integrability of the finite-profile potential product. -/
theorem integrable_finite_profile_potential_sq
    (m₀ : StreamMultipliers dfix (2*Real.pi)) (U : Box 3) (hU : 0<U.volume)
    {ν R : ℝ} (hν : 1≤ν) (hR : 1≤R) (hsize : (U.size 0:ℝ)≤R)
    (P : I→Datum 3) (a : K→lp (fun _ : LineIndex dfix=>ℝ) 2)
    (hA₂ : ∀ k,‖a k‖^2≤1)
    (p : I→MvPolynomial K ℝ) (hp : ∀ i,(p i).totalDegree≤2)
    (S : ℝ) (hS : 100000000≤S) (b₀ : ℕ) (hcoeff : ∀ i,coeffAbsSum (p i)≤S^b₀)
    (k : J→K) (t : J→ℝ) (w : J→↥U.vertices→ℝ) :
    let μ := environmentLaw dfix
    let Z := fun (ω : Environment dfix) k=>lineField dfix (a k) ω
    let u := fun (ω : Environment dfix) l x=>(U.minimisingPotential hU (fun _ _=> (show 0<ν by linarith))
        (multiplierPlaquette m₀ ω) (P l) : Site 3→ℝ) x/R
    let W := fun (x : ↥U.vertices)=>U.vertexWeight x.val/(U.volume:ℝ)
    Integrable (fun ω=>∑ x:↥U.vertices,W x*(∑ j,t j*w j x*Z ω (k j))^2*(∑ i,u ω i x.val*eval (Z ω) (p i))^2) μ := by
  dsimp only
  let μ := environmentLaw dfix
  let Z := fun (ω : Environment dfix) k=>lineField dfix (a k) ω
  let u := fun (ω : Environment dfix) l x=>(U.minimisingPotential hU (fun _ _=> (show 0<ν by linarith))
    (multiplierPlaquette m₀ ω) (P l) : Site 3→ℝ) x/R
  let W := fun (x : ↥U.vertices)=>U.vertexWeight x.val/(U.volume:ℝ)
  have hZ (k : K) : HasSubgaussianMGF (fun ω=>Z ω k) 1 μ := hasSubgaussianMGF_lineField_unit _ (hA₂ k)
  have hexp : Real.exp 2≤S := by
    have hh : Real.exp (1/2:ℝ)≤2 := by
      have h := Real.exp_bound_div_one_sub_of_interval (x:=1/2) (by norm_num) (by norm_num)
      norm_num at h ⊢
      exact h
    have h : Real.exp 1≤4 := by rw [show (1:ℝ)=1/2+1/2 by norm_num,Real.exp_add]; nlinarith [Real.exp_pos (1/2)]
    have h' : Real.exp 2≤16 := by rw [show (2:ℝ)=1+1 by norm_num,Real.exp_add]; nlinarith [Real.exp_pos 1]
    linarith
  have hp' (j : J) (i : I) : (X (k j)*p i).totalDegree≤3 := by
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_X]
    have h := hp i
    omega
  have hc' (j : J) (i : I) : coeffAbsSum (X (k j)*p i)≤S^b₀ := by
    have hX : coeffAbsSum (X (k j):MvPolynomial K ℝ)=1 := by rw [X,coeffAbsSum_monomial]; norm_num
    exact (coeffAbsSum_mul_le _ _).trans (by rw [hX,one_mul]; exact hcoeff i)
  have hpoly (j : J) (i : I) : MemLp (fun ω=>Z ω (k j)*eval (Z ω) (p i)) 4 μ := by
    have h := (lpNorm_polynomial_le_of_subgaussian Z hZ (X (k j)*p i) 3 b₀ 4
      (by norm_num) (hp' j i) (by norm_num) (by linarith : 2≤S) (by norm_num; linarith)
      (by norm_num; nlinarith [sq_nonneg (S-2)]) hexp (hc' j i)).1
    simpa only [map_mul,eval_X,Nat.cast_ofNat] using h
  let _ : ENNReal.HolderTriple 4 4 2 := ⟨by
    rw [← ENNReal.ofReal_ofNat 4, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
      ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 2),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num⟩
  have hu (i : I) (x : ↥U.vertices) : MemLp (fun ω=>u ω i x.val) 4 μ :=
    memLp_cutoff_normalized_potential_four U hU m₀ hν hR hsize (P i) x
  have hterm (j : J) (i : I) (x : ↥U.vertices) :
      MemLp (fun ω=>t j*w j x*Z ω (k j)*(u ω i x.val*eval (Z ω) (p i))) 2 μ := by
    have h : MemLp (fun ω=>u ω i x.val*(Z ω (k j)*eval (Z ω) (p i))) 2 μ :=
      (hpoly j i).mul' (hu i x)
    refine (memLp_congr_ae (Eventually.of_forall fun ω=>?_)).1 (h.const_mul (t j*w j x))
    ring
  have hprod (x : ↥U.vertices) : MemLp (fun ω=>(∑ j,t j*w j x*Z ω (k j))*(∑ i,u ω i x.val*eval (Z ω) (p i))) 2 μ := by
    simp_rw [Finset.sum_mul,Finset.mul_sum]
    exact memLp_finsetSum _ (fun j _=>memLp_finsetSum _ (fun i _=>hterm j i x))
  have hsq (x : ↥U.vertices) :
      Integrable (fun ω=>W x*(∑ j,t j*w j x*Z ω (k j))^2*(∑ i,u ω i x.val*eval (Z ω) (p i))^2) μ := by
    have h := (hprod x).integrable_norm_pow (by norm_num : 2≠0)
    simp_rw [Real.norm_eq_abs,sq_abs,mul_pow] at h
    refine (h.const_mul (W x)).congr (Eventually.of_forall fun ω=>?_ )
    ring
  exact integrable_finsetSum _ (fun x _=>hsq x)
end OrientedLines

namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩
variable {K I : Type} [Fintype K] [DecidableEq K] [Fintype I] [DecidableEq I]

set_option maxHeartbeats 2500000 in
/-- The projection product estimate for a summable spatial expansion of
line fields. The number of spatial terms may be infinite. -/
theorem integral_series_profile_potential_sq_le (e : ℕ≃LineIndex dfix)
    (m₀ : StreamMultipliers dfix (2*Real.pi)) (U : Box 3) (hU : 0<U.volume)
    {ν V : ℝ} (hν : 1≤ν) (hV : 0≤V) (hm₀ : ∀ i j,‖m₀ i j‖^2≤V)
    (s : Axis→ℝ)
    (a : K→lp (fun _ : LineIndex dfix=>ℝ) 2)
    (hA₂ : ∀ k,‖a k‖^2≤1) {η : ℝ} (hη : 0≤η)
    (hA : ∀ k b,|a k b|≤η)
    (hcancel : ∀ k (p : ↥U.plaquettes),⟪a k,streamLineCoeffs m₀ p.val.1 p.val.2.1 p.val.2.2⟫=0)
    (R A S : ℝ) (hR : 1≤R) (hsize : (U.size 0:ℝ)≤R) (hA₀ : 0≤A) (hηR : η≤A/R)
    (hS : 100000000≤S) (hνS : ν≤S) (hVS : V≤S) (hAS : A≤S)
    (hs : ∀ i,1≤s i ∧ s i≤S)
    (p₀ q₀ : I→Axis→ℝ) (hc : ∑ l,((∑ i,p₀ l i^2)+(∑ i,q₀ l i^2))≤1)
    (p : I→MvPolynomial K ℝ) (b₀ : ℕ) (hp : ∀ i,(p i).totalDegree≤2)
    (hcoeff : ∀ i,coeffAbsSum (p i)≤S^b₀)
    (a' : ℕ→lp (fun _ : LineIndex dfix=>ℝ) 2)
    (hA₂' : ∀ j,‖a' j‖^2≤1) (hA' : ∀ j b,|a' j b|≤η)
    (hcancel' : ∀ j (p : ↥U.plaquettes),⟪a' j,streamLineCoeffs m₀ p.val.1 p.val.2.1 p.val.2.2⟫=0)
    (t : ℕ→ℝ) (ht : Summable (fun j=>|t j|))
    (w : ℕ→↥U.vertices→ℝ) (hw : ∀ j x,|w j x|≤1)
    (f : ↥U.vertices→Lp ℝ 2 (environmentLaw dfix))
    (hf : ∀ x,HasSum (fun j=>(t j*w j x) • lineField dfix (a' j)) (f x)) :
    let μ := environmentLaw dfix
    let Z := fun (ω : Environment dfix) k=>lineField dfix (a k) ω
    let P : I→Datum 3 := fun l=>(fun i=>p₀ l i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q₀ l i)
    let u := fun (ω : Environment dfix) l x=>(U.minimisingPotential hU (fun _ _=> (show 0<ν by linarith))
        (multiplierPlaquette m₀ ω) (P l) : Site 3→ℝ) x/R
    let W := fun (x : ↥U.vertices)=>U.vertexWeight x.val/(U.volume:ℝ)
    Integrable (fun ω=>∑ x:↥U.vertices,W x*(f x ω)^2*(∑ i,u ω i x.val*eval (Z ω) (p i))^2) μ ∧
    (∫ ω,∑ x:↥U.vertices,W x*(f x ω)^2*(∑ i,u ω i x.val*eval (Z ω) (p i))^2 ∂μ)≤
      405*(∑' j,|t j|)^2*
        ((∑ i,∫ ω,(eval (Z ω) (p i))^2 ∂μ)+(Fintype.card I:ℝ)*S^(b₀+b₀+19800)*R^(-(1:ℝ)/2))*
        (∫ ω,∑ x:↥U.vertices,W x*(∑ i,(u ω i x.val)^2) ∂μ)+
      ((Fintype.card I:ℝ)*(∑' j,|t j|))^2*(4*S^(b₀+b₀+26400)*R^(-(1:ℝ)/2)) := by
  dsimp only
  let μ := environmentLaw dfix
  let Z := fun (ω : Environment dfix) k=>lineField dfix (a k) ω
  let P : I→Datum 3 := fun l=>(fun i=>p₀ l i/Real.sqrt (s i),fun i=>Real.sqrt (s i)*q₀ l i)
  let u := fun (ω : Environment dfix) l x=>(U.minimisingPotential hU (fun _ _=> (show 0<ν by linarith))
        (multiplierPlaquette m₀ ω) (P l) : Site 3→ℝ) x/R
  let W := fun (x : ↥U.vertices)=>U.vertexWeight x.val/(U.volume:ℝ)
  let F := fun n (ω : Environment dfix)=>∑ x:↥U.vertices,W x*
    (∑ j∈range n,t j*w j x*lineField dfix (a' j) ω)^2*(∑ i,u ω i x.val*eval (Z ω) (p i))^2
  let H := fun (ω : Environment dfix)=>∑ x:↥U.vertices,W x*(f x ω)^2*(∑ i,u ω i x.val*eval (Z ω) (p i))^2
  let B := (∑ i,∫ ω,(eval (Z ω) (p i))^2 ∂μ)+(Fintype.card I:ℝ)*S^(b₀+b₀+19800)*R^(-(1:ℝ)/2)
  let D := ∫ ω,∑ x:↥U.vertices,W x*(∑ i,(u ω i x.val)^2) ∂μ
  let E := 4*S^(b₀+b₀+26400)*R^(-(1:ℝ)/2)
  let T := ∑' j,|t j|
  let C := 405*T^2*B*D+((Fintype.card I:ℝ)*T)^2*E
  have hW (x : ↥U.vertices) : 0≤W x := by dsimp [W]; positivity [U.vertexWeight_pos x.val]
  have hB : 0≤B := add_nonneg (sum_nonneg fun i _=>integral_nonneg fun _=>sq_nonneg _) (by positivity)
  have hD : 0≤D := integral_nonneg fun ω=>sum_nonneg fun x _=>mul_nonneg (hW x) (sum_nonneg fun i _=>sq_nonneg _)
  have hE : 0≤E := by dsimp [E]; positivity
  have hT : 0≤T := tsum_nonneg fun _=>abs_nonneg _
  have hC : 0≤C := by dsimp [C]; positivity
  have hF (n : ℕ) : Integrable (F n) μ ∧ (∫ ω,F n ω ∂μ)≤C := by
    let aₙ : K ⊕ Fin n→lp (fun _ : LineIndex dfix=>ℝ) 2 := Sum.elim a (fun j=>a' j)
    let pₙ : I→MvPolynomial (K ⊕ Fin n) ℝ := fun i=>rename Sum.inl (p i)
    have h₂ (j : K⊕Fin n) : ‖aₙ j‖^2≤1 := by cases j with | inl j=>exact hA₂ j | inr j=>exact hA₂' j
    have hmax (j : K⊕Fin n) (b : LineIndex dfix) : |aₙ j b|≤η := by cases j with | inl j=>exact hA j b | inr j=>exact hA' j b
    have hcan (j : K⊕Fin n) (q : ↥U.plaquettes) : ⟪aₙ j,streamLineCoeffs m₀ q.val.1 q.val.2.1 q.val.2.2⟫=0 := by
      cases j with | inl j=>exact hcancel j q | inr j=>exact hcancel' j q
    have hd (i : I) : (pₙ i).totalDegree≤2 := (totalDegree_rename_le _ _).trans (hp i)
    have hco (i : I) : coeffAbsSum (pₙ i)≤S^b₀ := by
      change coeffAbsSum (rename (Sum.inl : K→K⊕Fin n) (p i))≤S^b₀
      rw [coeffAbsSum_rename_of_injective _ Sum.inl Sum.inl_injective]
      exact hcoeff i
    have he (ω : Environment dfix) (i : I) :
        eval (fun j=>lineField dfix (aₙ j) ω) (pₙ i)=eval (Z ω) (p i) := by
      change eval (fun j=>lineField dfix (aₙ j) ω) (rename Sum.inl (p i))=eval (Z ω) (p i)
      rw [eval_rename]
      rfl
    have hit := integrable_finite_profile_potential_sq m₀ U hU hν hR hsize P aₙ h₂ pₙ hd S hS b₀ hco
      Sum.inr (fun j : Fin n=>t j) (fun j=>w j)
    have hbt := integral_finite_profile_potential_sq_le e m₀ U hU hν hV hm₀ s aₙ h₂ hη hmax hcan R A S
      hR hsize hA₀ hηR hS hνS hVS hAS hs p₀ q₀ hc pₙ b₀ hd hco Sum.inr
      (fun j : Fin n=>t j) (fun j=>w j) (fun j x=>hw j x)
    dsimp only at hit hbt
    simp_rw [he] at hit hbt
    have hsum (ω : Environment dfix) (x : ↥U.vertices) :
        (∑ j : Fin n,t j*w j x*lineField dfix (aₙ (Sum.inr j)) ω)=
          ∑ j∈range n,t j*w j x*lineField dfix (a' j) ω := Fin.sum_univ_eq_sum_range (fun j=>t j*w j x*lineField dfix (a' j) ω) n
    simp_rw [hsum] at hit hbt
    have hTn : (∑ j : Fin n,|t j|)≤T := by
      rw [Fin.sum_univ_eq_sum_range (fun j=>|t j|) n]
      exact ht.sum_le_tsum _ (fun _ _=>abs_nonneg _)
    refine ⟨hit,hbt.trans ?_⟩
    change 405*(∑ j : Fin n,|t j|)^2*B*D+((Fintype.card I:ℝ)*(∑ j : Fin n,|t j|))^2*E≤C
    dsimp [C]
    gcongr
  have hae (x : ↥U.vertices) :
      ∀ᵐ ω ∂μ,HasSum (fun j=>t j*w j x*lineField dfix (a' j) ω) (f x ω) := by
    let g := fun j=>(t j*w j x) • lineField dfix (a' j)
    have hg : Summable (fun j=>‖g j‖) := ht.of_nonneg_of_le (fun _=>norm_nonneg _) (fun j=>by
      dsimp [g]
      rw [norm_smul,Real.norm_eq_abs,abs_mul,(lineField dfix).norm_map]
      have h : ‖a' j‖≤1 := by nlinarith [hA₂' j,norm_nonneg (a' j)]
      calc
        _ ≤ |t j| *1*1 := by gcongr; exact hw j x
        _ = _ := by ring)
    have h := Lp.hasSum_coeFn_tsum (tsum_enorm_ne_top_iff_summable_norm.mpr hg)
    rw [(hf x).tsum_eq] at h
    filter_upwards [h,ae_all_iff.2 (fun j=>Lp.coeFn_smul (t j*w j x) (lineField dfix (a' j)))] with ω hω hω'
    exact hω.congr_fun (fun j=>by simpa only [g,Pi.smul_apply,smul_eq_mul] using (hω' j).symm)
  have hlim : ∀ᵐ ω ∂μ,Tendsto (fun n=>F n ω) atTop (𝓝 (H ω)) := by
    filter_upwards [ae_all_iff.2 hae] with ω hω
    exact tendsto_finsetSum _ (fun x _=> (tendsto_const_nhds.mul ((hω x).tendsto_sum_nat.pow 2)).mul tendsto_const_nhds)
  exact integrable_integral_le_of_ae_tendsto_nonneg F H (fun n=>(hF n).1)
    (fun n ω=>sum_nonneg fun x _=>mul_nonneg (mul_nonneg (hW x) (sq_nonneg _)) (sq_nonneg _))
    (fun ω=>sum_nonneg fun x _=>mul_nonneg (mul_nonneg (hW x) (sq_nonneg _)) (sq_nonneg _))
    hlim hC (fun n=>(hF n).2)
end OrientedLines
