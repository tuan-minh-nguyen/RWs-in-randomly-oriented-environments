module

public import OrientedLines.Model.MeanStep
/-! # Higher moments of the constant correction and shifted mean fine energy -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

/-- A centered linear form of the line variables, up to almost-sure equality. -/
def IsLineForm (f : Environment dfix → ℝ) : Prop :=
  ∃ a : lp (fun _ : LineIndex dfix => ℝ) 2, f =ᵐ[environmentLaw dfix] lineField dfix a

namespace IsLineForm
theorem zero : IsLineForm (fun _ : Environment dfix => 0) := by
  use 0
  rw [map_zero]
  exact (Lp.coeFn_zero ℝ 2 (environmentLaw dfix)).symm

theorem const_mul {f : Environment dfix→ℝ} (hf : IsLineForm f) (c : ℝ) :
    IsLineForm (fun ω=>c*f ω) := by
  obtain ⟨a,ha⟩ := hf
  use c • a
  rw [map_smul]
  filter_upwards [ha,Lp.coeFn_smul c (lineField dfix a)] with ω h₁ h₂
  rw [h₁,h₂,Pi.smul_apply,smul_eq_mul]

theorem sub {f g : Environment dfix→ℝ} (hf : IsLineForm f) (hg : IsLineForm g) :
    IsLineForm (fun ω=>f ω-g ω) := by
  obtain ⟨a,ha⟩ := hf
  obtain ⟨b,hb⟩ := hg
  use a-b
  rw [map_sub]
  filter_upwards [ha,hb,Lp.coeFn_sub (lineField dfix a) (lineField dfix b)] with ω h₁ h₂ h₃
  rw [h₁,h₂,h₃,Pi.sub_apply]

theorem finset_sum {J : Type*} (s : Finset J) (f : J→Environment dfix→ℝ)
    (hf : ∀ j∈s,IsLineForm (f j)) : IsLineForm (fun ω=>∑ j∈s,f j ω) := by
  classical
  choose a ha using hf
  let b : J→lp (fun _ : LineIndex dfix=>ℝ) 2 := fun j=>if h : j∈s then a j h else 0
  use ∑ j∈s,b j
  rw [map_sum]
  have hb (j : J) (hj : j∈s) : f j =ᵐ[environmentLaw dfix] lineField dfix (b j) := by
    simpa [b,hj] using ha j hj
  filter_upwards [ae_all_iff.2 (fun j : ↥s=>hb j j.property),
    Lp.coeFn_finsetSum s (fun j=>lineField dfix (b j))] with ω h₁ h₂
  rw [h₂,Finset.sum_apply]
  exact Finset.sum_congr rfl fun j hj=>h₁ ⟨j,hj⟩

theorem streamOp (U : Box 3) (m : StreamMultipliers dfix (2*Real.pi))
    (Q : Site 3→Axis→ℝ) (x : Site 3) (i : Axis) :
    IsLineForm (fun ω=>U.streamOp (multiplierPlaquette m ω) Q x i) := by
  classical
  unfold Box.streamOp Box.streamNum
  simp_rw [div_eq_mul_inv,mul_comm _ (U.edgeWeight x i)⁻¹]
  apply const_mul
  apply finset_sum
  intro p hp
  have h : IsLineForm (fun ω=>multiplierPlaquette m ω p.1 p.2.1 p.2.2) :=
    ⟨_,(ae_lineField_streamLineCoeffs m p.1 p.2.1 p.2.2).symm⟩
  -- All spatial factors in the stream sum are deterministic.
  convert (h.const_mul (U.plaquetteWeight p.1 p.2.1 p.2.2 *
    ((if (x,i)=(p.1,p.2.1) then faceB Q p.1 p.2.1 p.2.2/2 else 0)
    +(if (x,i)=(p.1+unit p.2.2,p.2.1) then faceB Q p.1 p.2.1 p.2.2/2 else 0)
    -(if (x,i)=(p.1,p.2.2) then faceA Q p.1 p.2.1 p.2.2/2 else 0)
    -(if (x,i)=(p.1+unit p.2.1,p.2.2) then faceA Q p.1 p.2.1 p.2.2/2 else 0)))) using 1
  funext ω
  ring

theorem edgeMean (U : Box 3) (F : Environment dfix→Site 3→Axis→ℝ)
    (hF : ∀ x i,IsLineForm (fun ω=>F ω x i)) (i : Axis) :
    IsLineForm (fun ω=>U.edgeMean (F ω) i) := by
  classical
  unfold Box.edgeMean
  simp_rw [div_eq_mul_inv,mul_comm _ (U.volume:ℝ)⁻¹]
  exact (finset_sum (U.edgeSet i) _ (fun x _=>(hF x i).const_mul _)).const_mul _

/-- Every squared linear form has moment growth controlled by its variance. -/
theorem lpNorm_sq_le {f : Environment dfix→ℝ} (hf : IsLineForm f)
    {k : ℕ} (hk : 1≤k) :
    MemLp (fun ω=>f ω^2) (k:ℝ≥0∞) (environmentLaw dfix) ∧
      lpNorm (fun ω=>f ω^2) (k:ℝ≥0∞) (environmentLaw dfix)≤
        2*(Real.exp 2)^2*k*(∫ ω,f ω^2 ∂environmentLaw dfix) := by
  obtain ⟨a,ha⟩ := hf
  let μ := environmentLaw dfix
  have hA : MemLp (lineField dfix a : Environment dfix→ℝ) (↑(2*k):ℝ≥0∞) μ := by
    exact_mod_cast (hasSubgaussianMGF_lineField a).memLp ((2*k:ℕ):NNReal)
  have h := lpNorm_sq_eq_double (show 0<k by omega) (MemLp.ae_eq ha.symm hA)
  refine ⟨h.1,?_⟩
  rw [h.2,lpNorm_congr_ae_line ha hA,
    integral_congr_ae (ha.mono fun ω hω=>by rw [hω]),integral_lineField_sq_eq]
  have hbd := lpNorm_lineField_le a (k:=2*k) (by omega)
  refine (pow_le_pow_left₀ lpNorm_nonneg hbd 2).trans_eq ?_
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
  push_cast
  ring
/-- Weighted sums of squared linear forms have the same dimension-independent
moment bound in terms of their expectation. -/
theorem lpNorm_weighted_sq_sum_le {J : Type*} (T : Finset J)
    (f : J→Environment dfix→ℝ) (w : J→ℝ) (hw : ∀ j∈T,0≤w j)
    (hf : ∀ j∈T,IsLineForm (f j)) {k : ℕ} (hk : 1≤k) :
    let X := fun ω=>∑ j∈T,w j*(f j ω)^2
    MemLp X (k:ℝ≥0∞) (environmentLaw dfix) ∧
      lpNorm X (k:ℝ≥0∞) (environmentLaw dfix)≤
        2*(Real.exp 2)^2*k*(∫ ω,X ω ∂environmentLaw dfix) := by
  classical
  dsimp only
  let μ := environmentLaw dfix
  let Y := fun j ω=>w j*(f j ω)^2
  have hm (j : J) (hj : j∈T) := ((hf j hj).lpNorm_sq_le hk).1.const_mul (w j)
  have hI (j : J) (hj : j∈T) := (hm j hj).integrable (by exact_mod_cast hk)
  have hb (j : J) (hj : j∈T) :
      lpNorm (Y j) (k:ℝ≥0∞) μ≤2*(Real.exp 2)^2*k*(∫ ω,Y j ω ∂μ) := by
    rw [show Y j=(w j) • (fun ω=>(f j ω)^2) from rfl,lpNorm_const_smul,
      coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg (hw j hj)]
    simp_rw [Pi.smul_apply,smul_eq_mul,integral_const_mul]
    nlinarith only [mul_le_mul_of_nonneg_left ((hf j hj).lpNorm_sq_le hk).2 (hw j hj)]
  change MemLp (fun ω=>∑ j∈T,Y j ω) (k:ℝ≥0∞) μ ∧ _
  have he : (fun ω=>∑ j∈T,Y j ω)=∑ j∈T,Y j := by
    funext ω
    simp [Finset.sum_apply]
  refine ⟨memLp_finsetSum T hm,?_⟩
  change lpNorm (fun ω=>∑ j∈T,Y j ω) (k:ℝ≥0∞) μ≤_
  rw [integral_finsetSum T hI]
  calc
    _ ≤ ∑ j∈T,lpNorm (Y j) (k:ℝ≥0∞) μ := by rw [he]; exact lpNorm_sum_le hm (by exact_mod_cast hk)
    _ ≤ ∑ j∈T,2*(Real.exp 2)^2*k*(∫ ω,Y j ω ∂μ) := sum_le_sum hb
    _ = _ := by rw [Finset.mul_sum]
end IsLineForm

/-- Higher moments of the actual constant trial-field oscillation. -/
theorem lpNorm_dyadic_constant_trial_oscillation_le
    (U : Box 3) (N n : ℕ) (hsize : ∀ i,U.size i=2^N)
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    (hσ : ∀ i j,0<σ i j) (s : Axis→ℝ) (hs : ∀ i,0<s i)
    {ν S V : ℝ} (hν : 0<ν) (hS : ∀ i,s i≤S)
    (hV : 0≤V)
    (hvar : ∀ b∈range n,∀ i j,‖streamLineCoeffs (dyadicStreamBand σ hσ (N+b+1)) 0 i j‖^2/(s i*s j)≤V)
    (p : Axis→ℝ) {k : ℕ} (hk : 1≤k) :
    let m := dyadicStreamCutoff σ hσ (N+n)-dyadicStreamCutoff σ hσ N
    let F := fun ω=>U.streamOp (multiplierPlaquette m ω) (constField (fun i=>p i/Real.sqrt (s i)))
    let E := fun ω x i=>Real.sqrt ν⁻¹*(F ω x i-U.edgeMean (F ω) i)
    MemLp (fun ω=>U.edgeInner (E ω) (E ω)) (k:ℝ≥0∞) (environmentLaw dfix) ∧
      lpNorm (fun ω=>U.edgeInner (E ω) (E ω)) (k:ℝ≥0∞) (environmentLaw dfix)≤
        20736*(Real.exp 2)^2*k*V*(S/ν)*(∑ i,p i^2) := by
  classical
  dsimp only
  let m := dyadicStreamCutoff σ hσ (N+n)-dyadicStreamCutoff σ hσ N
  let F := fun ω=>U.streamOp (multiplierPlaquette m ω) (constField (fun i=>p i/Real.sqrt (s i)))
  let E := fun ω x i=>Real.sqrt ν⁻¹*(F ω x i-U.edgeMean (F ω) i)
  have hF (x : Site 3) (i : Axis) : IsLineForm (fun ω=>F ω x i) := IsLineForm.streamOp U m _ x i
  have hE (x : Site 3) (i : Axis) : IsLineForm (fun ω=>E ω x i) :=
    ((hF x i).sub (IsLineForm.edgeMean U F hF i)).const_mul _
  have he (ω : Environment dfix) : U.edgeInner (E ω) (E ω)=
      ∑ j∈U.edges,(U.edgeWeight j.1 j.2/(U.volume:ℝ))*(E ω j.1 j.2)^2 := by
    unfold Box.edgeInner
    rw [Finset.sum_div]
    apply sum_congr rfl
    intro j _
    ring
  have h := IsLineForm.lpNorm_weighted_sq_sum_le U.edges (fun j ω=>E ω j.1 j.2)
    (fun j=>U.edgeWeight j.1 j.2/(U.volume:ℝ))
    (fun j _=>div_nonneg (U.edgeWeight_pos j.1 j.2).le (Nat.cast_nonneg _))
    (fun j _=>hE j.1 j.2) hk
  simp_rw [←he] at h
  refine ⟨h.1,h.2.trans ?_⟩
  have hb := integral_dyadic_constant_trial_oscillation_le U N n hsize σ hσ s hs hν hS hV hvar p
  dsimp only at hb
  nlinarith only [mul_le_mul_of_nonneg_left hb (show 0≤2*(Real.exp 2)^2*(k:ℝ) by positivity)]

/-- Higher moments of the normalized mean of the added dyadic stream bands. -/
theorem lpNorm_dyadic_normalized_stream_mean_sq_le
    (U : Box 3) (hsize : ∀ i,0<U.size i) (N n : ℕ)
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    (hσ : ∀ i j,0<σ i j) (s : Axis→ℝ) (hs : ∀ i,0<s i)
    (p : Axis→ℝ) {V : ℝ} (hV : 0≤V)
    (hvar : ∀ b∈range n,∀ i j,‖streamLineCoeffs (dyadicStreamBand σ hσ (N+b+1)) 0 i j‖^2/(s i*s j)≤V)
    {k : ℕ} (hk : 1≤k) :
    let m := dyadicStreamCutoff σ hσ (N+n)-dyadicStreamCutoff σ hσ N
    let F := fun ω=>U.streamOp (multiplierPlaquette m ω) (constField (fun i=>p i/Real.sqrt (s i)))
    let H := fun ω i=>(Real.sqrt (s i))⁻¹*U.edgeMean (F ω) i
    MemLp (fun ω=>∑ i,(H ω i)^2) (k:ℝ≥0∞) (environmentLaw dfix) ∧
      lpNorm (fun ω=>∑ i,(H ω i)^2) (k:ℝ≥0∞) (environmentLaw dfix)≤
        1728*(Real.exp 2)^2*k*n*V*(∑ i,p i^2) := by
  dsimp only
  let m := dyadicStreamCutoff σ hσ (N+n)-dyadicStreamCutoff σ hσ N
  let F := fun ω=>U.streamOp (multiplierPlaquette m ω) (constField (fun i=>p i/Real.sqrt (s i)))
  let H := fun ω i=>(Real.sqrt (s i))⁻¹*U.edgeMean (F ω) i
  have hF (x : Site 3) (i : Axis) : IsLineForm (fun ω=>F ω x i) := IsLineForm.streamOp U m _ x i
  have hH (i : Axis) : IsLineForm (fun ω=>H ω i) :=
    (IsLineForm.edgeMean U F hF i).const_mul _
  have h := IsLineForm.lpNorm_weighted_sq_sum_le (univ : Finset Axis) (fun i ω=>H ω i)
    (fun _=>1) (fun _ _=>by norm_num) (fun i _=>hH i) hk
  simp only [one_mul] at h
  refine ⟨h.1,h.2.trans ?_⟩
  have hb := integral_dyadic_normalized_stream_mean_sq_le U hsize N n σ hσ s hs p hV hvar
  dsimp only at hb
  nlinarith only [mul_le_mul_of_nonneg_left hb (show 0≤2*(Real.exp 2)^2*(k:ℝ) by positivity)]



end OrientedLines

namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem IsLineForm.lpNorm_le_variance {f : Environment dfix→ℝ}
    (hf : IsLineForm f) {k : ℕ} (hk : 1≤k) :
    MemLp f (k:ℝ≥0∞) (environmentLaw dfix) ∧
    lpNorm f (k:ℝ≥0∞) (environmentLaw dfix)≤
      Real.exp 2*Real.sqrt (k:ℝ)*Real.sqrt (∫ ω,f ω^2 ∂environmentLaw dfix) := by
  obtain ⟨a,ha⟩ := hf
  have hm : MemLp (lineField dfix a : Environment dfix→ℝ) (k:ℝ≥0∞) (environmentLaw dfix) := by
    exact_mod_cast (hasSubgaussianMGF_lineField a).memLp (k:NNReal)
  refine ⟨MemLp.ae_eq ha.symm hm,?_⟩
  rw [lpNorm_congr_ae_line ha hm,integral_congr_ae (ha.mono fun ω hω=>by rw [hω]),
    integral_lineField_sq_eq,Real.sqrt_sq (norm_nonneg _)]
  exact lpNorm_lineField_le a hk

/-- For the actual added bands both terms of (oscerr) have the required
dependence on the scale parameters, at every positive integer order. -/
theorem lpNorm_cutoff_oscillation_le (U : Box 3) (N n : ℕ) (hU : ∀ i,U.size i=2^N)
    {s ν : ℝ} (hν : 3≤ν) (hνs : ν≤s) (hd : dfix=2∨dfix=3)
    (p : Axis→ℝ) {k : ℕ} (hk : 1≤k) :
    let a := fun i : Axis=>if (i:ℕ)<dfix then s else ν
    let σ := lineStreamDiagonal dfix s ν
    let hσ := lineStreamDiagonal_pos (dfix:=dfix) (show 0<s by linarith) (show 0<ν by linarith)
    let m := dyadicStreamCutoff σ hσ (N+n)-dyadicStreamCutoff σ hσ N
    let F := fun ω=>U.streamOp (multiplierPlaquette m ω) (constField (fun i=>p i/Real.sqrt (a i)))
    let H := fun ω i=>(Real.sqrt (a i))⁻¹*U.edgeMean (F ω) i
    let E := fun ω x i=>Real.sqrt ν⁻¹*(F ω x i-U.edgeMean (F ω) i)
    let t := meanStepT dfix s ν
    let b := 2*((n:ℝ)*Real.log 2)*ν*t/(Real.pi*s)
    let μ := environmentLaw dfix
    (MemLp (fun ω=>∑ i,(H ω i)^2) (k:ℝ≥0∞) μ ∧
      lpNorm (fun ω=>∑ i,(H ω i)^2) (k:ℝ≥0∞) μ≤1728*(Real.exp 2)^2*Real.pi^2*k*b*(∑ i,p i^2)) ∧
    (MemLp (fun ω=>U.edgeInner (E ω) (E ω)) (k:ℝ≥0∞) μ ∧
      lpNorm (fun ω=>U.edgeInner (E ω) (E ω)) (k:ℝ≥0∞) μ≤41472*(Real.exp 2)^2*Real.pi*Real.log 2*k*t*(∑ i,p i^2)) := by
  dsimp only
  let a := fun i : Axis=>if (i:ℕ)<dfix then s else ν
  let σ := lineStreamDiagonal dfix s ν
  have hs : 0<s := by linarith
  have hν₀ : 0<ν := by linarith
  let hσ := lineStreamDiagonal_pos (dfix:=dfix) hs hν₀
  let t := meanStepT dfix s ν
  let V := 2*Real.pi*Real.log 2*ν*t/s
  have ha (i : Axis) : 0<a i := by dsimp [a]; split <;> linarith
  have haS (i : Axis) : a i≤s := by dsimp [a]; split <;> linarith
  have hV : 0≤V := by dsimp [V,t,meanStepT]; split <;> positivity
  have hv (j : ℕ) (_ : j∈range n) (i l : Axis) :
      ‖streamLineCoeffs (dyadicStreamBand σ hσ (N+j+1)) 0 i l‖^2/(a i*a l)≤V :=
    normalized_dyadic_band_le_meanStepT hs hν₀ hd (N+j) i l
  have hH := lpNorm_dyadic_normalized_stream_mean_sq_le U
    (fun i=>by rw [hU]; positivity) N n σ hσ a ha p hV hv hk
  have hE := lpNorm_dyadic_constant_trial_oscillation_le U N n hU σ hσ a ha hν₀ haS hV hv p hk
  dsimp only at hH hE
  refine ⟨⟨hH.1,hH.2.trans_eq ?_⟩,⟨hE.1,hE.2.trans_eq ?_⟩⟩
  · dsimp [V,t]; field_simp
  · dsimp [V,t]; field_simp; ring

end OrientedLines

namespace OrientedLines
open Analysis Discrete Matrix
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

/-- The expectation part of (moment.fine), evaluated at the random shifted
datum. The defect is from the actual canonical mean fine matrix. -/
theorem lpNorm_shifted_expected_fine_energy_le (U : Box 3) (hU : 0<U.volume)
    {ν : ℝ} (hν : 0<ν) (m₀ : StreamMultipliers dfix (2*Real.pi))
    (a : Axis→ℝ) (ha : ∀ i,0<a i)
    (hcanon : ∀ P Q : Datum 3,U.meanCoarseBil (environmentLaw dfix) hU (fun _ _=>hν) (multiplierPlaquette m₀) P Q=
      U.meanCoarseBil (environmentLaw dfix) hU (fun _ _=>hν) (multiplierPlaquette m₀) (P.1,0) (Q.1,0)+
      ∑ i,(a i)⁻¹*(P.2 i*Q.2 i))
    (hlower : ∀ p : Axis→ℝ,(∑ i,a i*(p i)^2)≤U.meanCoarseBil (environmentLaw dfix) hU (fun _ _=>hν) (multiplierPlaquette m₀) (p,0) (p,0))
    (p q : Axis→ℝ) (hpq : (∑ i,p i^2)+(∑ i,q i^2)≤1)
    (H : Environment dfix→Axis→ℝ) (hH : ∀ i,IsLineForm (fun ω=>H ω i))
    {k : ℕ} (hk : 1≤k) :
    let μ := environmentLaw dfix
    let N : Matrix (Axis⊕Axis) (Axis⊕Axis) ℝ := fun i j=>∫ ω,U.normalizedCoarseMatrix hU hν (multiplierPlaquette m₀ ω) a i j ∂μ
    let B : Matrix Axis Axis ℝ := Matrix.of fun i j=>U.meanCoarseBil μ hU (fun _ _=>hν) (multiplierPlaquette m₀)
      (Pi.single i 1,0) (Pi.single j 1,0)
    let Δ := Matrix.diagonal fun i=>(Real.sqrt (a i))⁻¹
    let δ := (Δ*B*Δ-1).trace
    let c := fun ω=>Sum.elim p (fun i=>q i-H ω i)
    let V := ∫ ω,∑ i,(H ω i)^2 ∂μ
    let X := fun ω=>c ω ⬝ᵥ (N *ᵥ c ω)-((∑ i,p i^2)+(∑ i,q i^2))
    MemLp X (k:ℝ≥0∞) μ ∧
      lpNorm X (k:ℝ≥0∞) μ≤δ+2*Real.exp 2*Real.sqrt (k:ℝ)*Real.sqrt V+2*(Real.exp 2)^2*k*V := by
  classical
  dsimp only
  let μ := environmentLaw dfix
  let N : Matrix (Axis⊕Axis) (Axis⊕Axis) ℝ := fun i j=>∫ ω,U.normalizedCoarseMatrix hU hν (multiplierPlaquette m₀ ω) a i j ∂μ
  let B : Matrix Axis Axis ℝ := Matrix.of fun i j=>U.meanCoarseBil μ hU (fun _ _=>hν) (multiplierPlaquette m₀)
    (Pi.single i 1,0) (Pi.single j 1,0)
  let Δ := Matrix.diagonal fun i=>(Real.sqrt (a i))⁻¹
  let δ := (Δ*B*Δ-1).trace
  let c := fun ω=>Sum.elim p (fun i=>q i-H ω i)
  let V := ∫ ω,∑ i,(H ω i)^2 ∂μ
  let X := fun ω=>c ω ⬝ᵥ (N *ᵥ c ω)-((∑ i,p i^2)+(∑ i,q i^2))
  let z := Sum.elim p (0:Axis→ℝ)
  let h := z ⬝ᵥ (N *ᵥ z)-(∑ i,p i^2)
  let L := fun ω=>∑ i,q i*H ω i
  let W := fun ω=>∑ i,(H ω i)^2
  have hδ := normalized_mean_matrix_bounds U hU hν m₀ a ha hcanon hlower
  have hZ := hδ.2.1 z
  have hz : (∑ i : Axis⊕Axis,z i^2)=∑ i,p i^2 := by simp [z,Fintype.sum_sum_type]
  rw [hz] at hZ
  have hh : 0≤h ∧ h≤δ := by
    refine ⟨by dsimp [h]; linarith [hZ.1],?_⟩
    have hp : (∑ i,p i^2)≤1 := by linarith [Finset.sum_nonneg (fun i (_ : i∈univ)=>sq_nonneg (q i))]
    have := mul_le_mul_of_nonneg_left hp hδ.1
    dsimp only [h,δ]
    nlinarith only [hZ.2,this]
  have hL : IsLineForm L := IsLineForm.finset_sum univ _ (fun i _=>(hH i).const_mul _)
  have hW := IsLineForm.lpNorm_weighted_sq_sum_le (univ : Finset Axis) (fun i ω=>H ω i)
    (fun _=>1) (fun _ _=>by norm_num) (fun i _=>hH i) hk
  simp only [one_mul] at hW
  have hL' := hL.lpNorm_le_variance hk
  have hL₂ := hL.lpNorm_sq_le (k:=1) (by norm_num)
  have hW₁ := IsLineForm.lpNorm_weighted_sq_sum_le (univ : Finset Axis) (fun i ω=>H ω i)
    (fun _=>1) (fun _ _=>by norm_num) (fun i _=>hH i) (k:=1) (by norm_num)
  simp only [one_mul] at hW₁
  have hineq : (∫ ω,(L ω)^2 ∂μ)≤V := by
    apply integral_mono (hL₂.1.integrable (by norm_num)) (hW₁.1.integrable (by norm_num))
    intro ω
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq univ q (H ω)
    have hq : (∑ i,q i^2)≤1 := by linarith [Finset.sum_nonneg (fun i (_ : i∈univ)=>sq_nonneg (p i))]
    have hnon : 0≤∑ i,(H ω i)^2 := Finset.sum_nonneg (fun i _=>sq_nonneg _)
    exact hcs.trans (by simpa [one_mul] using mul_le_mul_of_nonneg_right hq hnon)
  have he (ω : Environment dfix) : X ω=h-2*L ω+W ω := by
    have hsplit := dot_expected_normalizedCoarseMatrix_split U hU hν m₀ a ha hcanon p (fun i=>q i-H ω i)
    dsimp only [c,X,z,h,L,W]
    rw [hsplit]
    simp_rw [sub_sq]
    rw [Finset.sum_add_distrib,Finset.sum_sub_distrib]
    simp_rw [show ∀ i : Axis,2*q i*H ω i=2*(q i*H ω i) from fun i=>by ring,←Finset.mul_sum]
    change _ = _
    dsimp [N,μ]
    ring
  have hconst : MemLp (fun _ : Environment dfix=>h) (k:ℝ≥0∞) μ := memLp_const _
  have hsub := hconst.sub (hL'.1.const_mul (2:ℝ))
  have hmem := hsub.add hW.1
  have he' : X=(fun ω=>h-2*L ω+W ω) := funext he
  change MemLp X (k:ℝ≥0∞) μ ∧ lpNorm X (k:ℝ≥0∞) μ≤δ+2*Real.exp 2*Real.sqrt (k:ℝ)*Real.sqrt V+2*(Real.exp 2)^2*k*V
  rw [he']
  refine ⟨hmem,?_⟩
  have h₁ := lpNorm_add_le (g:=W) hsub (by exact_mod_cast hk)
  have h₂ := lpNorm_sub_le (g:=fun ω=>2*L ω) hconst (by exact_mod_cast hk)
  -- Apply the triangle inequality to the two scalar terms and the squared shift.
  change lpNorm (fun ω=>h-2*L ω+W ω) (k:ℝ≥0∞) μ≤_
  calc
    _ ≤ lpNorm (fun ω=>h-2*L ω) (k:ℝ≥0∞) μ+lpNorm W (k:ℝ≥0∞) μ := h₁
    _ ≤ (lpNorm (fun _ : Environment dfix=>h) (k:ℝ≥0∞) μ+lpNorm (fun ω=>2*L ω) (k:ℝ≥0∞) μ)+lpNorm W (k:ℝ≥0∞) μ := by
      exact add_le_add_left h₂ _
    _ ≤ _ := by
      rw [lpNorm_const (by exact_mod_cast (show k≠0 by omega)) (IsProbabilityMeasure.ne_zero μ),
        Real.norm_eq_abs,abs_of_nonneg hh.1,
        show (fun ω=>2*L ω)=(2:ℝ) • L from rfl,lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg (by norm_num : 0≤(2:ℝ))]
      simp only [probReal_univ,Real.one_rpow,mul_one]
      have hLbd : lpNorm L (k:ℝ≥0∞) μ≤Real.exp 2*Real.sqrt (k:ℝ)*Real.sqrt V :=
        hL'.2.trans (by gcongr)
      have h₂ := mul_le_mul_of_nonneg_left hLbd (by norm_num : 0≤(2:ℝ))
      nlinarith only [hh.2,h₂,hW.2]

end OrientedLines
