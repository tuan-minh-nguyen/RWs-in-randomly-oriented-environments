module

public import OrientedLines.Model.BoundaryCutoff
public import OrientedLines.Model.StationaryFace
public import OrientedLines.Analysis.MinkowskiEnvironment

/-!
# Boundary projection of a stationary Fourier band

We translate the face potential in the environment space, take pointwise
antisymmetric representatives, and apply the smooth cutoff. We obtain the
expected squared projection estimate (bdry) with a uniform constant.
-/

@[expose] public section

namespace OrientedLines
open MeasureTheory Filter Finset Discrete
open scoped ENNReal NNReal
variable {dfix : ℕ}
local notation "μ" => environmentLaw dfix
local notation "L" => EnvL2 dfix

theorem ae_coeFn_sum {ι : Type*} (s : Finset ι) (v : ι → L) :
    ((∑ j∈s,v j):L) =ᵐ[μ] fun ω=>∑ j∈s,v j ω := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [sum_empty]
    exact Lp.coeFn_zero ℝ 2 μ
  | insert j s hj ih =>
    simp only [sum_insert hj]
    filter_upwards [Lp.coeFn_add (v j) (∑ k∈s,v k),ih] with ω hω h
    rw [hω,Pi.add_apply,h]

/-- A pointwise antisymmetric representative of the stationary face field. -/
noncomputable def stationaryFace (W : Axis → L) (ω : Environment dfix)
    (x : Lattice) (i j : Axis) : ℝ :=
  transLp x (gradientLp i (W j)) ω - transLp x (gradientLp j (W i)) ω

theorem stationaryFace_antisymm (W : Axis → L) (ω : Environment dfix)
    (x : Lattice) (i j : Axis) :
    stationaryFace W ω x j i = -stationaryFace W ω x i j := by
  unfold stationaryFace; ring

theorem ae_transLp_facePotential (W : Axis → L) (x : Lattice) (i j : Axis) :
    transLp x (facePotentialLp W i j) =ᵐ[μ] fun ω=>stationaryFace W ω x i j := by
  rw [facePotentialLp,map_sub]
  exact Lp.coeFn_sub _ _

theorem adjCurl_transLp_facePotential (W V : Axis → L)
    (hV : ∀ i, (∑ j,adjGradientLp j (facePotentialLp W j i))=V i)
    (x : Lattice) (i : Axis) :
    adjCurl (fun x j k => transLp x (facePotentialLp W j k)) x i = transLp x (V i) := by
  rw [← hV i,map_sum,adjCurl]
  apply Finset.sum_congr rfl
  intro j _
  rw [adjGradientLp,map_sub,transLp_transLp]
  rw [show x-unit j = -unitVec j+x by change x-unitVec j = -unitVec j+x; abel]

theorem ae_adjCurl_of_ae {B : Lattice → Axis → Axis → L}
    {b : Environment dfix → Lattice → Axis → Axis → ℝ}
    (hb : ∀ x i j, B x i j =ᵐ[μ] fun ω=>b ω x i j) (x : Lattice) (i : Axis) :
    (adjCurl (E:=L) B x i : L) =ᵐ[μ] fun ω=>adjCurl (b ω) x i := by
  have hs (j : Axis) : B (x-unit j) j i-B x j i =ᵐ[μ]
      fun ω=>b ω (x-unit j) j i-b ω x j i := by
    filter_upwards [Lp.coeFn_sub (B (x-unit j) j i) (B x j i),
      hb (x-unit j) j i,hb x j i] with ω h₀ h₁ h₂
    rw [h₀,Pi.sub_apply,h₁,h₂]
  filter_upwards [ae_coeFn_sum univ (fun j=>B (x-unit j) j i-B x j i),ae_all_iff.2 hs] with ω h₀ h₁
  rw [adjCurl,h₀,adjCurl]
  exact Finset.sum_congr rfl fun j _=>h₁ j

theorem ae_cutoff_adjCurl_stationaryFace (W : Axis → L) (η : Lattice → ℝ)
    (x : Lattice) (i : Axis) :
    (adjCurl (E:=L) (fun x j k=>η x • transLp x (facePotentialLp W j k)) x i : L) =ᵐ[μ]
      fun ω=>adjCurl (fun x j k=>η x*stationaryFace W ω x j k) x i := by
  apply ae_adjCurl_of_ae
  intro x j k
  filter_upwards [Lp.coeFn_smul (η x) (transLp x (facePotentialLp W j k)),
    ae_transLp_facePotential W x j k] with ω h₁ h₂
  rw [h₁,Pi.smul_apply,h₂,smul_eq_mul]

theorem norm_transLp_forward_sub (x : Lattice) (k : Axis) (f : L) :
    ‖transLp (x+unit k) f-transLp x f‖ = ‖gradientLp k f‖ := by
  rw [gradientLp,← (transLp x).norm_map (transLp (unitVec k) f-f),map_sub,transLp_transLp]
  rw [show x+unit k=unitVec k+x by change x+unitVec k=unitVec k+x; abel]

theorem norm_stationary_cutoff_curl_error_le (W V : Axis → L)
    (hV : ∀ i, (∑ j,adjGradientLp j (facePotentialLp W j i))=V i)
    (η : Lattice → ℝ) (ρ σ C : ℝ) (hρ : 0<ρ) (hσ : 0≤σ) (hC : 0≤C)
    (hη : ∀ x, |η x-1|≤1) (hηd : ∀ x j, |η (x-unit j)-η x|≤C/ρ)
    (hVn : ∀ i, ‖V i‖≤σ) (hBn : ∀ i j, ‖facePotentialLp W i j‖≤ρ*σ)
    (x : Lattice) (i : Axis) :
    ‖adjCurl (fun x j k=>η x • transLp x (facePotentialLp W j k)) x i-transLp x (V i)‖≤
      (1+3*C)*σ := by
  rw [← adjCurl_transLp_facePotential W V hV x i]
  refine norm_adjCurl_cutoff_sub_le_scaled _ _ x i ρ σ C hρ hσ hC (hη x) (hηd x) ?_ ?_
  · rw [adjCurl_transLp_facePotential W V hV,(transLp x).norm_map]
    exact hVn i
  · intro j
    rw [(transLp (x-unit j)).norm_map]
    exact hBn j i

theorem norm_stationary_cutoff_curl_error_diff_le (W V : Axis → L)
    (hV : ∀ i, (∑ j,adjGradientLp j (facePotentialLp W j i))=V i)
    (η : Lattice → ℝ) (ρ σ C : ℝ) (hρ : 0<ρ) (hσ : 0≤σ) (hC : 0≤C)
    (hη : ∀ x, |η x-1|≤1)
    (hηd : ∀ x j, |η (x-unit j)-η x|≤C/ρ)
    (hηd' : ∀ x k, |η (x+unit k)-η x|≤C/ρ)
    (hηdd : ∀ x j k, |(η (x+unit k-unit j)-η (x+unit k))-(η (x-unit j)-η x)|≤C/ρ^2)
    (hVn : ∀ i, ‖V i‖≤σ) (hBn : ∀ i j, ‖facePotentialLp W i j‖≤ρ*σ)
    (hVd : ∀ i k, ‖gradientLp k (V i)‖≤σ/ρ)
    (hBd : ∀ i j k, ‖gradientLp k (facePotentialLp W i j)‖≤σ)
    (x : Lattice) (i k : Axis) :
    ‖(adjCurl (fun x j l=>η x • transLp x (facePotentialLp W j l)) (x+unit k) i-
      transLp (x+unit k) (V i))-
      (adjCurl (fun x j l=>η x • transLp x (facePotentialLp W j l)) x i-transLp x (V i))‖≤
      (1+C+6*C)*(σ/ρ) := by
  rw [← adjCurl_transLp_facePotential W V hV (x+unit k) i,
    ← adjCurl_transLp_facePotential W V hV x i]
  rw [show 1+C+6*C=1+C+2*(3:ℕ)*C by norm_num]
  refine norm_adjCurl_cutoff_diff_le (fun x j k=>transLp x (facePotentialLp W j k)) _ x (x+unit k) i ρ σ C hρ hσ hC
    (hη _) (hηd' x k) (hηd _) (fun j=>hηdd x j k) ?_ ?_ ?_ ?_
  · rw [adjCurl_transLp_facePotential W V hV,(transLp x).norm_map]
    exact hVn i
  · rw [adjCurl_transLp_facePotential W V hV,adjCurl_transLp_facePotential W V hV,
      norm_transLp_forward_sub]
    exact hVd i k
  · intro j
    rw [(transLp (x-unit j)).norm_map]
    exact hBn j i
  · intro j
    rw [show x+unit k-unit j=x-unit j+unit k by abel,norm_transLp_forward_sub]
    exact hBd j i k

theorem ae_stationaryFace_curl (W V : Axis → L)
    (hV : ∀ i, (∑ j,adjGradientLp j (facePotentialLp W j i))=V i)
    (x : Lattice) (i : Axis) :
    transLp x (V i) =ᵐ[μ] fun ω=>adjCurl (stationaryFace W ω) x i := by
  rw [← adjCurl_transLp_facePotential W V hV x i]
  exact ae_adjCurl_of_ae (ae_transLp_facePotential W) x i

theorem aestronglyMeasurable_weightedEdgeRestrict (U : Box 3)
    (F : Environment dfix → Lattice → Axis → ℝ)
    (hF : ∀ x i, AEStronglyMeasurable (fun ω=>F ω x i) μ) :
    AEStronglyMeasurable (fun ω=>U.weightedEdgeRestrict (F ω)) μ := by
  change AEStronglyMeasurable (fun ω=>WithLp.toLp 2 (fun e : ↥U.edges=>U.edgeScale e*F ω e.val.1 e.val.2)) μ
  apply (PiLp.continuous_toLp 2 (fun _ : ↥U.edges=>ℝ)).comp_aestronglyMeasurable
  exact (aemeasurable_pi_lambda _ fun (e : ↥U.edges)=>aemeasurable_const.mul (hF e.val.1 e.val.2).aemeasurable).aestronglyMeasurable

theorem ae_weightedEdgeRestrict_eq (U : Box 3)
    (F G : Environment dfix → Lattice → Axis → ℝ)
    (h : ∀ x i, ∀ᵐ ω ∂μ,F ω x i=G ω x i) :
    (fun ω=>U.weightedEdgeRestrict (F ω))=ᵐ[μ] (fun ω=>U.weightedEdgeRestrict (G ω)) := by
  have hh : ∀ᵐ ω ∂μ,∀ e : ↥U.edges,F ω e.val.1 e.val.2=G ω e.val.1 e.val.2 :=
    ae_all_iff.2 fun (e : ↥U.edges)=>h e.val.1 e.val.2
  filter_upwards [hh] with ω hω
  ext e
  simp only [Box.weightedEdgeRestrict_apply,hω e]

theorem ae_curl_error_stationaryFace (W V : Axis → L)
    (hV : ∀ i, (∑ j,adjGradientLp j (facePotentialLp W j i))=V i)
    (η : Lattice → ℝ) (x : Lattice) (i : Axis) :
    (transLp x (V i)-adjCurl (fun y j k=>η y • transLp y (facePotentialLp W j k)) x i : L) =ᵐ[μ]
      fun ω=>adjCurl (stationaryFace W ω) x i-
        adjCurl (fun y j k=>η y*stationaryFace W ω y j k) x i := by
  filter_upwards [Lp.coeFn_sub (transLp x (V i))
    (adjCurl (fun y j k=>η y • transLp y (facePotentialLp W j k)) x i),
    ae_stationaryFace_curl W V hV x i,ae_cutoff_adjCurl_stationaryFace W η x i] with ω h₀ h₁ h₂
  rw [h₀,Pi.sub_apply,h₁,h₂]

/-- The expected squared gradient projection on a cube, from the stationary face potential. -/
theorem integral_gradientProjection_stationary_le (U : Box 3) (n t : ℕ)
    (hn : ∀ i,U.size i=n) (hn₀ : 0<n)
    (W V : Axis → L)
    (hV : ∀ i, (∑ j,adjGradientLp j (facePotentialLp W j i))=V i)
    (η : Lattice → ℝ) (ρ σ C : ℝ) (hρ : 0<ρ) (hσ : 0≤σ) (hC : 0≤C)
    (hη₀ : ∀ x, η x≠0 → ∀ i,U.corner i+1<x i ∧ x i+2<U.corner i+U.size i)
    (hη₁ : ∀ x, (∀ i,U.corner i+t≤x i ∧ x i+t≤U.corner i+U.size i) → η x=1)
    (hη : ∀ x, |η x-1|≤1) (hηd : ∀ x j, |η (x-unit j)-η x|≤C/ρ)
    (hVn : ∀ i, ‖V i‖≤σ) (hBn : ∀ i j, ‖facePotentialLp W i j‖≤ρ*σ) :
    (∫ ω, ‖U.gradientProjection (U.weightedEdgeRestrict (fun x i=> V i (translate x ω)))‖^2 ∂μ) ≤
      72*(t+1)/(n:ℝ)*((1+3*C)*σ)^2 := by
  let B := stationaryFace W
  let F := fun ω=>adjCurl (B ω)
  let J := fun ω=>adjCurl (fun x i j=>η x* B ω x i j)
  have hF (x : Lattice) (i : Axis) : AEStronglyMeasurable (fun ω=>F ω x i) μ :=
    (Lp.aestronglyMeasurable (transLp x (V i))).congr (ae_stationaryFace_curl W V hV x i)
  have hM := aestronglyMeasurable_weightedEdgeRestrict U F hF
  let A := fun x i=> transLp x (V i)-
    adjCurl (fun y j k=>η y • transLp y (facePotentialLp W j k)) x i
  have hA (x : Lattice) (i : Axis) : A x i =ᵐ[μ] fun ω=>F ω x i-J ω x i :=
    ae_curl_error_stationaryFace W V hV η x i
  have hI (x : Lattice) (i : Axis) : Integrable (fun ω=>(F ω x i-J ω x i)^2) μ := by
    have hh := (Lp.memLp (A x i)).integrable_norm_pow (by decide : (2:ℕ)≠0)
    apply hh.congr
    filter_upwards [hA x i] with ω hω
    rw [hω,Real.norm_eq_abs,sq_abs]
  have hbd (x : Lattice) (i : Axis) :
      (∫ ω,(F ω x i-J ω x i)^2 ∂μ)≤((1+3*C)*σ)^2 := by
    rw [← show (∫ ω, ‖A x i ω‖^2 ∂μ)=(∫ ω,(F ω x i-J ω x i)^2 ∂μ) from
      integral_congr_ae (by filter_upwards [hA x i] with ω hω; rw [hω,Real.norm_eq_abs,sq_abs])]
    rw [← Analysis.l2_norm_sq_eq_integral]
    have hh : ‖A x i‖≤(1+3*C)*σ := by
      change ‖transLp x (V i)-adjCurl (fun y j k=>η y • transLp y (facePotentialLp W j k)) x i‖≤_
      rw [norm_sub_rev]
      exact norm_stationary_cutoff_curl_error_le W V hV η ρ σ C hρ hσ hC hη hηd hVn hBn x i
    exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hh
  have h := U.integral_gradientProjection_adjCurl_le n t hn hn₀ B η ((1+3*C)*σ)
    (stationaryFace_antisymm W) hη₀ hη₁ hM (fun e _=>hI e.1 e.2) (fun e _=>hbd e.1 e.2)
  have heq := ae_weightedEdgeRestrict_eq U (fun ω x i=>V i (translate x ω)) F
    (fun x i=>(coeFn_transLp x (V i)).symm.trans (ae_stationaryFace_curl W V hV x i))
  have heq' := heq.fun_comp (fun v=>‖U.gradientProjection v‖^2)
  rw [integral_congr_ae (by simpa only [Function.comp_def] using heq')]
  exact h


local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩

/-- Estimate (bdry) for the stationary field represented on the transverse Fourier bands. -/
theorem exists_stationary_band_projection_constant :
    ∃ C : ℝ, 0≤C ∧ ∀ (U : Box 3) (n ρ : ℕ), (∀ i,U.size i=n) → 0<n → 0<ρ →
      ∀ (σ : ℝ), 0≤σ →
      ∀ (m : Axis → ∀ i : OrientedAxis dfix, TransverseLp i)
      (_hm : ∀ j i, ∀ᵐ θ ∂Analysis.torusMeasure {l : Axis // l≠i.1} (2*Real.pi),
        m j i θ≠0 → (ρ:ℝ)⁻¹≤Analysis.torusRadius θ ∧
          (ρ=1 ∨ Analysis.torusRadius θ≤2/(ρ:ℝ)))
      (_hreal : ∀ j, ∀ᵐ ω ∂μ, ((∑ i,multiplierField i (m j i)) ω).im=0)
      (V : Axis → L), (∀ j,V j=realPartLp (∑ i,multiplierField i (m j i))) →
      (∑ j,adjGradientLp j (V j))=0 → (∑ j, ‖V j‖^2)≤σ^2 →
      (∫ ω, ‖U.gradientProjection (U.weightedEdgeRestrict (fun x i=>V i (translate x ω)))‖^2 ∂μ)≤
        C*(ρ:ℝ)/(n:ℝ)*σ^2 := by
  obtain ⟨C₀,hC₀,hηd⟩ := Box.exists_cubeCutoff_difference_bounds
  let C := 72*4*(4*(1+3*C₀))^2
  refine ⟨C,by positivity,fun U n ρ hn hn₀ hρ σ hσ m hm hreal V hV hdiv hVn=>?_⟩
  have hρ₁ : (1:ℝ)≤ρ := by exact_mod_cast (Nat.one_le_iff_ne_zero.2 hρ.ne')
  have hρ₀ : (0:ℝ)<ρ := by positivity
  have hnR : (0:ℝ)<n := by positivity
  obtain ⟨W,hW,hWdiv,hWV,hB,hBd,hVd⟩ := exists_real_band_face_potential m (ρ:ℝ) σ hρ₁ hσ
    (fun j i=>(hm j i).mono fun θ hθ hmn=>by
      obtain ⟨h₁,h₂⟩ := hθ hmn
      exact ⟨h₁,h₂.imp (fun h=>by exact_mod_cast h) id⟩) hreal V hV hdiv hVn
  have hVnorm (i : Axis) : ‖V i‖≤4*σ := by
    have hh := (Finset.single_le_sum (f:=fun j=>‖V j‖^2) (fun _ _=>sq_nonneg _) (mem_univ i)).trans hVn
    linarith [(sq_le_sq₀ (norm_nonneg _) hσ).mp hh]
  have hBn (i j : Axis) : ‖facePotentialLp W i j‖≤(ρ:ℝ)*(4*σ) := by
    rw [show (ρ:ℝ)*(4*σ)=4*ρ*σ by ring]; exact hB i j
  have hη (x : Lattice) : |U.cubeCutoff ρ x-1|≤1 :=
    abs_le.2 ⟨by linarith [U.cubeCutoff_nonneg ρ x],by linarith [U.cubeCutoff_le_one ρ x]⟩
  have h := integral_gradientProjection_stationary_le U n (3*ρ) hn hn₀ W V hWV
    (U.cubeCutoff ρ) (ρ:ℝ) (4*σ) C₀ hρ₀ (by positivity) hC₀
    (U.cubeCutoff_nonzero_interior ρ hρ₁) (U.cubeCutoff_eq_one ρ hρ)
    hη (fun x j=>(hηd U ρ hρ₀ x).1 j) hVnorm hBn
  refine h.trans ?_
  have ht : ((3*ρ:ℕ):ℝ)+1≤4*(ρ:ℝ) := by push_cast; linarith
  calc
    _ ≤ 72*(4*(ρ:ℝ))/(n:ℝ)*((1+3*C₀)*(4*σ))^2 :=
      mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left ht (by norm_num)) hnR.le) (sq_nonneg _)
    _ = _ := by dsimp [C]; ring

end OrientedLines
