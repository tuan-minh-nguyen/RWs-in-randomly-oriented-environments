module

public import OrientedLines.Model.NormalizedStream
public import OrientedLines.Model.CoarseIncrement
public import OrientedLines.Model.MeanLower
public import OrientedLines.Model.StreamBoundary

/-! # Constant-field oscillation and averaged stream in the mean-energy comparison -/

@[expose] public section
open MeasureTheory ProbabilityTheory Filter Finset
open scoped ENNReal NNReal Topology RealInnerProductSpace
namespace OrientedLines.Discrete.Box
variable {d : ℕ} (U : Box d)

theorem retainedPlaquetteWeight_sum_eq (hsize : ∀ k,0<U.size k) {x : Site d} {i j : Fin d}
    (hx : x∈U.edgeSet i) (hij : i≠j) :
    U.retainedPlaquetteWeight x i j+U.retainedPlaquetteWeight (x-unit j) i j=2*U.edgeWeight x i := by
  classical
  have h := U.mem_edgeSet_iff.mp hx
  have h₀ := U.mem_vertices.mp h.1
  have h₁ := U.mem_vertices.mp h.2
  have hjbounds := h₀ j
  have hxl : U.corner i≤x i := (h₀ i).1
  have hxu : x i<U.corner i+U.size i := by
    have h := (h₁ i).2
    simp only [Pi.add_apply,unit_self] at h
    omega
  have hxf : x j<U.corner j+U.size j →
      (x,i,j)∈U.plaquettes ∨ (x,j,i)∈U.plaquettes := by
    intro hj
    have h₂ : x+unit j∈U.vertices := by
      rw [U.mem_vertices]
      intro k
      by_cases hk : k=j
      · subst k; simp only [Pi.add_apply,unit_self]; omega
      · simpa only [Pi.add_apply,unit_of_ne hk,add_zero] using h₀ k
    have h₃ : x+unit i+unit j∈U.vertices := by
      rw [U.mem_vertices]
      intro k
      by_cases hk : k=j
      · subst k; simp only [Pi.add_apply,unit_self,unit_of_ne hij.symm,add_zero]; omega
      · simpa only [Pi.add_apply,unit_of_ne hk,add_zero] using h₁ k
    rcases lt_or_gt_of_ne hij with hlt|hlt
    · exact Or.inl (U.mem_plaquettes.mpr ⟨h.1,hlt,h.2,h₂,h₃⟩)
    · exact Or.inr (U.mem_plaquettes.mpr ⟨h.1,hlt,h₂,h.2,by simpa [add_right_comm] using h₃⟩)
  have hxf' : (x,i,j)∈U.plaquettes ∨ (x,j,i)∈U.plaquettes →
      x j<U.corner j+U.size j := by
    intro hp
    have h₂ : x+unit j∈U.vertices := by
      rcases hp with hp|hp
      · exact (U.mem_plaquettes.mp hp).2.2.2.1
      · exact (U.mem_plaquettes.mp hp).2.2.1
    have hh := (U.mem_vertices.mp h₂ j).2
    simp only [Pi.add_apply,unit_self] at hh
    omega
  have hxb : U.corner j<x j →
      (x-unit j,i,j)∈U.plaquettes ∨ (x-unit j,j,i)∈U.plaquettes := by
    intro hj
    have h₂ : x-unit j∈U.vertices := by
      rw [U.mem_vertices]
      intro k
      by_cases hk : k=j
      · subst k; simp only [Pi.sub_apply,unit_self]; omega
      · simpa only [Pi.sub_apply,unit_of_ne hk,sub_zero] using h₀ k
    have h₃ : x-unit j+unit i∈U.vertices := by
      rw [U.mem_vertices]
      intro k
      by_cases hk : k=j
      · subst k; simp only [Pi.add_apply,Pi.sub_apply,unit_self,unit_of_ne hij.symm,add_zero]; omega
      · simpa only [Pi.add_apply,Pi.sub_apply,unit_of_ne hk,sub_zero] using h₁ k
    rcases lt_or_gt_of_ne hij with hlt|hlt
    · exact Or.inl (U.mem_plaquettes.mpr ⟨h₂,hlt,h₃,by simpa using h.1,by simpa [sub_add_eq_add_sub,add_right_comm] using h.2⟩)
    · exact Or.inr (U.mem_plaquettes.mpr ⟨h₂,hlt,by simpa using h.1,h₃,by simpa using h.2⟩)
  have hxb' : (x-unit j,i,j)∈U.plaquettes ∨ (x-unit j,j,i)∈U.plaquettes →
      U.corner j<x j := by
    intro hp
    have h₂ : x-unit j∈U.vertices := by
      rcases hp with hp|hp <;> exact (U.mem_plaquettes.mp hp).1
    have hh := (U.mem_vertices.mp h₂ j).1
    simp only [Pi.sub_apply,unit_self] at hh
    omega
  have hsplit : U.edgeWeight x i = U.faceWeight x j * U.plaquetteWeight x i j := by
    unfold edgeWeight plaquetteWeight
    rw [show ({i} : Finset (Fin d))ᶜ = insert j (({i, j} : Finset (Fin d))ᶜ) by
      ext l
      by_cases hl : l = j
      · subst hl; simp [Ne.symm hij]
      · simp [hl]]
    rw [Finset.prod_insert (by simp)]
  unfold retainedPlaquetteWeight
  simp only [show ((x,i,j)∈U.plaquettes ∨ (x,j,i)∈U.plaquettes) ↔ x j<U.corner j+U.size j from ⟨hxf',hxf⟩,
      show ((x-unit j,i,j)∈U.plaquettes ∨ (x-unit j,j,i)∈U.plaquettes) ↔ U.corner j<x j from ⟨hxb',hxb⟩,
      U.plaquetteWeight_sub_unit x (Or.inr rfl),hsplit]
  have hpos : U.corner j<U.corner j+U.size j := by
    have hpos' : (0:ℤ)<U.size j := by exact_mod_cast hsize j
    omega
  have hlo := (h₀ j).1
  have hhi := (h₀ j).2
  by_cases hl : x j=U.corner j
  · rw [if_pos (by omega),if_neg (by omega)]
    simp [faceWeight,hl]
  · by_cases hh : x j=U.corner j+U.size j
    · rw [if_neg (by omega),if_pos (by omega)]
      simp [faceWeight,hh]
    · rw [if_pos (by omega),if_pos (by omega)]
      simp [faceWeight,hl,hh]
      ring

theorem streamOp_constant_coeff_constField (hsize : ∀ k,0<U.size k)
    (κ : Fin d→Fin d→ℝ) (hκ : ∀ i j,κ i j= -κ j i) (p : Fin d→ℝ)
    (x : Site d) (i : Fin d) (hx : x∈U.edgeSet i) :
    U.streamOp (fun _=>κ) (constField p) x i=∑ j,κ i j*p j := by
  rw [U.streamOp_constField_eq_weighted_sum _ (fun _=>hκ)]
  apply sum_congr rfl
  intro j _
  by_cases hij : i=j
  · subst j
    have hz : κ i i=0 := by linarith [hκ i i]
    simp [hz]
  · rw [← add_mul,U.retainedPlaquetteWeight_sum_eq hsize hx hij]
    have hp := U.edgeWeight_pos x i
    field_simp

end OrientedLines.Discrete.Box

namespace OrientedLines.Discrete.Box
variable {d : ℕ} (U : Box d)

theorem edgeInner_centered_le_const (hsize : ∀ i,0<U.size i)
    (F : Site d→Fin d→ℝ) (p : Fin d→ℝ) :
    U.edgeInner (F-constField (U.edgeMean F)) (F-constField (U.edgeMean F))≤
      U.edgeInner (F-constField p) (F-constField p) := by
  simp only [edgeInner_sub_left,edgeInner_sub_right]
  rw [U.edgeInner_comm (constField (U.edgeMean F)) F,U.edgeInner_comm (constField p) F]
  have hm (v : Fin d→ℝ) (i : Fin d) : U.edgeMean (constField v) i=v i :=
    U.edgeMean_of_const hsize i (fun _=>rfl)
  simp only [U.edgeInner_constField,hm]
  have h : 0≤∑ i,(U.edgeMean F i-p i)^2 := sum_nonneg fun _ _=>sq_nonneg _
  have he : (∑ i,(U.edgeMean F i-p i)^2) =
      (∑ i,U.edgeMean F i*U.edgeMean F i)-2*(∑ i,p i*U.edgeMean F i)+(∑ i,p i*p i) := by
    simp_rw [show ∀ a b : ℝ,(a-b)^2=a*a-2*(b*a)+b*b by intro a b; ring]
    rw [sum_add_distrib,sum_sub_distrib,←mul_sum]
  rw [he] at h
  linarith

theorem edgeInner_centered_scale_le_const (hsize : ∀ i,0<U.size i)
    (F : Site d→Fin d→ℝ) (r p : Fin d→ℝ) :
    U.edgeInner (fun x i=>r i*(F x i-U.edgeMean F i)) (fun x i=>r i*(F x i-U.edgeMean F i))≤
      U.edgeInner (fun x i=>r i*(F x i-p i)) (fun x i=>r i*(F x i-p i)) := by
  have h := U.edgeInner_centered_le_const hsize (fun x i=>r i*F x i) (fun i=>r i*p i)
  have he (i : Fin d) : U.edgeMean (fun x j=>r j*F x j) i=r i*U.edgeMean F i := by
    unfold edgeMean
    rw [←mul_div_assoc,Finset.mul_sum]
    congr 1
    exact sum_congr rfl fun x _=>by ring
  convert h using 2 <;> funext x i <;> simp [constField,he] <;> ring

end OrientedLines.Discrete.Box

namespace OrientedLines.Discrete.Box
variable {d : ℕ} (U : Box d)
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem integrable_edgeInner_self_of_memLp_two
    (F : Ω→Site d→Fin d→ℝ) (hF : ∀ x i,MemLp (fun ω=>F ω x i) 2 μ) :
    Integrable (fun ω=>U.edgeInner (F ω) (F ω)) μ := by
  unfold edgeInner
  apply Integrable.div_const
  apply integrable_finsetSum
  intro e _
  exact ((hF e.1 e.2).integrable_mul (hF e.1 e.2)).const_mul _ |>.congr
    (Filter.Eventually.of_forall fun ω=>by simp only [Pi.mul_apply]; ring)

theorem memLp_edgeMean_of_memLp {r : ℝ≥0∞}
    (F : Ω→Site d→Fin d→ℝ) (hF : ∀ x i,MemLp (fun ω=>F ω x i) r μ)
    (i : Fin d) : MemLp (fun ω=>U.edgeMean (F ω) i) r μ := by
  unfold edgeMean
  have h := memLp_finsetSum (U.edgeSet i) (fun x _=>(hF x i).const_mul (U.edgeWeight x i))
  simpa only [Finset.sum_apply,div_eq_mul_inv,mul_comm _ ((U.volume:ℝ)⁻¹)] using h.const_mul ((U.volume:ℝ)⁻¹)

end OrientedLines.Discrete.Box

namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

set_option maxHeartbeats 1500000 in
/-- Oscillation energy for the constant trial fields in Lemma 4.4. The bound
depends on the normalized variances of differences from the corner, not on
the total variance of the added stream. -/
theorem integral_constant_trial_oscillation_le (U : Box 3) (hsize : ∀ i,0<U.size i)
    (m : StreamMultipliers dfix (2*Real.pi)) (s : Axis→ℝ) (hs : ∀ i,0<s i)
    (p : Axis→ℝ) (y : Site 3) {V : ℝ} (hV : 0≤V)
    (hv : ∀ f : ↥U.plaquettes,
      ‖streamLineCoeffs m f.val.1 f.val.2.1 f.val.2.2-
        streamLineCoeffs m y f.val.2.1 f.val.2.2‖^2/(s f.val.2.1*s f.val.2.2)≤V) :
    let F := fun ω=>U.streamOp (multiplierPlaquette m ω) (constField (fun i=>p i/Real.sqrt (s i)))
    let E := fun ω x i=>(Real.sqrt (s i))⁻¹*(F ω x i-U.edgeMean (F ω) i)
    (∫ ω,U.edgeInner (E ω) (E ω) ∂environmentLaw dfix)≤864*V*(∑ i,p i^2) := by
  dsimp only
  let μ := environmentLaw dfix
  let hU := U.volume_pos_iff.mpr hsize
  let κ := multiplierPlaquette m
  let a := fun x i j=>streamLineCoeffs m x i j-streamLineCoeffs m y i j
  let C := fun i=>p i/Real.sqrt (s i)
  let F := fun ω=>U.streamOp (κ ω) (constField C)
  let G := fun ω=>U.streamOp (fun x i j=>κ ω x i j-κ ω y i j) (constField C)
  let r := fun i=>(Real.sqrt (s i))⁻¹
  let E := fun ω x i=>r i*(F ω x i-U.edgeMean (F ω) i)
  let G' := fun ω x i=>r i*G ω x i
  have hF (x : Site 3) (i : Axis) : MemLp (fun ω=>F ω x i) 2 μ :=
    U.memLp_streamOp (memLp_multiplierPlaquette m) (constField C) x i
  have hG (x : Site 3) (i : Axis) : MemLp (fun ω=>G ω x i) 2 μ :=
    U.memLp_streamOp (fun z j k=>(memLp_multiplierPlaquette m z j k).sub (memLp_multiplierPlaquette m y j k))
      (constField C) x i
  have hE (x : Site 3) (i : Axis) : MemLp (fun ω=>E ω x i) 2 μ :=
    ((hF x i).sub (U.memLp_edgeMean_of_memLp F hF i)).const_mul _
  have hG' (x : Site 3) (i : Axis) : MemLp (fun ω=>G' ω x i) 2 μ :=
    (hG x i).const_mul _
  have hpoint (ω : Environment dfix) : U.edgeInner (E ω) (E ω)≤U.edgeInner (G' ω) (G' ω) := by
    let J := fun i=>∑ j,κ ω y i j*C j
    have h := U.edgeInner_centered_scale_le_const hsize (F ω) r J
    have he (e : Site 3×Axis) (he : e∈U.edges) :
        r e.2*(F ω e.1 e.2-J e.2)=G' ω e.1 e.2 := by
      have hx : e.1∈U.edgeSet e.2 := U.mem_edgeSet_iff.mpr (U.mem_edges.mp he)
      have hk : κ ω = (fun x i j=>κ ω x i j-κ ω y i j)+(fun _=>κ ω y) := by
        funext x i j
        simp only [Pi.add_apply]
        ring
      have hsplit := U.streamOp_add_coeff (fun x i j=>κ ω x i j-κ ω y i j) (fun _=>κ ω y) (constField C)
      have hconst := U.streamOp_constant_coeff_constField hsize (κ ω y) (multiplierPlaquette_antisymm m ω y) C e.1 e.2 hx
      change r e.2*(U.streamOp (κ ω) (constField C) e.1 e.2-J e.2)=_
      rw [hk,hsplit]
      simp only [Pi.add_apply,hconst,J,G',G]
      ring
    rw [U.edgeInner_congr_left (F:=fun x i=>r i*(F ω x i-J i)) he,U.edgeInner_congr_right (G:=fun x i=>r i*(F ω x i-J i)) he] at h
    exact h
  have h₁ := integral_mono (U.integrable_edgeInner_self_of_memLp_two E hE)
    (U.integrable_edgeInner_self_of_memLp_two G' hG') hpoint
  refine h₁.trans ?_
  have hh := U.integral_normalized_stream_le hU s hs a (fun _=>C) (fun _ _=>0) hV hv
  dsimp only at hh
  let k' := fun ω x i j=>lineField dfix (a x i j) ω
  have hk (x : Site 3) (i j : Axis) : ∀ᵐ ω ∂μ,k' ω x i j=κ ω x i j-κ ω y i j := by
    dsimp [k',a]
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (lineField dfix (streamLineCoeffs m x i j)) (lineField dfix (streamLineCoeffs m y i j)),
      ae_lineField_streamLineCoeffs m x i j,ae_lineField_streamLineCoeffs m y i j] with ω h₁ h₂ h₃
    rw [h₁,Pi.sub_apply,h₂,h₃]
    rfl
  have hk' : ∀ᵐ ω ∂μ,∀ x i j,k' ω x i j=κ ω x i j-κ ω y i j :=
    ae_all_iff.mpr fun x=>ae_all_iff.mpr fun i=>ae_all_iff.mpr fun j=>hk x i j
  have hz : ∀ᵐ ω ∂μ,(lineField dfix (0:lp (fun _ : LineIndex dfix=>ℝ) 2)) ω=0 := by
    rw [map_zero]
    exact Lp.coeFn_zero ℝ 2 μ
  have hl : (∫ ω,U.edgeInner (fun x i=>r i*U.streamOp (k' ω) (fun _ j=>C j+lineField dfix 0 ω) x i)
      (fun x i=>r i*U.streamOp (k' ω) (fun _ j=>C j+lineField dfix 0 ω) x i) ∂μ)=
      ∫ ω,U.edgeInner (G' ω) (G' ω) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hk',hz] with ω hω hz'
    have he : k' ω=fun x i j=>κ ω x i j-κ ω y i j := by funext x i j; exact hω x i j
    rw [he,hz']
    simp only [add_zero,G',G]
    rfl
  have hr : (∫ ω,U.edgeInner (fun x i=>Real.sqrt (s i)*(C i+lineField dfix 0 ω))
      (fun x i=>Real.sqrt (s i)*(C i+lineField dfix 0 ω)) ∂μ)=∑ i,p i^2 := by
    have he : (fun _ : Site 3=>fun i=>Real.sqrt (s i)*C i)=constField p := by
      funext x i
      dsimp [C,constField]
      field_simp [ne_of_gt (Real.sqrt_pos.2 (hs i))]
    calc
      _ = ∫ _ω : Environment dfix,U.edgeInner (constField p) (constField p) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hz] with ω hω
        simp only [hω,add_zero,he]
      _ = _ := by rw [integral_const,probReal_univ,one_smul,U.edgeInner_constField_self hsize]
  change (∫ ω,U.edgeInner (fun x i=>r i*U.streamOp (k' ω) (fun _ j=>C j+lineField dfix 0 ω) x i)
      (fun x i=>r i*U.streamOp (k' ω) (fun _ j=>C j+lineField dfix 0 ω) x i) ∂μ)≤_ at hh
  rw [hl,hr] at hh
  norm_num at hh ⊢
  exact hh

end OrientedLines

namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

set_option maxHeartbeats 1200000 in
/-- The constant-field contribution to (oscerr) at k=1 for actual dyadic cutoffs.
Here V is the normalized variance bound of each added band. -/
theorem integral_dyadic_constant_trial_oscillation_le
    (U : Box 3) (N n : ℕ) (hsize : ∀ i,U.size i=2^N)
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    (hσ : ∀ i j,0<σ i j) (s : Axis→ℝ) (hs : ∀ i,0<s i)
    {ν S V : ℝ} (hν : 0<ν) (hS : ∀ i,s i≤S)
    (hV : 0≤V)
    (hvar : ∀ b∈range n,∀ i j,‖streamLineCoeffs (dyadicStreamBand σ hσ (N+b+1)) 0 i j‖^2/(s i*s j)≤V)
    (p : Axis→ℝ) :
    let m := dyadicStreamCutoff σ hσ (N+n)-dyadicStreamCutoff σ hσ N
    let F := fun ω=>U.streamOp (multiplierPlaquette m ω) (constField (fun i=>p i/Real.sqrt (s i)))
    let E := fun ω x i=>Real.sqrt ν⁻¹*(F ω x i-U.edgeMean (F ω) i)
    (∫ ω,U.edgeInner (E ω) (E ω) ∂environmentLaw dfix)≤10368*V*(S/ν)*(∑ i,p i^2) := by
  dsimp only
  let μ := environmentLaw dfix
  let m := dyadicStreamCutoff σ hσ (N+n)-dyadicStreamCutoff σ hσ N
  let F := fun ω=>U.streamOp (multiplierPlaquette m ω) (constField (fun i=>p i/Real.sqrt (s i)))
  let E := fun ω x i=>Real.sqrt ν⁻¹*(F ω x i-U.edgeMean (F ω) i)
  let E' := fun ω x i=>(Real.sqrt (s i))⁻¹*(F ω x i-U.edgeMean (F ω) i)
  have hsize' (i : Axis) : 0<U.size i := by rw [hsize]; positivity
  have hvar' (f : ↥U.plaquettes) :
      ‖streamLineCoeffs m f.val.1 f.val.2.1 f.val.2.2-
        streamLineCoeffs m U.corner f.val.2.1 f.val.2.2‖^2/(s f.val.2.1*s f.val.2.2)≤12*V := by
    apply norm_sq_streamLineCoeffs_dyadic_corner_increment_le σ hσ N n _ _ _ _ _ s hs hV (fun b hb=>hvar b hb _ _)
    intro k
    have hh := U.mem_vertices.mp (U.mem_plaquettes.mp f.property).1 k
    rw [hsize] at hh
    rw [abs_of_nonneg (sub_nonneg.mpr hh.1)]
    exact (sub_le_iff_le_add).mpr (by simpa [add_comm] using hh.2)
  have hh := integral_constant_trial_oscillation_le U hsize' m s hs p U.corner (by positivity : 0≤12*V) hvar'
  dsimp only at hh
  have hF (x : Site 3) (i : Axis) : MemLp (fun ω=>F ω x i) 2 μ :=
    U.memLp_streamOp (memLp_multiplierPlaquette m) _ x i
  have hE (x : Site 3) (i : Axis) : MemLp (fun ω=>E ω x i) 2 μ :=
    ((hF x i).sub (U.memLp_edgeMean_of_memLp F hF i)).const_mul _
  have hE' (x : Site 3) (i : Axis) : MemLp (fun ω=>E' ω x i) 2 μ :=
    ((hF x i).sub (U.memLp_edgeMean_of_memLp F hF i)).const_mul _
  have hpoint (ω : Environment dfix) : U.edgeInner (E ω) (E ω)≤(S/ν)*U.edgeInner (E' ω) (E' ω) := by
    unfold Box.edgeInner
    rw [←mul_div_assoc,Finset.mul_sum]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
    apply sum_le_sum
    intro e _
    let c := F ω e.1 e.2-U.edgeMean (F ω) e.2
    have h₀ : (Real.sqrt ν⁻¹*c)^2≤(S/ν)*((Real.sqrt (s e.2))⁻¹*c)^2 := by
      rw [mul_pow,Real.sq_sqrt (by positivity),mul_pow,inv_pow,Real.sq_sqrt (hs e.2).le]
      have hb : ν⁻¹≤S/ν*(s e.2)⁻¹ := by
        rw [div_mul_eq_mul_div,inv_eq_one_div,div_le_div_iff_of_pos_right hν]
        rw [←div_eq_mul_inv]
        exact (one_le_div₀ (hs e.2)).mpr (hS e.2)
      nlinarith [mul_le_mul_of_nonneg_right hb (sq_nonneg c)]
    have := mul_le_mul_of_nonneg_left h₀ (U.edgeWeight_pos e.1 e.2).le
    change U.edgeWeight e.1 e.2*(Real.sqrt ν⁻¹*c)*(Real.sqrt ν⁻¹*c) ≤
      S/ν*(U.edgeWeight e.1 e.2*((Real.sqrt (s e.2))⁻¹*c)*((Real.sqrt (s e.2))⁻¹*c))
    nlinarith
  have h := integral_mono (U.integrable_edgeInner_self_of_memLp_two E hE)
    ((U.integrable_edgeInner_self_of_memLp_two E' hE').const_mul (S/ν)) hpoint
  rw [integral_const_mul] at h
  refine h.trans ?_
  have hpos : 0≤S/ν := div_nonneg ((hs 0).le.trans (hS 0)) hν.le
  calc
    _ ≤ (S/ν)*(864*(12*V)*(∑ i,p i^2)) := mul_le_mul_of_nonneg_left hh hpos
    _ = _ := by ring

end OrientedLines

namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

/-- The added dyadic bands have exactly additive variances. -/
theorem norm_sq_streamLineCoeffs_dyadic_cutoff_sub_eq_sum
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    (hσ : ∀ i j,0<σ i j) (N n : ℕ) (x : Site 3) (i j : Axis) :
    ‖streamLineCoeffs (dyadicStreamCutoff σ hσ (N+n)-dyadicStreamCutoff σ hσ N) x i j‖^2=
      ∑ b∈range n,‖streamLineCoeffs (dyadicStreamBand σ hσ (N+b+1)) x i j‖^2 := by
  have hR : (2:ℝ)⁻¹^(N+n)≤(2:ℝ)⁻¹^N := by
    rw [pow_add]
    have h : (2:ℝ)⁻¹^n≤1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith [mul_nonneg (show 0≤(2:ℝ)⁻¹^N by positivity) (sub_nonneg.mpr h)]
  have hr : 0<(2:ℝ)⁻¹^(N+n) := by positivity
  let m := lineCutoffMultipliers σ hσ (hr.trans_le hR)
  let a := lineAnnulusMultipliers σ hσ hr ((2:ℝ)⁻¹^N)
  have hdec : dyadicStreamCutoff σ hσ (N+n)=m+a :=
    lineCutoffMultipliers_eq_add_annulus σ hσ hr hR
  have hsub : dyadicStreamCutoff σ hσ (N+n)-dyadicStreamCutoff σ hσ N=a := by
    rw [hdec]
    change m+a-m=a
    abel
  have horth := inner_cutoff_annulus_stream_eq_zero σ hσ hr hR x i j
  have hn := norm_add_sq_eq_norm_sq_add_norm_sq_real horth
  simp only [←pow_two] at hn
  change ‖streamLineCoeffs m x i j+streamLineCoeffs a x i j‖^2=‖streamLineCoeffs m x i j‖^2+‖streamLineCoeffs a x i j‖^2 at hn
  have hN := norm_sq_streamLineCoeffs_dyadic_sum σ hσ N x i j
  have hL := norm_sq_streamLineCoeffs_dyadic_sum σ hσ (N+n) x i j
  change ‖streamLineCoeffs (dyadicStreamCutoff σ hσ N) x i j‖^2 = _ at hN
  change ‖streamLineCoeffs (dyadicStreamCutoff σ hσ (N+n)) x i j‖^2 = _ at hL
  rw [hdec,streamLineCoeffs_add] at hL
  rw [Finset.sum_range_add] at hL
  change ‖streamLineCoeffs m x i j‖^2 = _ at hN
  rw [hsub]
  simp only [dyadicStreamBand]
  linarith

end OrientedLines

namespace OrientedLines.Discrete.Box
variable {d : ℕ} (U : Box d)

theorem sum_sq_edgeMean_le (hsize : ∀ i,0<U.size i)
    (F : Site d→Fin d→ℝ) : ∑ i,(U.edgeMean F i)^2≤U.edgeInner F F := by
  have h := U.edgeInner_self_nonneg (F-constField (U.edgeMean F))
  rw [U.edgeInner_sub_left,U.edgeInner_sub_right,U.edgeInner_sub_right,
    U.edgeInner_comm (constField (U.edgeMean F)) F] at h
  have hm (i : Fin d) : U.edgeMean (constField (U.edgeMean F)) i=U.edgeMean F i :=
    U.edgeMean_of_const hsize i (fun _=>rfl)
  simp only [U.edgeInner_constField,hm] at h
  simpa only [pow_two] using (show (∑ i,U.edgeMean F i*U.edgeMean F i)≤U.edgeInner F F by linarith)

end OrientedLines.Discrete.Box

namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

theorem integral_multiplierPlaquette_eq_zero (m : StreamMultipliers dfix (2*Real.pi)) (x : Site 3) (i j : Axis) :
    ∫ ω,multiplierPlaquette m ω x i j ∂environmentLaw dfix=0 := by
  rw [←integral_lineField_eq_zero (streamLineCoeffs m x i j)]
  exact integral_congr_ae (ae_lineField_streamLineCoeffs m x i j).symm

theorem integral_streamOp_multiplierPlaquette_constField_eq_zero
    (U : Box 3) (m : StreamMultipliers dfix (2*Real.pi)) (p : Axis→ℝ) (x : Site 3) (i : Axis) :
    ∫ ω,U.streamOp (multiplierPlaquette m ω) (constField p) x i ∂environmentLaw dfix=0 := by
  simp_rw [U.streamOp_constField_eq_weighted_sum _ (multiplierPlaquette_antisymm m _) p x i]
  have hI (x : Site 3) (i j : Axis) := (memLp_multiplierPlaquette m x i j).integrable (by norm_num)
  simp_rw [div_eq_mul_inv,add_mul]
  rw [integral_finsetSum]
  · simp_rw [integral_add ((((hI x i _).const_mul _).mul_const _).mul_const _)
      ((((hI (x-unit _) i _).const_mul _).mul_const _).mul_const _),
      integral_mul_const,integral_const_mul,integral_multiplierPlaquette_eq_zero,mul_zero,zero_mul,add_zero]
    simp
  · intro j _
    exact ((((hI x i j).const_mul _).mul_const _).mul_const _).add
      ((((hI (x-unit j) i j).const_mul _).mul_const _).mul_const _)

theorem integral_edgeMean_streamOp_multiplierPlaquette_constField_eq_zero
    (U : Box 3) (m : StreamMultipliers dfix (2*Real.pi)) (p : Axis→ℝ) (i : Axis) :
    ∫ ω,U.edgeMean (U.streamOp (multiplierPlaquette m ω) (constField p)) i ∂environmentLaw dfix=0 := by
  unfold Box.edgeMean
  rw [integral_div,integral_finsetSum]
  · simp_rw [integral_const_mul,integral_streamOp_multiplierPlaquette_constField_eq_zero,mul_zero,sum_const_zero,zero_div]
  · intro x _
    exact ((U.memLp_streamOp (memLp_multiplierPlaquette m) (constField p) x i).integrable (by norm_num)).const_mul _

set_option maxHeartbeats 1500000 in
/-- The second moment of the normalized averaged coarse stream acting on a
constant vector. This is the H_Q p term in the constant-field trial. -/
theorem integral_normalized_stream_mean_sq_le
    (U : Box 3) (hsize : ∀ i,0<U.size i) (m : StreamMultipliers dfix (2*Real.pi))
    (s : Axis→ℝ) (hs : ∀ i,0<s i) (p : Axis→ℝ) {V : ℝ} (hV : 0≤V)
    (hv : ∀ i j,‖streamLineCoeffs m 0 i j‖^2/(s i*s j)≤V) :
    let F := fun ω=>U.streamOp (multiplierPlaquette m ω) (constField (fun i=>p i/Real.sqrt (s i)))
    let H := fun ω i=>(Real.sqrt (s i))⁻¹*U.edgeMean (F ω) i
    (∫ ω,∑ i,(H ω i)^2 ∂environmentLaw dfix)≤864*V*(∑ i,p i^2) := by
  dsimp only
  let μ := environmentLaw dfix
  let C := fun i=>p i/Real.sqrt (s i)
  let F := fun ω=>U.streamOp (multiplierPlaquette m ω) (constField C)
  let H := fun ω i=>(Real.sqrt (s i))⁻¹*U.edgeMean (F ω) i
  let G := fun ω x i=>(Real.sqrt (s i))⁻¹*F ω x i
  have hF (x : Site 3) (i : Axis) : MemLp (fun ω=>F ω x i) 2 μ :=
    U.memLp_streamOp (memLp_multiplierPlaquette m) _ x i
  have hH (i : Axis) : MemLp (fun ω=>H ω i) 2 μ := (U.memLp_edgeMean_of_memLp F hF i).const_mul _
  have hG (x : Site 3) (i : Axis) : MemLp (fun ω=>G ω x i) 2 μ := (hF x i).const_mul _
  have he (ω : Environment dfix) (i : Axis) : H ω i=U.edgeMean (G ω) i := by
    dsimp [H,G]
    unfold Box.edgeMean
    rw [←mul_div_assoc,mul_sum]
    congr 1
    exact sum_congr rfl fun x _=>by ring
  have hI : Integrable (fun ω=>∑ i,(H ω i)^2) μ :=
    integrable_finsetSum _ (fun i _=>by rw [show (fun ω=>(H ω i)^2)=(fun ω=>H ω i)*(fun ω=>H ω i) by funext ω; simp [pow_two]]; exact (hH i).integrable_mul (hH i))
  have h := integral_mono hI (U.integrable_edgeInner_self_of_memLp_two G hG)
    (fun ω=>by simp only [he]; exact U.sum_sq_edgeMean_le hsize (G ω))
  refine h.trans ?_
  let a := fun x i j=>streamLineCoeffs m x i j
  have ha (f : ↥U.plaquettes) : ‖a f.val.1 f.val.2.1 f.val.2.2‖^2/(s f.val.2.1*s f.val.2.2)≤V := by
    dsimp [a]
    rw [norm_sq_streamLineCoeffs_eq,←norm_sq_streamLineCoeffs_eq m 0]
    exact hv _ _
  have h' := U.integral_normalized_stream_le (U.volume_pos_iff.mpr hsize) s hs a (fun _=>C) (fun _ _=>0) hV ha
  dsimp only at h'
  let k' := fun ω x i j=>lineField dfix (a x i j) ω
  have hk : ∀ᵐ ω ∂μ,∀ x i j,k' ω x i j=multiplierPlaquette m ω x i j :=
    ae_all_iff.mpr fun x=>ae_all_iff.mpr fun i=>ae_all_iff.mpr fun j=>ae_lineField_streamLineCoeffs m x i j
  have hz : ∀ᵐ ω ∂μ,(lineField dfix (0:lp (fun _ : LineIndex dfix=>ℝ) 2)) ω=0 := by
    rw [map_zero]
    exact Lp.coeFn_zero ℝ 2 μ
  have hl : (∫ ω,U.edgeInner (fun x i=>(Real.sqrt (s i))⁻¹*U.streamOp (k' ω) (fun _ j=>C j+lineField dfix 0 ω) x i)
      (fun x i=>(Real.sqrt (s i))⁻¹*U.streamOp (k' ω) (fun _ j=>C j+lineField dfix 0 ω) x i) ∂μ)=
      ∫ ω,U.edgeInner (G ω) (G ω) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hk,hz] with ω hω hz'
    have he' : k' ω=multiplierPlaquette m ω := by funext x i j; exact hω x i j
    rw [he',hz']
    simp only [add_zero,G,F]
    rfl
  have hr : (∫ ω,U.edgeInner (fun x i=>Real.sqrt (s i)*(C i+lineField dfix 0 ω))
      (fun x i=>Real.sqrt (s i)*(C i+lineField dfix 0 ω)) ∂μ)=∑ i,p i^2 := by
    have he' : (fun _ : Site 3=>fun i=>Real.sqrt (s i)*C i)=constField p := by
      funext x i
      dsimp [C,constField]
      field_simp [ne_of_gt (Real.sqrt_pos.2 (hs i))]
    calc
      _ = ∫ _ω : Environment dfix,U.edgeInner (constField p) (constField p) ∂μ := by
        apply integral_congr_ae
        filter_upwards [hz] with ω hω
        simp only [hω,add_zero,he']
      _ = _ := by rw [integral_const,probReal_univ,one_smul,U.edgeInner_constField_self hsize]
  change (∫ ω,U.edgeInner (fun x i=>(Real.sqrt (s i))⁻¹*U.streamOp (k' ω) (fun _ j=>C j+lineField dfix 0 ω) x i)
      (fun x i=>(Real.sqrt (s i))⁻¹*U.streamOp (k' ω) (fun _ j=>C j+lineField dfix 0 ω) x i) ∂μ)≤_ at h'
  rw [hl,hr] at h'
  norm_num at h' ⊢
  exact h'

end OrientedLines

namespace OrientedLines
open Analysis Discrete
variable {dfix : ℕ}
local instance : Fact (0<2*Real.pi) := ⟨by positivity⟩

/-- For the actual added dyadic bands, the normalized mean stream has variance
at most a constant times the number of bands times their normalized variance. -/
theorem integral_dyadic_normalized_stream_mean_sq_le
    (U : Box 3) (hsize : ∀ i,0<U.size i) (N n : ℕ)
    (σ : ∀ i : OrientedAxis dfix,{j : Axis // j≠i.1}→ℝ)
    (hσ : ∀ i j,0<σ i j) (s : Axis→ℝ) (hs : ∀ i,0<s i)
    (p : Axis→ℝ) {V : ℝ} (hV : 0≤V)
    (hvar : ∀ b∈range n,∀ i j,‖streamLineCoeffs (dyadicStreamBand σ hσ (N+b+1)) 0 i j‖^2/(s i*s j)≤V) :
    let m := dyadicStreamCutoff σ hσ (N+n)-dyadicStreamCutoff σ hσ N
    let F := fun ω=>U.streamOp (multiplierPlaquette m ω) (constField (fun i=>p i/Real.sqrt (s i)))
    let H := fun ω i=>(Real.sqrt (s i))⁻¹*U.edgeMean (F ω) i
    (∫ ω,∑ i,(H ω i)^2 ∂environmentLaw dfix)≤864*n*V*(∑ i,p i^2) := by
  dsimp only
  let m := dyadicStreamCutoff σ hσ (N+n)-dyadicStreamCutoff σ hσ N
  have hv (i j : Axis) : ‖streamLineCoeffs m 0 i j‖^2/(s i*s j)≤n*V := by
    rw [norm_sq_streamLineCoeffs_dyadic_cutoff_sub_eq_sum,Finset.sum_div]
    calc
      _ ≤ ∑ b∈range n,V := sum_le_sum fun b hb=>hvar b hb i j
      _ = _ := by simp
  have h := integral_normalized_stream_mean_sq_le U hsize m s hs p (by positivity : 0≤n*V) hv
  convert h using 1 <;> ring

end OrientedLines
