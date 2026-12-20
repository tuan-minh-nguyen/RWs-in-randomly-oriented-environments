module

public import OrientedLines.Analysis.AffineStreamEnergy
public import OrientedLines.Analysis.OperatorTruncation
public import OrientedLines.Analysis.QuadraticPerturbation
public import Mathlib.Analysis.InnerProductSpace.Spectrum

/-! # Quadratic response by orthogonal diagonalization and affine minimum perturbation -/

@[expose] public section

namespace OrientedLines.Analysis
open ContinuousLinearMap RealInnerProductSpace Finset
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]

noncomputable def orthonormalDiagonal {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ H) (d : ι → ℝ) : H →L[ℝ] H :=
  (e.toBasis.constr ℝ (fun i => d i • e i)).toContinuousLinearMap

theorem orthonormalDiagonal_apply_basis {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ H) (d : ι → ℝ) (i : ι) :
    orthonormalDiagonal e d (e i)=d i • e i := by
  change (e.toBasis.constr ℝ (fun j => d j • e j)) (e.toBasis i)=_
  classical
  simp [OrthonormalBasis.repr_self,Pi.single_apply]

theorem orthonormalDiagonal_apply {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ H) (d : ι → ℝ) (x : H) :
    orthonormalDiagonal e d x=∑ i,(e.repr x i*d i) • e i := by
  conv_lhs => rw [← e.sum_repr x]
  simp only [map_sum,map_smul,orthonormalDiagonal_apply_basis,smul_smul]

omit [CompleteSpace H] [FiniteDimensional ℝ H] in
theorem continuousLinearMap_eq_of_orthonormalBasis {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ H) {A C : H →L[ℝ] H} (h : ∀ i,A (e i)=C (e i)) : A=C := by
  ext x
  rw [← e.sum_repr x]
  simp only [map_sum,map_smul,h]

theorem orthonormalDiagonal_mul {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ H) (d c : ι → ℝ) :
    orthonormalDiagonal e d * orthonormalDiagonal e c = orthonormalDiagonal e (fun i => d i*c i) := by
  apply continuousLinearMap_eq_of_orthonormalBasis e
  intro i
  change orthonormalDiagonal e d (orthonormalDiagonal e c (e i)) = orthonormalDiagonal e _ (e i)
  simp [orthonormalDiagonal_apply_basis,smul_smul,mul_comm]

theorem orthonormalDiagonal_one {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ H) : orthonormalDiagonal e (fun _ => 1)=1 := by
  apply continuousLinearMap_eq_of_orthonormalBasis e
  intro i
  simp [orthonormalDiagonal_apply_basis]

theorem orthonormalDiagonal_symmetric {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ H) (d : ι → ℝ) (x y : H) :
    ⟪orthonormalDiagonal e d x,y⟫=⟪x,orthonormalDiagonal e d y⟫ := by
  rw [orthonormalDiagonal_apply,orthonormalDiagonal_apply,sum_inner,inner_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [real_inner_smul_left,real_inner_smul_right,e.repr_apply_apply,e.repr_apply_apply,real_inner_comm x (e i)]
  ring

theorem norm_orthonormalDiagonal_le {ι : Type*} [Fintype ι]
    (e : OrthonormalBasis ι ℝ H) (d : ι → ℝ) (M : ℝ) (hM : 0≤M)
    (hd : ∀ i,|d i|≤M) : ‖orthonormalDiagonal e d‖≤M := by
  apply ContinuousLinearMap.opNorm_le_bound _ hM
  intro x
  have h (i : ι) : e.repr (orthonormalDiagonal e d x) i = e.repr x i * d i := by
    rw [orthonormalDiagonal_apply,map_sum]
    classical
    simp [OrthonormalBasis.repr_self,Finset.sum_apply,smul_eq_mul,Pi.single_apply]
  have h₁ : ‖orthonormalDiagonal e d x‖^2=∑ i,(e.repr x i*d i)^2 := by
    rw [← e.repr.norm_map,EuclideanSpace.norm_sq_eq]
    simp [h,Real.norm_eq_abs,mul_pow,sq_abs]
  have h₂ : ‖x‖^2=∑ i,(e.repr x i)^2 := by
    rw [← e.repr.norm_map,EuclideanSpace.norm_sq_eq]
    simp [Real.norm_eq_abs,sq_abs]
  have hh : ‖orthonormalDiagonal e d x‖^2≤(M*‖x‖)^2 := calc
    _ = _ := h₁
    _ ≤ ∑ i,(e.repr x i)^2*M^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (by simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hd i) 2) (sq_nonneg _)
    _ = _ := by rw [← Finset.sum_mul,← h₂,mul_pow,mul_comm]
  nlinarith [norm_nonneg (orthonormalDiagonal e d x),mul_nonneg hM (norm_nonneg x)]

/-- The positive square root and its bounded inverse for the response perturbation. -/
theorem exists_quadratic_response_conjugation (B : H →L[ℝ] H) (hB : ‖B‖≤1)
    (hsym : ∀ x y,⟪B x,y⟫=⟪x,B y⟫) (t : ℝ) (ht : |t|≤1/4) :
    ∃ C D : H →L[ℝ] H, C*D=1 ∧ D*C=1 ∧ ‖C‖≤2 ∧ ‖D‖≤2 ∧
      (∀ x y,⟪C x,C y⟫=⟪x,(1+t • B) y⟫) := by
  classical
  have hT : B.toLinearMap.IsSymmetric := hsym
  let e := hT.eigenvectorBasis (n:=Module.finrank ℝ H) rfl
  let a := hT.eigenvalues (n:=Module.finrank ℝ H) rfl
  have ha (i : Fin (Module.finrank ℝ H)) : |a i|≤1 := by
    have h := B.le_opNorm (e i)
    change ‖B (e i)‖≤‖B‖*‖e i‖ at h
    rw [show B (e i)=a i • e i from hT.apply_eigenvectorBasis rfl i,norm_smul,e.orthonormal.norm_eq_one i,Real.norm_eq_abs,mul_one,mul_one] at h
    exact h.trans hB
  have hb (i : Fin (Module.finrank ℝ H)) : |t*a i|≤1/4 := by
    rw [abs_mul]
    exact (mul_le_mul ht (ha i) (abs_nonneg _) (by norm_num)).trans_eq (by ring)
  have hpos (i : Fin (Module.finrank ℝ H)) : 1/4≤1+t*a i := by linarith [neg_le_of_abs_le (hb i)]
  let r := fun i => Real.sqrt (1+t*a i)
  let C := orthonormalDiagonal e r
  let D := orthonormalDiagonal e (fun i => (r i)⁻¹)
  have hr (i : Fin (Module.finrank ℝ H)) : 0<r i := Real.sqrt_pos.2 (by linarith [hpos i])
  have hr₂ (i : Fin (Module.finrank ℝ H)) : r i≤2 := by
    have h := Real.sq_sqrt (show 0≤1+t*a i by linarith [hpos i])
    change (Real.sqrt (1+t*a i))^2=_ at h
    have hh := le_of_abs_le (hb i)
    dsimp [r]
    nlinarith [Real.sqrt_nonneg (1+t*a i)]
  have hri (i : Fin (Module.finrank ℝ H)) : (r i)⁻¹≤2 := by
    rw [inv_le_comm₀ (hr i) (by norm_num)]
    have h := Real.sq_sqrt (show 0≤1+t*a i by linarith [hpos i])
    dsimp [r]
    nlinarith [Real.sqrt_nonneg (1+t*a i),hpos i]
  have hCD : C*D=1 := by
    dsimp [C,D]
    rw [orthonormalDiagonal_mul]
    rw [show (fun i => r i*(r i)⁻¹)=(fun _ => 1) by funext i; exact mul_inv_cancel₀ (hr i).ne',
      orthonormalDiagonal_one]
  have hDC : D*C=1 := by
    dsimp [C,D]
    rw [orthonormalDiagonal_mul]
    rw [show (fun i => (r i)⁻¹*r i)=(fun _ => 1) by funext i; exact inv_mul_cancel₀ (hr i).ne',
      orthonormalDiagonal_one]
  have hCsq : C*C=1+t • B := by
    dsimp [C]
    rw [orthonormalDiagonal_mul]
    apply continuousLinearMap_eq_of_orthonormalBasis e
    intro i
    change orthonormalDiagonal e (fun i => r i*r i) (e i) = (1+t • B) (e i)
    rw [orthonormalDiagonal_apply_basis,show r i*r i=1+t*a i by
      rw [← pow_two]; exact Real.sq_sqrt (by linarith [hpos i])]
    simp only [add_apply,smul_apply,show B (e i)=a i • e i from hT.apply_eigenvectorBasis rfl i,
      smul_smul,add_smul,one_smul]
    rfl
  refine ⟨C,D,hCD,hDC,norm_orthonormalDiagonal_le e r 2 (by norm_num)
    (fun i => by simpa only [abs_of_pos (hr i)] using hr₂ i), norm_orthonormalDiagonal_le e _ 2 (by norm_num)
    (fun i => by simpa only [abs_of_nonneg (inv_nonneg.mpr (hr i).le)] using hri i),?_⟩
  intro x y
  rw [orthonormalDiagonal_symmetric e r x (C y)]
  change ⟪x,(C*C) y⟫=_
  rw [hCsq]

omit [CompleteSpace H] [FiniteDimensional ℝ H] in
theorem conjugate_mul_apply (C D T : H →L[ℝ] H) (hDC : D*C=1) (z : H) :
    (C*T*D) (C z)=C (T z) := by
  have he := congrArg (fun f : H →L[ℝ] H => f z) hDC
  change D (C z)=z at he
  change C (T (D (C z)))=C (T z)
  rw [he]

theorem transformedMinimizer_conjugate_response (V : Submodule ℝ H) (x : H)
    (T B C D : H →L[ℝ] H) (hB : ‖B‖≤1) (hsym : ∀ x y,⟪B x,y⟫=⟪x,B y⟫)
    (t : ℝ) (ht : |t|≤1/4)
    (hCD : C*D=1) (hDC : D*C=1) (hCn : ‖C‖≤2)
    (hmetric : ∀ x y,⟪C x,C y⟫=⟪x,(1+t • B) y⟫) :
    let Y := transformedMinimizer V x T
    let Z := transformedMinimizer (V.map C.toLinearMap) (C x) (C*T*D)
    ‖Z‖^2≤4*‖Y‖^2 ∧
    |‖Z‖^2-‖Y‖^2-t*⟪Y,B Y⟫|≤2*t^2*‖Y‖^2 := by
  dsimp only
  let Y := transformedMinimizer V x T
  let W := transformedVariation V T
  let V' := V.map C.toLinearMap
  let T' := C*T*D
  let Z := transformedMinimizer V' (C x) T'
  let Yt := D Z
  have hCZ : C Yt=Z := congrArg (fun f : H →L[ℝ] H => f Z) hCD
  obtain ⟨v,hv⟩ := transformedMinimizer_mem_affine V x T
  obtain ⟨vt,hvt⟩ := transformedMinimizer_mem_affine V' (C x) T'
  obtain ⟨u,hu,hu'⟩ := vt.property
  have huT : Z=C (T (x+u)) := by
    change Z=T' (C x+vt) at hvt
    rw [hvt,← hu']
    change T' (C x+C u)=_
    rw [← map_add,conjugate_mul_apply C D T hDC]
  have hYt : Yt=T (x+u) := by
    change D Z=_
    rw [huT]
    exact congrArg (fun f : H →L[ℝ] H => f (T (x+u))) hDC
  have hdiff : Yt-Y∈W := by
    change Y=T (x+v) at hv
    rw [hYt,hv,← map_sub,show x+u-(x+ (v:H))=u-v by abel]
    exact ⟨u-v,V.sub_mem hu v.property,rfl⟩
  have hY : ∀ w∈W,⟪Y,w⟫=0 := fun w hw => transformedMinimizer_orthogonal V x T ⟨w,hw⟩
  have hYtorth : ∀ w∈W,⟪Yt+t • B Yt,w⟫=0 := by
    intro w hw
    obtain ⟨a,ha,ha'⟩ := hw
    have hc : C w∈transformedVariation V' T' := by
      refine ⟨C a,⟨a,ha,rfl⟩,?_⟩
      change T' (C a)=C w
      rw [show T' (C a)=C (T a) from conjugate_mul_apply C D T hDC a]
      exact congrArg C ha'
    have he := transformedMinimizer_orthogonal V' (C x) T' ⟨C w,hc⟩
    change ⟪Z,C w⟫=0 at he
    rw [← hCZ,hmetric] at he
    change ⟪Yt,w+t • B w⟫=0 at he
    rw [inner_add_right,real_inner_smul_right,← hsym Yt w] at he
    simpa only [inner_add_left,real_inner_smul_left] using he
  have hZenergy : ‖Z‖^2=⟪Yt+t • B Yt,Yt⟫ := by
    rw [← hCZ,← real_inner_self_eq_norm_sq,hmetric,real_inner_comm]
    rfl
  have hZle : ‖Z‖^2≤4*‖Y‖^2 := by
    let v' : V' := ⟨C v,⟨v,v.property,rfl⟩⟩
    have h := transformedMinimizer_norm_le V' (C x) T' v'
    change ‖Z‖^2≤‖T' (C x+C v)‖^2 at h
    rw [← map_add,show T' (C (x+v))=C (T (x+v)) from conjugate_mul_apply C D T hDC _,← hv] at h
    exact h.trans (le_trans (pow_le_pow_left₀ (norm_nonneg _) (C.le_opNorm Y) 2)
      (by rw [mul_pow]; exact mul_le_mul_of_nonneg_right (by nlinarith [norm_nonneg C]) (sq_nonneg _)))
  refine ⟨hZle,?_⟩
  rw [hZenergy]
  exact (response_perturbation_bounds W B hB hsym t ht Y Yt hdiff hY hYtorth).2

omit [CompleteSpace H] [FiniteDimensional ℝ H] in
theorem linearStreamTransform_conjugate {I : Type*} [Fintype I] [DecidableEq I]
    (L : I → H →L[ℝ] H) (ξ : I → ℝ) (C D : H →L[ℝ] H) (hCD : C*D=1) :
    linearStreamTransform (fun b => C*L b*D) ξ = C*linearStreamTransform L ξ*D := by
  rw [linearStreamTransform,linearStreamTransform,mul_add,add_mul,mul_one,hCD]
  rw [conjugate_coeff_sum]

theorem streamEnergy_conjugate_response {I : Type*} [Fintype I] [DecidableEq I]
    (V : Submodule ℝ H) (x : H) (L : I → H →L[ℝ] H) (ξ : I → ℝ)
    (B C D : H →L[ℝ] H) (hB : ‖B‖≤1) (hsym : ∀ x y,⟪B x,y⟫=⟪x,B y⟫)
    (t : ℝ) (ht : |t|≤1/4) (hCD : C*D=1) (hDC : D*C=1) (hCn : ‖C‖≤2)
    (hmetric : ∀ x y,⟪C x,C y⟫=⟪x,(1+t • B) y⟫) :
    let Y := transformedMinimizer V x (linearStreamTransform L ξ)
    let E := streamEnergy V x L ξ
    let Et := streamEnergy (V.map C.toLinearMap) (C x) (fun b => C*L b*D) ξ
    Et≤4*E ∧ |Et-E-t*⟪Y,B Y⟫|≤2*t^2*E := by
  dsimp only [streamEnergy]
  rw [linearStreamTransform_conjugate L ξ C D hCD]
  exact transformedMinimizer_conjugate_response V x _ B C D hB hsym t ht hCD hDC hCn hmetric

end OrientedLines.Analysis
