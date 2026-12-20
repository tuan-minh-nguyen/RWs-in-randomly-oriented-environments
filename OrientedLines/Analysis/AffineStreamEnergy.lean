module

public import OrientedLines.Analysis.ProductDerivatives
public import OrientedLines.Analysis.CoarseMoments

/-! # Finite joint comparison of affine minimum energies -/

@[expose] public section

set_option maxHeartbeats 1000000

namespace OrientedLines.Analysis
open RealInnerProductSpace ContinuousLinearMap Finset
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
variable {B : Type*} [Fintype B] [DecidableEq B]

noncomputable def linearStreamTransform (L : B → H →L[ℝ] H) (ξ : B → ℝ) : H →L[ℝ] H :=
  1 + ∑ b, ξ b • L b

noncomputable def transformedVariation (V : Submodule ℝ H) (T : H →L[ℝ] H) : Submodule ℝ H :=
  V.map T.toLinearMap

noncomputable def transformedMinimizer (V : Submodule ℝ H) (x : H) (T : H →L[ℝ] H) : H :=
  T x - (transformedVariation V T).starProjection (T x)

noncomputable def streamEnergy (V : Submodule ℝ H) (x : H) (L : B → H →L[ℝ] H) (ξ : B → ℝ) : ℝ :=
  ‖transformedMinimizer V x (linearStreamTransform L ξ)‖^2

omit [CompleteSpace H] in
theorem transformedMinimizer_orthogonal (V : Submodule ℝ H) (x : H) (T : H →L[ℝ] H) :
    ∀ v : transformedVariation V T, ⟪transformedMinimizer V x T,(v:H)⟫ = 0 := by
  intro v
  rw [real_inner_comm]
  exact Submodule.inner_right_of_mem_orthogonal v.property
    ((transformedVariation V T).sub_starProjection_mem_orthogonal (T x))

omit [CompleteSpace H] in
theorem transformedMinimizer_mem_affine (V : Submodule ℝ H) (x : H) (T : H →L[ℝ] H) :
    ∃ v : V, transformedMinimizer V x T = T (x+v) := by
  have h : (transformedVariation V T).starProjection (T x) ∈ transformedVariation V T :=
    (transformedVariation V T).starProjection_apply_mem _
  obtain ⟨v,hv,he⟩ := h
  refine ⟨⟨-v,V.neg_mem hv⟩,?_⟩
  simp only [transformedMinimizer,← he,map_add,map_neg,sub_eq_add_neg]
  rfl

omit [CompleteSpace H] in
theorem transformedMinimizer_norm_le (V : Submodule ℝ H) (x : H) (T : H →L[ℝ] H) (v : V) :
    ‖transformedMinimizer V x T‖^2 ≤ ‖T (x+v)‖^2 := by
  let W := transformedVariation V T
  let w : W := ⟨(W.starProjection (T x)) + T v, W.add_mem (W.starProjection_apply_mem _) ⟨v,v.property,rfl⟩⟩
  have he : T (x+v) = transformedMinimizer V x T + (w:H) := by
    simp only [transformedMinimizer,map_add,w,W]
    abel
  rw [he,norm_add_sq_real, transformedMinimizer_orthogonal V x T w]
  nlinarith [sq_nonneg ‖(w:H)‖]

omit [CompleteSpace H] [FiniteDimensional ℝ H] in
theorem linearStreamTransform_update (L : B → H →L[ℝ] H)
    (hL : ∀ b c z, L b (L c z)=0) (ξ : B → ℝ) (b : B) (s : ℝ) (z : H) :
    linearStreamTransform L (Function.update ξ b (ξ b+s)) z =
      linearStreamTransform L ξ z + s • L b (linearStreamTransform L ξ z) := by
  classical
  have hprod : L b (linearStreamTransform L ξ z) = L b z := by
    simp [linearStreamTransform, _root_.sum_apply, map_sum, hL]
  rw [hprod]
  unfold linearStreamTransform
  simp only [add_apply,_root_.sum_apply,smul_apply]
  have hsum : (∑ c, Function.update ξ b (ξ b+s) c • L c z) =
      (∑ c, ξ c • L c z)+s • L b z := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ b), ← Finset.add_sum_erase _ _ (Finset.mem_univ b)]
    have he : ∑ c ∈ Finset.univ.erase b, Function.update ξ b (ξ b+s) c • L c z =
      ∑ c ∈ Finset.univ.erase b, ξ c • L c z := by
      apply Finset.sum_congr rfl
      intro c hc
      rw [Function.update_of_ne (Finset.ne_of_mem_erase hc)]
    rw [he,Function.update_self,add_smul]
    abel
  rw [hsum]
  abel

theorem streamEnergy_update_add (V : Submodule ℝ H) (x : H) (L : B → H →L[ℝ] H)
    (hL : ∀ b c z, L b (L c z)=0) (ξ : B → ℝ) (b : B) (s : ℝ) :
    streamEnergy V x L (Function.update ξ b (ξ b+s)) =
      pertEnergyDeriv (transformedVariation V (linearStreamTransform L ξ)) (L b)
        (transformedMinimizer V x (linearStreamTransform L ξ)) 0 s := by
  let T := linearStreamTransform L ξ
  let W := transformedVariation V T
  let Y := transformedMinimizer V x T
  let T' := linearStreamTransform L (Function.update ξ b (ξ b+s))
  have hu (z : H) : T' z = T z+s • L b (T z) := linearStreamTransform_update L hL ξ b s z
  obtain ⟨v,hv⟩ := transformedMinimizer_mem_affine V x T
  obtain ⟨w,hw,hmin⟩ := exists_pertEnergyDeriv_minimizer W (L b) (hL b b) Y
    (transformedMinimizer_orthogonal V x T) s
  obtain ⟨w₀,hw₀,hw₀'⟩ := w.property
  let v' : V := v+⟨w₀,hw₀⟩
  have hv' : T (x+v') = Y+(w:H) := by
    change T (x+((v:H)+w₀)) = Y+(w:H)
    rw [← add_assoc,map_add,← hv]
    congr 1
  change ‖transformedMinimizer V x T'‖^2 = _
  apply le_antisymm
  · have h := transformedMinimizer_norm_le V x T' v'
    rw [hu,hv',hw] at h
    exact h
  · obtain ⟨u,hu'⟩ := transformedMinimizer_mem_affine V x T'
    let z : W := ⟨T ((u:H)-v), ⟨(u:H)-v,V.sub_mem u.property v.property,rfl⟩⟩
    have hz : Y+(z:H) = T (x+u) := by
      change Y+T ((u:H)-v) = T (x+u)
      change transformedMinimizer V x T + T ((u:H)-v) = T (x+u)
      rw [map_sub,hv,map_add,map_add]
      abel
    have h := hmin z
    rw [hz,← hu,← hu'] at h
    exact h
end OrientedLines.Analysis

namespace OrientedLines.Analysis
open RealInnerProductSpace ContinuousLinearMap Finset
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
variable {B : Type*} [Fintype B] [DecidableEq B]

theorem iteratedDeriv_streamEnergy_update (V : Submodule ℝ H) (x : H)
    (L : B → H →L[ℝ] H) (hL : ∀ b c z, L b (L c z)=0)
    (ξ : B → ℝ) (b : B) (n : ℕ) (hn : n≤3) :
    iteratedDeriv n (fun t => streamEnergy V x L (Function.update ξ b t)) =
      fun t => pertEnergyDeriv (transformedVariation V (linearStreamTransform L ξ)) (L b)
        (transformedMinimizer V x (linearStreamTransform L ξ)) n (t-ξ b) := by
  induction n with
  | zero =>
    funext t
    rw [iteratedDeriv_zero]
    have h := streamEnergy_update_add V x L hL ξ b (t-ξ b)
    rwa [show ξ b+(t-ξ b)=t by ring] at h
  | succ n ih =>
    rw [iteratedDeriv_succ, ih (by omega)]
    funext t
    have h := hasDerivAt_pertEnergyDeriv (transformedVariation V (linearStreamTransform L ξ))
      (L b) (transformedMinimizer V x (linearStreamTransform L ξ)) (hL b b) n (by omega) (t-ξ b)
    simpa [Function.comp_def] using (h.comp t ((hasDerivAt_id t).sub_const (ξ b))).deriv

noncomputable def streamEnergyProduct {J : Type*} (js : List J) (V : J → Submodule ℝ H) (x : J → H)
    (L : J → B → H →L[ℝ] H) (ξ : B → ℝ) : ℝ :=
  (js.map fun j => streamEnergy (V j) (x j) (L j) ξ).prod

noncomputable def streamEnergyProductPartial {J : Type*} (js : List J) (V : J → Submodule ℝ H) (x : J → H)
    (L : J → B → H →L[ℝ] H) (n : ℕ) (b : B) (ξ : B → ℝ) : ℝ :=
  iteratedDeriv n (fun t => streamEnergyProduct js V x L (Function.update ξ b t)) (ξ b)

theorem streamEnergyProduct_update_fn {J : Type*} (js : List J) (V : J → Submodule ℝ H) (x : J → H)
    (L : J → B → H →L[ℝ] H) (hL : ∀ j b c z, L j b (L j c z)=0)
    (ξ : B → ℝ) (b : B) :
    (fun t => streamEnergyProduct js V x L (Function.update ξ b t)) =
      fun t => productDeriv (js.map fun j => pertEnergyDeriv (transformedVariation (V j) (linearStreamTransform (L j) ξ))
        (L j b) (transformedMinimizer (V j) (x j) (linearStreamTransform (L j) ξ))) 0 (t-ξ b) := by
  funext t
  rw [productDeriv_zero]
  unfold streamEnergyProduct
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro j _
  have h := congrFun (iteratedDeriv_streamEnergy_update (V j) (x j) (L j) (hL j) ξ b 0 (by decide)) t
  simpa using h

theorem iteratedDeriv_streamEnergyProduct_update {J : Type*} (js : List J) (V : J → Submodule ℝ H) (x : J → H)
    (L : J → B → H →L[ℝ] H) (hL : ∀ j b c z, L j b (L j c z)=0)
    (ξ : B → ℝ) (b : B) (n : ℕ) (hn : n≤3) :
    iteratedDeriv n (fun t => streamEnergyProduct js V x L (Function.update ξ b t)) =
      fun t => productDeriv (js.map fun j => pertEnergyDeriv (transformedVariation (V j) (linearStreamTransform (L j) ξ))
        (L j b) (transformedMinimizer (V j) (x j) (linearStreamTransform (L j) ξ))) n (t-ξ b) := by
  induction n with
  | zero => rw [iteratedDeriv_zero,streamEnergyProduct_update_fn js V x L hL ξ b]
  | succ n ih =>
    rw [iteratedDeriv_succ,ih (by omega)]
    funext t
    have h := hasDerivAt_productDeriv
      (js.map fun j => pertEnergyDeriv (transformedVariation (V j) (linearStreamTransform (L j) ξ))
        (L j b) (transformedMinimizer (V j) (x j) (linearStreamTransform (L j) ξ)))
      (fun f hf r hr u => by
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hf
        exact hasDerivAt_pertEnergyDeriv _ _ _ (hL j b b) r hr u) n (by omega) (t-ξ b)
    simpa [Function.comp_def] using (h.comp t ((hasDerivAt_id t).sub_const (ξ b))).deriv

omit [CompleteSpace H] in
theorem streamEnergyProductPartial_update {J : Type*} (js : List J) (V : J → Submodule ℝ H) (x : J → H)
    (L : J → B → H →L[ℝ] H) (ξ : B → ℝ) (b : B) (s : ℝ) (n : ℕ) :
    streamEnergyProductPartial js V x L n b (Function.update ξ b s) =
      iteratedDeriv n (fun u => streamEnergyProduct js V x L (Function.update ξ b u)) s := by
  unfold streamEnergyProductPartial
  simp only [Function.update_idem,Function.update_self]

theorem hasDerivAt_streamEnergyProductPartial {J : Type*} (js : List J) (V : J → Submodule ℝ H) (x : J → H)
    (L : J → B → H →L[ℝ] H) (hL : ∀ j b c z, L j b (L j c z)=0)
    (ξ : B → ℝ) (b : B) (s : ℝ) (n : ℕ) (hn : n<3) :
    HasDerivAt (fun u => streamEnergyProductPartial js V x L n b (Function.update ξ b u))
       (streamEnergyProductPartial js V x L (n+1) b (Function.update ξ b s)) s := by
  simp_rw [streamEnergyProductPartial_update]
  rw [iteratedDeriv_streamEnergyProduct_update js V x L hL ξ b n (by omega)]
  rw [iteratedDeriv_streamEnergyProduct_update js V x L hL ξ b (n+1) (by omega)]
  have h := hasDerivAt_productDeriv
      (js.map fun j => pertEnergyDeriv (transformedVariation (V j) (linearStreamTransform (L j) ξ))
        (L j b) (transformedMinimizer (V j) (x j) (linearStreamTransform (L j) ξ)))
      (fun f hf r hr u => by
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp hf
        exact hasDerivAt_pertEnergyDeriv _ _ _ (hL j b b) r hr u) n hn (s-ξ b)
  exact (h.comp s ((hasDerivAt_id s).sub_const (ξ b))).congr_deriv (by simp)

end OrientedLines.Analysis

namespace OrientedLines.Analysis
open RealInnerProductSpace ContinuousLinearMap Finset
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
variable {B : Type*} [Fintype B] [DecidableEq B]
variable {J : Type*}

omit [CompleteSpace H] in
theorem streamEnergyProductPartial_zero (js : List J) (V : J → Submodule ℝ H) (x : J → H)
    (L : J → B → H →L[ℝ] H) (b : B) (ξ : B → ℝ) :
    streamEnergyProductPartial js V x L 0 b ξ = streamEnergyProduct js V x L ξ := by
  simp [streamEnergyProductPartial,iteratedDeriv_zero]

theorem abs_sum_streamEnergy_deriv_le (V : Submodule ℝ H) (x : H)
    (L : B → H →L[ℝ] H) (hL : ∀ b c z, L b (L c z)=0)
    (a ξ : B → ℝ) :
    |∑ b, a b * deriv (fun t => streamEnergy V x L (Function.update ξ b t)) (ξ b)| ≤
      2*streamEnergy V x L ξ*‖∑ b, a b • L b‖ := by
  simp_rw [← iteratedDeriv_one,iteratedDeriv_streamEnergy_update V x L hL ξ _ 1 (by decide),sub_self]
  simp_rw [← (hasDerivAt_pertEnergyDeriv _ _ _ (hL _ _) 0 (by decide) 0).deriv]
  rw [sum_first_pertEnergy_zero univ _ L _ (fun b => hL b b) a,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
  let Y := transformedMinimizer V x (linearStreamTransform L ξ)
  let T := ∑ b, a b • L b
  have hh : |⟪Y,T Y⟫| ≤ ‖Y‖*‖T Y‖ := abs_real_inner_le_norm _ _
  have hT := T.le_opNorm Y
  change 2*|⟪Y,T Y⟫|≤2*‖Y‖^2*‖T‖
  calc
    _ ≤ 2*(‖Y‖*‖T Y‖) := by gcongr
    _ ≤ 2*(‖Y‖*(‖T‖*‖Y‖)) := by gcongr
    _ = _ := by ring

theorem sum_streamEnergy_deriv_zero (V : Submodule ℝ H) (x : H)
    (L : B → H →L[ℝ] H) (hL : ∀ b c z, L b (L c z)=0)
    (a ξ : B → ℝ) (ha : ∑ b, a b • L b = 0) :
    ∑ b, a b * deriv (fun t => streamEnergy V x L (Function.update ξ b t)) (ξ b) = 0 := by
  have h := abs_sum_streamEnergy_deriv_le V x L hL a ξ
  rw [ha,norm_zero,mul_zero,abs_nonpos_iff] at h
  exact h

theorem streamEnergyProductPartial_cons (j : J) (js : List J) (V : J → Submodule ℝ H) (x : J → H)
    (L : J → B → H →L[ℝ] H) (hL : ∀ j b c z, L j b (L j c z)=0)
    (ξ : B → ℝ) (b : B) :
    streamEnergyProductPartial (j::js) V x L 1 b ξ =
          deriv (fun t => streamEnergy (V j) (x j) (L j) (Function.update ξ b t)) (ξ b) *
            streamEnergyProduct js V x L ξ +
          streamEnergy (V j) (x j) (L j) ξ * streamEnergyProductPartial js V x L 1 b ξ := by
      have h₀ := hasDerivAt_streamEnergyProductPartial [j] V x L hL ξ b (ξ b) 0 (by decide)
      have h₁ := hasDerivAt_streamEnergyProductPartial js V x L hL ξ b (ξ b) 0 (by decide)
      simp only [streamEnergyProductPartial_zero,Function.update_eq_self] at h₀ h₁
      have h₀' := h₀.deriv
      have h₀'' : HasDerivAt (fun t => streamEnergy (V j) (x j) (L j) (Function.update ξ b t))
          (deriv (fun t => streamEnergy (V j) (x j) (L j) (Function.update ξ b t)) (ξ b)) (ξ b) := by
        simp only [streamEnergyProduct,List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one] at h₀ h₀'
        rw [h₀']
        exact h₀
      have hm := (h₀''.mul h₁).deriv
      unfold streamEnergyProductPartial
      rw [iteratedDeriv_one]
      change deriv (fun t => streamEnergy (V j) (x j) (L j) (Function.update ξ b t) *
        streamEnergyProduct js V x L (Function.update ξ b t)) (ξ b) = _
      simpa only [Pi.mul_def,Function.update_eq_self,zero_add,streamEnergyProductPartial,iteratedDeriv_one] using hm

theorem sum_streamEnergyProductPartial_cons (j : J) (js : List J) (V : J → Submodule ℝ H) (x : J → H)
    (L : J → B → H →L[ℝ] H) (hL : ∀ j b c z, L j b (L j c z)=0)
    (a ξ : B → ℝ) :
    ∑ b, a b * streamEnergyProductPartial (j::js) V x L 1 b ξ =
      (∑ b, a b*deriv (fun t => streamEnergy (V j) (x j) (L j) (Function.update ξ b t)) (ξ b))*
        streamEnergyProduct js V x L ξ +
      streamEnergy (V j) (x j) (L j) ξ*(∑ b, a b*streamEnergyProductPartial js V x L 1 b ξ) := by
  simp_rw [streamEnergyProductPartial_cons j js V x L hL ξ,mul_add,← mul_assoc,Finset.sum_add_distrib,← Finset.sum_mul]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => by ring

omit [CompleteSpace H] [DecidableEq B] in
theorem streamEnergyProduct_nonneg (js : List J) (V : J → Submodule ℝ H) (x : J → H)
    (L : J → B → H →L[ℝ] H) (ξ : B → ℝ) :
    0≤streamEnergyProduct js V x L ξ := by
  unfold streamEnergyProduct
  exact List.prod_nonneg fun t ht => by
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
    exact sq_nonneg _

theorem abs_sum_streamEnergyProductPartial_le (js : List J) (V : J → Submodule ℝ H) (x : J → H)
    (L : J → B → H →L[ℝ] H) (hL : ∀ j b c z, L j b (L j c z)=0)
    (a ξ : B → ℝ) {r : ℝ} (_hr : 0≤r) (ha : ∀ j∈js, ‖∑ b, a b • L j b‖≤r) :
    |∑ b, a b*streamEnergyProductPartial js V x L 1 b ξ| ≤
      2*(js.length:ℝ)*r*streamEnergyProduct js V x L ξ := by
  induction js with
  | nil => simp [streamEnergyProductPartial,streamEnergyProduct,iteratedDeriv_one]
  | cons j js ih =>
    have hj := abs_sum_streamEnergy_deriv_le (V j) (x j) (L j) (hL j) a ξ
    have ht := ih fun k hk => ha k (by simp [hk])
    have hpos := streamEnergyProduct_nonneg js V x L ξ
    have hjpos : 0≤streamEnergy (V j) (x j) (L j) ξ := sq_nonneg _
    rw [sum_streamEnergyProductPartial_cons j js V x L hL a ξ]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg hpos,abs_of_nonneg hjpos]
    have hj' := hj.trans (mul_le_mul_of_nonneg_left (ha j (by simp)) (by positivity))
    calc
      _ ≤ (2*streamEnergy (V j) (x j) (L j) ξ*r)*streamEnergyProduct js V x L ξ+
          streamEnergy (V j) (x j) (L j) ξ*(2*(js.length:ℝ)*r*streamEnergyProduct js V x L ξ) := by gcongr
      _ = _ := by simp [streamEnergyProduct,List.prod_cons]; ring

theorem sum_streamEnergyProductPartial_zero (js : List J) (V : J → Submodule ℝ H) (x : J → H)
    (L : J → B → H →L[ℝ] H) (hL : ∀ j b c z, L j b (L j c z)=0)
    (a ξ : B → ℝ) (ha : ∀ j ∈ js, ∑ b, a b • L j b = 0) :
    ∑ b, a b * streamEnergyProductPartial js V x L 1 b ξ = 0 := by
  have h := abs_sum_streamEnergyProductPartial_le js V x L hL a ξ (r:=0)
    (by norm_num) (fun j hj => by rw [ha j hj,norm_zero])
  simp only [mul_zero,zero_mul,abs_nonpos_iff] at h
  exact h

end OrientedLines.Analysis

namespace OrientedLines.Analysis
open RealInnerProductSpace ContinuousLinearMap Finset
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
variable {B J : Type*} [Fintype B] [DecidableEq B]

/-- The dimension-free constant in the derivative estimates for the product. -/
noncomputable def streamProductBound (C D E : ℝ) (n : ℕ) : ℝ :=
  (8*((1+(1+2*C)^2+2596*(1+2*C)^16*D+(2*1298^2)*(1+2*C)^34*D)*E))^n

theorem streamProductBound_nonneg {C D E : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E) (n : ℕ) :
    0 ≤ streamProductBound C D E n := by
  unfold streamProductBound
  positivity

theorem streamEnergyProduct_derivativeSumBound (js : List J) (V : J → Submodule ℝ H) (x : J → H)
    (L : J → B → H →L[ℝ] H) (hL : ∀ j b c z, L j b (L j c z)=0)
    (ξ : B → ℝ) {C D E : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hE : 0 ≤ E)
    (henergy : ∀ j ∈ js, streamEnergy (V j) (x j) (L j) ξ ≤ E)
    (hbound : ∀ j ∈ js, ∀ b, ‖L j b‖ ≤ C)
    (hsum : ∀ j ∈ js, ∀ y, ∑ b, (‖L j b y‖^2+‖adjoint (L j b) y‖^2) ≤ D*‖y‖^2)
    (s : B → ℝ) (hs : ∀ b, |s b|≤2) :
    DerivativeSumBound univ (fun b n => streamEnergyProductPartial js V x L n b
      (Function.update ξ b (ξ b+s b))) (streamProductBound C D E js.length) := by
  let W := fun j => transformedVariation (V j) (linearStreamTransform (L j) ξ)
  let Y := fun j => transformedMinimizer (V j) (x j) (linearStreamTransform (L j) ξ)
  have h := pertEnergy_product_derivativeSumBound univ js W L Y
    (fun j _ => transformedMinimizer_orthogonal _ _ _)
    (fun j _ b => hL j b b) hC hD hE henergy (fun j hj b _ => hbound j hj b)
    (fun j hj => hsum j hj (Y j)) s (fun b _ => hs b)
  have he (b : B) (n : ℕ) (hn : n≤3) :
      streamEnergyProductPartial js V x L n b (Function.update ξ b (ξ b+s b)) =
      iteratedDeriv n (fun t => (js.map fun j => pertEnergyDeriv (W j) (L j b) (Y j) 0 t).prod) (s b) := by
    rw [streamEnergyProductPartial_update,iteratedDeriv_streamEnergyProduct_update js V x L hL ξ b n hn]
    simp only [add_sub_cancel_left]
    let fs := js.map fun j => pertEnergyDeriv (W j) (L j b) (Y j)
    have hf : ∀ f ∈ fs, ∀ k<3, ∀ t, HasDerivAt (f k) (f (k+1) t) t := by
      intro f hf k hk t
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp hf
      exact hasDerivAt_pertEnergyDeriv _ _ _ (hL j b b) k hk t
    have hz : productDeriv fs 0 = fun t => (js.map fun j => pertEnergyDeriv (W j) (L j b) (Y j) 0 t).prod := by
      funext t
      rw [productDeriv_zero]
      simp [fs,List.map_map,Function.comp_def]
    rw [← hz,iteratedDeriv_productDeriv fs hf hn]
  unfold DerivativeSumBound
  simp_rw [he _ 0 (by decide),he _ 1 (by decide),he _ 2 (by decide),he _ 3 (by decide)]
  exact h

end OrientedLines.Analysis

namespace OrientedLines.Analysis
open Finset Set
variable {B : Type*} [Fintype B] [DecidableEq B]

omit [DecidableEq B] in
/-- Independent-coordinate sum estimates give simultaneous pointwise envelopes,
with no factor depending on the cardinality of the fine index set. -/
theorem derivative_envelopes_spec (D : B → ℕ → ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ s : B → ℝ, (∀ b, |s b| ≤ 2) →
      DerivativeSumBound univ (fun b n => D b n (s b)) M) :
    let d₁ := fun b => Real.sqrt (sSup ((fun t => |D b 1 t|^2) '' Icc (-2:ℝ) 2))
    let d₂ := fun b => sSup ((fun t => |D b 2 t|) '' Icc (-2:ℝ) 2)
    let d₃ := fun b => sSup ((fun t => |D b 3 t|) '' Icc (-2:ℝ) 2)
    (∀ b, 0 ≤ d₁ b) ∧ (∀ b, 0 ≤ d₂ b) ∧ (∀ b, 0 ≤ d₃ b) ∧
    (∀ b t, |t|≤2 → |D b 0 t|≤M) ∧
    (∀ b t, |t|≤2 → |D b 1 t|≤d₁ b) ∧
    (∀ b t, |t|≤2 → |D b 2 t|≤d₂ b) ∧
    (∀ b t, |t|≤2 → |D b 3 t|≤d₃ b) ∧
    Real.sqrt (∑ b, (d₁ b)^2) ≤ M ∧ (∑ b, d₂ b) ≤ M ∧ (∑ b, d₃ b) ≤ M := by
  dsimp only
  classical
  let f₁ := fun b => (fun t => |D b 1 t|^2) '' Icc (-2:ℝ) 2
  let f₂ := fun b => (fun t => |D b 2 t|) '' Icc (-2:ℝ) 2
  let f₃ := fun b => (fun t => |D b 3 t|) '' Icc (-2:ℝ) 2
  have hpoint (b : B) (t : ℝ) (ht : |t|≤2) : ∀ n≤3, |D b n t|≤M := by
    have hb := h (fun _ => t) (fun _ => ht)
    intro n hn
    interval_cases n
    · exact hb.1 b (mem_univ b)
    · exact hb.first_le hM (mem_univ b)
    · exact (Finset.single_le_sum (f:=fun c => |D c 2 t|) (fun _ _ => abs_nonneg _) (mem_univ b)).trans hb.2.2.1
    · exact (Finset.single_le_sum (f:=fun c => |D c 3 t|) (fun _ _ => abs_nonneg _) (mem_univ b)).trans hb.2.2.2
  have hb₁ (b : B) : BddAbove (f₁ b) := by
    refine ⟨M^2,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact pow_le_pow_left₀ (abs_nonneg _) (hpoint b t (abs_le.mpr ht) 1 (by decide)) 2
  have hb₂ (b : B) : BddAbove (f₂ b) := by
    refine ⟨M,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact hpoint b t (abs_le.mpr ht) 2 (by decide)
  have hb₃ (b : B) : BddAbove (f₃ b) := by
    refine ⟨M,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    exact hpoint b t (abs_le.mpr ht) 3 (by decide)
  have hnon₁ (b : B) : 0 ≤ sSup (f₁ b) :=
    (sq_nonneg _).trans (le_csSup (hb₁ b) ⟨0,by norm_num,rfl⟩)
  have hnon₂ (b : B) : 0 ≤ sSup (f₂ b) :=
    (abs_nonneg _).trans (le_csSup (hb₂ b) ⟨0,by norm_num,rfl⟩)
  have hnon₃ (b : B) : 0 ≤ sSup (f₃ b) :=
    (abs_nonneg _).trans (le_csSup (hb₃ b) ⟨0,by norm_num,rfl⟩)
  refine ⟨fun _ => Real.sqrt_nonneg _,hnon₂,hnon₃,fun b t ht => hpoint b t ht 0 (by decide),?_,?_,?_,?_,?_,?_⟩
  · intro b t ht
    have hh : |D b 1 t|^2 ≤ sSup (f₁ b) := le_csSup (hb₁ b) ⟨t,abs_le.mp ht,rfl⟩
    simpa only [Real.sqrt_sq_eq_abs,abs_abs] using Real.sqrt_le_sqrt hh
  · exact fun b t ht => le_csSup (hb₂ b) ⟨t,abs_le.mp ht,rfl⟩
  · exact fun b t ht => le_csSup (hb₃ b) ⟨t,abs_le.mp ht,rfl⟩
  · change Real.sqrt (∑ b, (Real.sqrt (sSup (f₁ b)))^2) ≤ M
    simp_rw [Real.sq_sqrt (hnon₁ _)]
    rw [← Real.sqrt_sq hM]
    apply Real.sqrt_le_sqrt
    exact sum_csSup_le_of_forall_selection univ (fun b t => |D b 1 t|^2) _
      (fun s hs => (h s fun b => hs b (mem_univ b)).2.1)
  · exact sum_csSup_le_of_forall_selection univ (fun b t => |D b 2 t|) _
      (fun s hs => (h s fun b => hs b (mem_univ b)).2.2.1)
  · exact sum_csSup_le_of_forall_selection univ (fun b t => |D b 3 t|) _
      (fun s hs => (h s fun b => hs b (mem_univ b)).2.2.2)


omit [DecidableEq B] in
theorem exists_derivative_envelopes (D : B → ℕ → ℝ → ℝ) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ s : B → ℝ, (∀ b, |s b| ≤ 2) →
      DerivativeSumBound univ (fun b n => D b n (s b)) M) :
    ∃ d₁ d₂ d₃ : B → ℝ,
      (∀ b, 0 ≤ d₁ b) ∧ (∀ b, 0 ≤ d₂ b) ∧ (∀ b, 0 ≤ d₃ b) ∧
      (∀ b t, |t|≤2 → |D b 0 t|≤M) ∧
      (∀ b t, |t|≤2 → |D b 1 t|≤d₁ b) ∧
      (∀ b t, |t|≤2 → |D b 2 t|≤d₂ b) ∧
      (∀ b t, |t|≤2 → |D b 3 t|≤d₃ b) ∧
      Real.sqrt (∑ b, (d₁ b)^2) ≤ M ∧ (∑ b, d₂ b) ≤ M ∧ (∑ b, d₃ b) ≤ M := by
  exact ⟨_,_,_,derivative_envelopes_spec D hM h⟩

end OrientedLines.Analysis

namespace OrientedLines.Analysis
open Finset Set MvPolynomial MeasureTheory
open scoped BigOperators
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
variable {B K : Type*} [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K]

omit [CompleteSpace H] in
/-- The product of affine energies has an explicit squared-moment majorant,
using only the individual energy moments. -/
theorem signAverage_streamProductBound_sq_le {n : ℕ} (hn : 1 ≤ n)
    (V : Fin n → Submodule ℝ H) (x : Fin n → H)
    (L : Fin n → B → H →L[ℝ] H) {C D Q : ℝ}
    (hC : 0 ≤ C) (hD : 0 ≤ D) (_hQ : 0 ≤ Q)
    (hmom : ∀ j, signAverage (fun e => (streamEnergy (V j) (x j) (L j) (signArray e))^(2*n)) ≤ Q) :
    let E := fun e => 1+∑ j, streamEnergy (V j) (x j) (L j) (signArray e)
    let k := 8*(1+(1+2*C)^2+2596*(1+2*C)^16*D+(2*1298^2)*(1+2*C)^34*D)
    signAverage (fun e => (streamProductBound C D (E e) n)^2) ≤
      k^(2*n)*(n+1:ℝ)^(2*n-1)*(1+n*Q) := by
  dsimp only
  let E := fun e : B → Bool => 1+∑ j, streamEnergy (V j) (x j) (L j) (signArray e)
  let k : ℝ := 8*(1+(1+2*C)^2+2596*(1+2*C)^16*D+(2*1298^2)*(1+2*C)^34*D)
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have he (e : B → Bool) : (streamProductBound C D (E e) n)^2 = k^(2*n)*(E e)^(2*n) := by
    unfold streamProductBound
    rw [← pow_mul,show n*2=2*n by omega]
    rw [show 8*((1+(1+2*C)^2+2596*(1+2*C)^16*D+(2*1298^2)*(1+2*C)^34*D)*E e) = k*E e by dsimp [k]; ring,mul_pow]
  change signAverage (fun e => (streamProductBound C D (E e) n)^2) ≤ k^(2*n)*(n+1:ℝ)^(2*n-1)*(1+n*Q)
  simp_rw [he]
  rw [signAverage_const_mul]
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (pow_nonneg hk _)
  have hpt (e : B → Bool) : (E e)^(2*n) ≤ (n+1:ℝ)^(2*n-1)*
      (1+∑ j, (streamEnergy (V j) (x j) (L j) (signArray e))^(2*n)) := by
    simpa [E,streamEnergy] using add_sum_pow_le (by omega : 1≤2*n) 1
      (fun j : Fin n => streamEnergy (V j) (x j) (L j) (signArray e)) (by norm_num)
      (fun j => sq_nonneg _)
  refine (signAverage_mono hpt).trans ?_
  rw [signAverage_const_mul,signAverage_add,signAverage_const,signAverage_sum]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hsum := Finset.sum_le_sum (s:=univ) fun j _ => hmom j
  simpa [Finset.sum_const,nsmul_eq_mul] using add_le_add_left hsum 1

end OrientedLines.Analysis

namespace OrientedLines.Analysis
open Finset Set MvPolynomial MeasureTheory
open scoped BigOperators
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
variable {B K : Type*} [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K]

variable {J : Type*}
omit [CompleteSpace H] [DecidableEq B] in
theorem streamEnergyProduct_le_pow (js : List J) (V : J → Submodule ℝ H) (x : J → H)
    (L : J → B → H →L[ℝ] H) (ξ : B → ℝ) {E : ℝ} (hE : 0≤E)
    (h : ∀ j∈js, streamEnergy (V j) (x j) (L j) ξ≤E) :
    streamEnergyProduct js V x L ξ ≤ E^js.length := by
  induction js with
  | nil => simp [streamEnergyProduct]
  | cons j js ih =>
    have hh := ih (fun k hk => h k (by simp [hk]))
    have hn := streamEnergyProduct_nonneg js V x L ξ
    change streamEnergy (V j) (x j) (L j) ξ * streamEnergyProduct js V x L ξ≤_
    rw [List.length_cons,pow_succ']
    exact mul_le_mul (h j (by simp)) hh hn hE

omit [CompleteSpace H] [DecidableEq B] in
theorem streamEnergyProduct_le_bound (js : List J) (V : J → Submodule ℝ H) (x : J → H)
    (L : J → B → H →L[ℝ] H) (ξ : B → ℝ) {C D E : ℝ} (hC : 0≤C) (hD : 0≤D) (hE : 0≤E)
    (h : ∀ j∈js, streamEnergy (V j) (x j) (L j) ξ≤E) :
    streamEnergyProduct js V x L ξ ≤ streamProductBound C D E js.length := by
  refine (streamEnergyProduct_le_pow js V x L ξ hE h).trans ?_
  unfold streamProductBound
  apply pow_le_pow_left₀ hE
  have hK : 1≤(1+(1+2*C)^2+2596*(1+2*C)^16*D+(2*1298^2)*(1+2*C)^34*D) := by
    have h₁ : 0≤2596*(1+2*C)^16*D := by positivity
    have h₂ : 0≤(2*1298^2)*(1+2*C)^34*D := by positivity
    linarith [sq_nonneg (1+2*C)]
  nlinarith [mul_nonneg hE (sub_nonneg.mpr hK)]

/-- Finite independent-sign comparison for products of the actual affine
minimum energies. The hypotheses are the operator cancellation, squared-sum
bound, and the individual moment bound, with no assumed derivative estimates. -/
theorem abs_joint_streamEnergyProduct_comparison_residual {n : ℕ} (hn : 1≤n)
    (V : Fin n → Submodule ℝ H) (x : Fin n → H)
    (L : Fin n → B → H →L[ℝ] H) (hL : ∀ j b c z, L j b (L j c z)=0)
    (A : K → B → ℝ) (p : MvPolynomial K ℝ) (m : ℕ) (hm : 1≤m)
    (hp : p.totalDegree≤m) (hcoeff : ∑ d∈p.support, |p.coeff d| ≤ 1)
    {C D Q η r : ℝ} (hC : 0≤C) (hD : 0≤D) (hQ : 0≤Q) (hη : 0≤η) (hr : 0≤r)
    (hbound : ∀ j b, ‖L j b‖≤C)
    (hsum : ∀ j y, ∑ b, (‖L j b y‖^2+‖ContinuousLinearMap.adjoint (L j b) y‖^2) ≤ D*‖y‖^2)
    (hcancel : ∀ j k, ‖∑ b, A k b • L j b‖ ≤ r)
    (hmom : ∀ j, signAverage (fun e => (streamEnergy (V j) (x j) (L j) (signArray e))^(2*n)) ≤ Q)
    (hA : ∀ k b, |A k b|≤η) (hA₂ : ∀ k, ∑ b, (A k b)^2≤1) :
    let W : ℝ := Fintype.card K
    let k := 8*(1+(1+2*C)^2+2596*(1+2*C)^16*D+(2*1298^2)*(1+2*C)^34*D)
    let M := k^(2*n)*(n+1:ℝ)^(2*n-1)*(1+n*Q)
    let N := (m:ℝ)^4*((W+1)^(m-1)*(1+W*(2*Real.exp (1/2)*(m.factorial:ℝ))))*
      Real.sqrt ((W+1)^(2*m-1)*((1+2*η)^(2*m)+W*(2*Real.exp (1/2)*((2*m:ℕ).factorial:ℝ)))) * Real.sqrt M
    let F := streamEnergyProduct (List.finRange n) V x L
    |signAverage (fun e => F (signArray e)*eval (coarseForms A (signArray e)) p) -
      signAverage (fun e => F (signArray e)) *
        (∫ z, eval (fun j => ∑ b, A j b*z b) p ∂standardGaussianLaw B)| ≤
      (2/3)*(W*η*N+3*(W*η)^2*N+3*(W*η)^2*W*N+(W*η)^2*W^2*N)+W*(2*n*r)*N := by
  classical
  dsimp only
  let W : ℝ := Fintype.card K
  let js := List.finRange n
  let F := streamEnergyProduct js V x L
  let F₁ := fun b ξ => streamEnergyProductPartial js V x L 1 b ξ
  let F₂ := fun b ξ => streamEnergyProductPartial js V x L 2 b ξ
  let F₃ := fun b ξ => streamEnergyProductPartial js V x L 3 b ξ
  let E := fun e : B → Bool => 1+∑ j, streamEnergy (V j) (x j) (L j) (signArray e)
  let g := fun e => streamProductBound C D (E e) n
  have hE (e : B → Bool) : 0 ≤ E e := by dsimp [E,streamEnergy]; positivity
  have hg (e : B → Bool) : 0 ≤ g e := streamProductBound_nonneg hC hD (hE e) n
  have hmajor (e : B → Bool) (j : Fin n) : streamEnergy (V j) (x j) (L j) (signArray e) ≤ E e := by
    have ht := Finset.single_le_sum (f:=fun j => streamEnergy (V j) (x j) (L j) (signArray e))
      (fun _ _ => sq_nonneg _) (mem_univ j)
    dsimp [E]
    linarith
  have hsum' (e : B → Bool) (s : B → ℝ) (hs : ∀ b, |s b|≤2) :
      DerivativeSumBound univ (fun b r => streamEnergyProductPartial js V x L r b
        (Function.update (signArray e) b (signArray e b+s b))) (g e) := by
    simpa [js,g] using streamEnergyProduct_derivativeSumBound js V x L hL (signArray e)
      hC hD (hE e) (fun j _ => hmajor e j) (fun j _ => hbound j) (fun j _ => hsum j) s hs
  choose d₁ d₂ d₃ hd₁ hd₂ hd₃ hD₀ hD₁ hD₂ hD₃ hS₁ hS₂ hS₃ using
    fun e => exists_derivative_envelopes (fun b r t => streamEnergyProductPartial js V x L r b (Function.update (signArray e) b (signArray e b+t))) (hg e) (hsum' e)
  have hshift (e : B → Bool) (b : B) (s : ℝ) (hs : s∈Icc (-1:ℝ) 1) :
      |s-signArray e b|≤2 := by
    have hsign : |signArray e b|≤1 := by
      cases h : e b <;> simp [signArray,signValue,h]
    have habs := abs_le.mpr hs
    exact (abs_sub_le s 0 (signArray e b)).trans (by rw [sub_zero,zero_sub,abs_neg]; linarith)
  have hre (e : B → Bool) (b : B) (s : ℝ) : signArray e b+(s-signArray e b)=s := by ring
  let T := fun e : B → Bool => 1+2*η+∑ j, |coarseForms A (signArray e) j|
  let c := (m:ℝ)^4*((W+1)^(m-1)*(1+W*(2*Real.exp (1/2)*(m.factorial:ℝ))))
  let Hc := fun e => c*T e^m
  let k := 8*(1+(1+2*C)^2+2596*(1+2*C)^16*D+(2*1298^2)*(1+2*C)^34*D)
  let M := k^(2*n)*(n+1:ℝ)^(2*n-1)*(1+n*Q)
  let N := c*Real.sqrt ((W+1)^(2*m-1)*((1+2*η)^(2*m)+W*(2*Real.exp (1/2)*((2*m:ℕ).factorial:ℝ)))) * Real.sqrt M
  have hc : 0≤c := by dsimp [c,W]; positivity
  have hH (e : B → Bool) : 0 ≤ Hc e := by dsimp [Hc,T]; positivity
  have hmom' : signAverage (fun e => (g e)^2) ≤ M :=
    signAverage_streamProductBound_sq_le hn V x L hC hD hQ hmom
  have hcross : signAverage (fun e => Hc e*g e) ≤ N := by
    have hh := signAverage_coarse_envelope_mul_le A η hη hA₂ m hm g hg
    change signAverage (fun e => c*T e^m*g e) ≤ N
    simp_rw [mul_assoc c]
    rw [signAverage_const_mul]
    have hle := hh.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hmom') (Real.sqrt_nonneg _))
    have hle' := mul_le_mul_of_nonneg_left hle hc
    simpa only [N,mul_assoc] using hle'
  have hcross₁ : signAverage (fun e => Hc e*Real.sqrt (∑ b, (d₁ e b)^2)) ≤ N :=
    (signAverage_mono fun e => mul_le_mul_of_nonneg_left (hS₁ e) (hH e)).trans hcross
  have hcross₂ : signAverage (fun e => Hc e*(∑ b, d₂ e b)) ≤ N :=
    (signAverage_mono fun e => mul_le_mul_of_nonneg_left (hS₂ e) (hH e)).trans hcross
  have hcross₃ : signAverage (fun e => Hc e*(∑ b, d₃ e b)) ≤ N :=
    (signAverage_mono fun e => mul_le_mul_of_nonneg_left (hS₃ e) (hH e)).trans hcross
  change |signAverage (fun e => F (signArray e)*eval (coarseForms A (signArray e)) p) -
      signAverage (fun e => F (signArray e)) *
        (∫ z, eval (fun j => ∑ b, A j b*z b) p ∂standardGaussianLaw B)| ≤
      (2/3)*(W*η*N+3*(W*η)^2*N+3*(W*η)^2*W*N+(W*η)^2*W^2*N)+W*(2*n*r)*N
  apply abs_joint_sign_comparison_of_fine_envelopes_residual A F F₁ F₂ F₃ p m hm hp hcoeff
    η N N N N (2*n*r) hη (by positivity) hA hA₂ g d₁ d₂ d₃ hg hd₁ hd₂ hd₃ (H := Hc)
  · intro b ξ s _
    simpa only [streamEnergyProductPartial_zero] using hasDerivAt_streamEnergyProductPartial js V x L hL ξ b s 0 (by decide)
  · exact fun b ξ s _ => hasDerivAt_streamEnergyProductPartial js V x L hL ξ b s 1 (by decide)
  · exact fun b ξ s _ => hasDerivAt_streamEnergyProductPartial js V x L hL ξ b s 2 (by decide)
  · intro e j
    have hh := abs_sum_streamEnergyProductPartial_le js V x L hL (A j) (signArray e) hr (fun k _ => hcancel k j)
    have hFbound : F (signArray e) ≤ g e := by
      simpa [F,js,g] using streamEnergyProduct_le_bound js V x L (signArray e) hC hD (hE e) (fun k _ => hmajor e k)
    refine hh.trans ?_
    rw [show js.length=n by simp [js]]
    exact mul_le_mul_of_nonneg_left hFbound (by positivity)
  · intro e b s hs
    have h := hD₀ e b (s-signArray e b) (hshift e b s hs)
    simpa only [hre,streamEnergyProductPartial_zero] using h
  · intro e b s hs
    simpa only [hre] using hD₁ e b (s-signArray e b) (hshift e b s hs)
  · intro e b s hs
    simpa only [hre] using hD₂ e b (s-signArray e b) (hshift e b s hs)
  · intro e b s hs
    simpa only [hre] using hD₃ e b (s-signArray e b) (hshift e b s hs)
  · intro e
    dsimp [Hc,T,c,W]
    exact le_of_eq (by ring)
  · exact hcross
  · exact hcross₁
  · exact hcross₂
  · exact hcross₃

theorem abs_joint_streamEnergyProduct_comparison {n : ℕ} (hn : 1≤n)
    (V : Fin n → Submodule ℝ H) (x : Fin n → H)
    (L : Fin n → B → H →L[ℝ] H) (hL : ∀ j b c z, L j b (L j c z)=0)
    (A : K → B → ℝ) (p : MvPolynomial K ℝ) (m : ℕ) (hm : 1≤m)
    (hp : p.totalDegree≤m) (hcoeff : ∑ d∈p.support, |p.coeff d| ≤ 1)
    {C D Q η : ℝ} (hC : 0≤C) (hD : 0≤D) (hQ : 0≤Q) (hη : 0≤η)
    (hbound : ∀ j b, ‖L j b‖≤C)
    (hsum : ∀ j y, ∑ b, (‖L j b y‖^2+‖ContinuousLinearMap.adjoint (L j b) y‖^2) ≤ D*‖y‖^2)
    (hcancel : ∀ j k, ∑ b, A k b • L j b = 0)
    (hmom : ∀ j, signAverage (fun e => (streamEnergy (V j) (x j) (L j) (signArray e))^(2*n)) ≤ Q)
    (hA : ∀ k b, |A k b|≤η) (hA₂ : ∀ k, ∑ b, (A k b)^2≤1) :
    let W : ℝ := Fintype.card K
    let k := 8*(1+(1+2*C)^2+2596*(1+2*C)^16*D+(2*1298^2)*(1+2*C)^34*D)
    let M := k^(2*n)*(n+1:ℝ)^(2*n-1)*(1+n*Q)
    let N := (m:ℝ)^4*((W+1)^(m-1)*(1+W*(2*Real.exp (1/2)*(m.factorial:ℝ))))*
      Real.sqrt ((W+1)^(2*m-1)*((1+2*η)^(2*m)+W*(2*Real.exp (1/2)*((2*m:ℕ).factorial:ℝ)))) * Real.sqrt M
    let F := streamEnergyProduct (List.finRange n) V x L
    |signAverage (fun e => F (signArray e)*eval (coarseForms A (signArray e)) p) -
      signAverage (fun e => F (signArray e)) *
        (∫ z, eval (fun j => ∑ b, A j b*z b) p ∂standardGaussianLaw B)| ≤
      (2/3)*(W*η*N+3*(W*η)^2*N+3*(W*η)^2*W*N+(W*η)^2*W^2*N) := by
  simpa using abs_joint_streamEnergyProduct_comparison_residual hn V x L hL A p m hm hp hcoeff
    hC hD hQ hη (r:=0) (by norm_num) hbound hsum (fun j k => by rw [hcancel j k,norm_zero]) hmom hA hA₂

end OrientedLines.Analysis

namespace OrientedLines.Analysis
open Finset Set MvPolynomial MeasureTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
variable {B K : Type*} [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K]

/-- The error constant for a polynomial of degree at most m, expressed in terms
of the number of coordinates W used in that polynomial. -/
noncomputable def affineComparisonMoment (W η : ℝ) (m : ℕ) (M : ℝ) : ℝ :=
  (m:ℝ)^4*((W+1)^(m-1)*(1+W*(2*Real.exp (1/2)*(m.factorial:ℝ))))*
      Real.sqrt ((W+1)^(2*m-1)*((1+2*η)^(2*m)+W*(2*Real.exp (1/2)*((2*m:ℕ).factorial:ℝ)))) * Real.sqrt M

theorem affineComparisonMoment_nonneg {W η M : ℝ} (hW : 0≤W) (hη : 0≤η) (m : ℕ) :
    0≤affineComparisonMoment W η m M := by unfold affineComparisonMoment; positivity

theorem affineComparisonMoment_mono {W W' η η' M : ℝ} (hW : 0≤W) (hWW : W≤W')
    (hη : 0≤η) (hηη : η≤η') (m : ℕ) :
    affineComparisonMoment W η m M ≤ affineComparisonMoment W' η' m M := by
  have hW' := hW.trans hWW
  have hη' := hη.trans hηη
  unfold affineComparisonMoment
  gcongr

theorem affineComparisonMoment_error_le {W W' η M : ℝ} (hW : 0≤W) (hWW : W≤W')
    (hη : 0≤η) (hη₁ : η≤1) (m : ℕ) :
    let N := affineComparisonMoment W η m M
    (2/3)*(W*η*N+3*(W*η)^2*N+3*(W*η)^2*W*N+(W*η)^2*W^2*N) ≤
      η*((2/3)*(W'+3*W'^2+3*W'^3+W'^4)*affineComparisonMoment W' 1 m M) := by
  dsimp only
  let N := affineComparisonMoment W η m M
  have hN : 0≤N := affineComparisonMoment_nonneg hW hη m
  have hW' := hW.trans hWW
  have hNN : N≤affineComparisonMoment W' 1 m M := affineComparisonMoment_mono hW hWW hη hη₁ m
  have hη₂ : η^2≤η := by nlinarith
  calc
    _ = (2/3)*(W*η+3*W^2*η^2+3*W^3*η^2+W^4*η^2)*N := by ring
    _ ≤ (2/3)*(W*η+3*W^2*η+3*W^3*η+W^4*η)*N := by gcongr
    _ = η*((2/3)*(W+3*W^2+3*W^3+W^4)*N) := by ring
    _ ≤ _ := by gcongr

omit [Fintype K] [DecidableEq K] in
theorem card_support_le_degree (d : K →₀ ℕ) : d.support.card≤d.sum (fun _ j => j) := by
  classical
  rw [Finsupp.sum]
  calc
    d.support.card = ∑ k∈d.support, 1 := by simp
    _ ≤ _ := Finset.sum_le_sum fun k hk => Nat.one_le_iff_ne_zero.mpr (Finsupp.mem_support_iff.mp hk)

omit [Fintype K] [DecidableEq K] in
/-- Only the coarse coordinates present in a monomial are required. -/
theorem exists_monomial_on_support (d : K →₀ ℕ) :
    ∃ e : (↥d.support) →₀ ℕ, Finsupp.mapDomain Subtype.val e = d ∧
      e.sum (fun _ j => j) = d.sum (fun _ j => j) := by
  classical
  let e := Finsupp.comapDomain (Subtype.val : ↥d.support → K) d Subtype.val_injective.injOn
  have hm : Finsupp.mapDomain Subtype.val e = d :=
    Finsupp.mapDomain_comapDomain _ Subtype.val_injective d (fun k hk => ⟨⟨k,hk⟩,rfl⟩)
  refine ⟨e,hm,?_⟩
  calc
    _ = (Finsupp.mapDomain Subtype.val e).sum (fun _ j => j) :=
      (Finsupp.sum_mapDomain_index (fun _ => rfl) (fun _ _ _ => rfl)).symm
    _ = _ := congrArg (fun a : K →₀ ℕ => a.sum (fun _ j => j)) hm
end OrientedLines.Analysis

namespace OrientedLines.Analysis
open Finset Set MvPolynomial MeasureTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
variable {B K : Type*} [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K]

noncomputable def streamProductMoment (C D Q : ℝ) (n : ℕ) : ℝ :=
  (8*(1+(1+2*C)^2+2596*(1+2*C)^16*D+(2*1298^2)*(1+2*C)^34*D))^(2*n)*
    (n+1:ℝ)^(2*n-1)*(1+n*Q)

/-- The error bound for a single monomial depends only on its degree. -/
theorem abs_joint_streamEnergy_monomial_comparison_residual {n : ℕ} (hn : 1≤n)
    (V : Fin n → Submodule ℝ H) (x : Fin n → H)
    (L : Fin n → B → H →L[ℝ] H) (hL : ∀ j b c z, L j b (L j c z)=0)
    (A : K → B → ℝ) (d : K →₀ ℕ) (m : ℕ) (hm : 1≤m) (hd : d.sum (fun _ j => j) ≤ m)
    {C D Q η r : ℝ} (hC : 0≤C) (hD : 0≤D) (hQ : 0≤Q) (hη : 0≤η) (hη₁ : η≤1) (hr : 0≤r)
    (hbound : ∀ j b, ‖L j b‖≤C)
    (hsum : ∀ j y, ∑ b, (‖L j b y‖^2+‖ContinuousLinearMap.adjoint (L j b) y‖^2) ≤ D*‖y‖^2)
    (hcancel : ∀ j k, ‖∑ b, A k b • L j b‖ ≤ r)
    (hmom : ∀ j, signAverage (fun e => (streamEnergy (V j) (x j) (L j) (signArray e))^(2*n)) ≤ Q)
    (hA : ∀ k b, |A k b|≤η) (hA₂ : ∀ k, ∑ b, (A k b)^2≤1) :
    let F := streamEnergyProduct (List.finRange n) V x L
    let p := monomial d (1:ℝ)
    |signAverage (fun e => F (signArray e)*eval (coarseForms A (signArray e)) p) -
      signAverage (fun e => F (signArray e)) *
        (∫ z, eval (fun j => ∑ b, A j b*z b) p ∂standardGaussianLaw B)| ≤
      (η*((2/3)*((m:ℝ)+3*m^2+3*m^3+m^4)*affineComparisonMoment m 1 m (streamProductMoment C D Q n)) + (m:ℝ)*(2*n*r)*affineComparisonMoment m 1 m (streamProductMoment C D Q n)) := by
  classical
  dsimp only
  obtain ⟨e,he,hdeg⟩ := exists_monomial_on_support d
  let I := ↥d.support
  let A' : I → B → ℝ := fun k => A k.1
  let p : MvPolynomial I ℝ := monomial e 1
  have hp : p.totalDegree≤m := by
    rw [show p = monomial e 1 by rfl, totalDegree_monomial _ one_ne_zero,hdeg]
    exact hd
  have hcoeff : ∑ d∈p.support, |p.coeff d|≤1 := by
    simp [p,support_monomial,coeff_monomial]
  have hh := abs_joint_streamEnergyProduct_comparison_residual hn V x L hL A' p m hm hp hcoeff
    hC hD hQ hη hr hbound hsum (fun j k => hcancel j k.1) hmom
    (fun k => hA k.1) (fun k => hA₂ k.1)
  let W : ℝ := Fintype.card I
  have hW : 0≤W := by dsimp [W]; positivity
  have hWm : W≤(m:ℝ) := by
    dsimp [W,I]
    rw [Fintype.card_coe]
    exact_mod_cast (card_support_le_degree d).trans hd
  have herr := affineComparisonMoment_error_le (M:=streamProductMoment C D Q n) hW hWm hη hη₁ m
  have hrename : rename (Subtype.val : I → K) p = monomial d 1 := by
    rw [show p = monomial e 1 by rfl,rename_monomial,he]
  rw [← hrename]
  simp_rw [eval_rename]
  have hNN := affineComparisonMoment_mono (M:=streamProductMoment C D Q n) hW hWm hη hη₁ m
  have hN := affineComparisonMoment_nonneg (M:=streamProductMoment C D Q n) hW hη m
  exact hh.trans (add_le_add herr (by gcongr; exact hNN))

theorem abs_joint_streamEnergy_monomial_comparison {n : ℕ} (hn : 1≤n)
    (V : Fin n → Submodule ℝ H) (x : Fin n → H)
    (L : Fin n → B → H →L[ℝ] H) (hL : ∀ j b c z, L j b (L j c z)=0)
    (A : K → B → ℝ) (d : K →₀ ℕ) (m : ℕ) (hm : 1≤m) (hd : d.sum (fun _ j => j) ≤ m)
    {C D Q η : ℝ} (hC : 0≤C) (hD : 0≤D) (hQ : 0≤Q) (hη : 0≤η) (hη₁ : η≤1)
    (hbound : ∀ j b, ‖L j b‖≤C)
    (hsum : ∀ j y, ∑ b, (‖L j b y‖^2+‖ContinuousLinearMap.adjoint (L j b) y‖^2) ≤ D*‖y‖^2)
    (hcancel : ∀ j k, ∑ b, A k b • L j b = 0)
    (hmom : ∀ j, signAverage (fun e => (streamEnergy (V j) (x j) (L j) (signArray e))^(2*n)) ≤ Q)
    (hA : ∀ k b, |A k b|≤η) (hA₂ : ∀ k, ∑ b, (A k b)^2≤1) :
    let F := streamEnergyProduct (List.finRange n) V x L
    let p := monomial d (1:ℝ)
    |signAverage (fun e => F (signArray e)*eval (coarseForms A (signArray e)) p) -
      signAverage (fun e => F (signArray e)) *
        (∫ z, eval (fun j => ∑ b, A j b*z b) p ∂standardGaussianLaw B)| ≤
      η*((2/3)*((m:ℝ)+3*m^2+3*m^3+m^4)*affineComparisonMoment m 1 m (streamProductMoment C D Q n)) := by
  simpa using abs_joint_streamEnergy_monomial_comparison_residual hn V x L hL A d m hm hd
    hC hD hQ hη hη₁ (r:=0) (by norm_num) hbound hsum (fun j k => by rw [hcancel j k,norm_zero]) hmom hA hA₂

/-- Linearity and the coefficient bound reduce the comparison for an arbitrary
polynomial to the comparison for monomials on their own supports. -/
theorem abs_joint_streamEnergy_polynomial_comparison_residual {n : ℕ} (hn : 1≤n)
    (V : Fin n → Submodule ℝ H) (x : Fin n → H)
    (L : Fin n → B → H →L[ℝ] H) (hL : ∀ j b c z, L j b (L j c z)=0)
    (A : K → B → ℝ) (p : MvPolynomial K ℝ) (m : ℕ) (hm : 1≤m)
    (hp : p.totalDegree≤m) (hcoeff : ∑ d∈p.support, |p.coeff d|≤1)
    {C D Q η r : ℝ} (hC : 0≤C) (hD : 0≤D) (hQ : 0≤Q) (hη : 0≤η) (hη₁ : η≤1) (hr : 0≤r)
    (hbound : ∀ j b, ‖L j b‖≤C)
    (hsum : ∀ j y, ∑ b, (‖L j b y‖^2+‖ContinuousLinearMap.adjoint (L j b) y‖^2) ≤ D*‖y‖^2)
    (hcancel : ∀ j k, ‖∑ b, A k b • L j b‖ ≤ r)
    (hmom : ∀ j, signAverage (fun e => (streamEnergy (V j) (x j) (L j) (signArray e))^(2*n)) ≤ Q)
    (hA : ∀ k b, |A k b|≤η) (hA₂ : ∀ k, ∑ b, (A k b)^2≤1) :
    let F := streamEnergyProduct (List.finRange n) V x L
    |signAverage (fun e => F (signArray e)*eval (coarseForms A (signArray e)) p) -
      signAverage (fun e => F (signArray e)) *
        (∫ z, eval (fun j => ∑ b, A j b*z b) p ∂standardGaussianLaw B)| ≤
      (η*((2/3)*((m:ℝ)+3*m^2+3*m^3+m^4)*affineComparisonMoment m 1 m (streamProductMoment C D Q n)) + (m:ℝ)*(2*n*r)*affineComparisonMoment m 1 m (streamProductMoment C D Q n)) := by
  classical
  dsimp only
  let F := streamEnergyProduct (List.finRange n) V x L
  let Err := (η*((2/3)*((m:ℝ)+3*m^2+3*m^3+m^4)*affineComparisonMoment m 1 m (streamProductMoment C D Q n)) + (m:ℝ)*(2*n*r)*affineComparisonMoment m 1 m (streamProductMoment C D Q n))
  have herr : 0≤Err := by
    have h := affineComparisonMoment_nonneg (M:=streamProductMoment C D Q n) (by positivity : 0≤(m:ℝ)) (by norm_num : (0:ℝ)≤1) m
    dsimp [Err]; positivity
  let diff := fun q : MvPolynomial K ℝ =>
    signAverage (fun e => F (signArray e)*eval (coarseForms A (signArray e)) q) -
      signAverage (fun e => F (signArray e)) *
        (∫ z, eval (fun j => ∑ b, A j b*z b) q ∂standardGaussianLaw B)
  have hmon (d : K →₀ ℕ) (hd : d∈p.support) : |diff (monomial d 1)|≤Err :=
    abs_joint_streamEnergy_monomial_comparison_residual hn V x L hL A d m hm ((le_totalDegree hd).trans hp)
      hC hD hQ hη hη₁ hr hbound hsum hcancel hmom hA hA₂
  have hint (q : MvPolynomial K ℝ) : Integrable (fun z : B → ℝ =>
      eval (fun j => ∑ b, A j b*z b) q) (standardGaussianLaw B) := by
    simpa using integrable_gaussian_affine_poly A (fun _ => 0) q
  have hsumdiff : diff p = ∑ d∈p.support, p.coeff d * diff (monomial d 1) := by
    have he (u : K → ℝ) : eval u p = ∑ d∈p.support, p.coeff d*eval u (monomial d 1) := by
      conv_lhs => rw [p.as_sum]
      rw [eval_sum]
      apply Finset.sum_congr rfl
      intro d _
      simp [eval_monomial]
    unfold diff
    simp_rw [he]
    -- The same expansion is used for every polynomial; restore the monomial terms.
    simp_rw [Finset.mul_sum]
    rw [signAverage_sum,integral_finsetSum]
    · rw [Finset.mul_sum,← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro d _
      simp_rw [← mul_assoc, mul_comm _ (p.coeff d), mul_assoc]
      rw [signAverage_const_mul,integral_const_mul]
      ring
    · intro d _
      exact (hint (monomial d 1)).const_mul _
  change |diff p|≤Err
  rw [hsumdiff]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  simp_rw [abs_mul]
  refine (Finset.sum_le_sum fun d hd => mul_le_mul_of_nonneg_left (hmon d hd) (abs_nonneg _)).trans ?_
  rw [← Finset.sum_mul]
  simpa using mul_le_mul_of_nonneg_right hcoeff herr

theorem abs_joint_streamEnergy_polynomial_comparison {n : ℕ} (hn : 1≤n)
    (V : Fin n → Submodule ℝ H) (x : Fin n → H)
    (L : Fin n → B → H →L[ℝ] H) (hL : ∀ j b c z, L j b (L j c z)=0)
    (A : K → B → ℝ) (p : MvPolynomial K ℝ) (m : ℕ) (hm : 1≤m)
    (hp : p.totalDegree≤m) (hcoeff : ∑ d∈p.support, |p.coeff d|≤1)
    {C D Q η : ℝ} (hC : 0≤C) (hD : 0≤D) (hQ : 0≤Q) (hη : 0≤η) (hη₁ : η≤1)
    (hbound : ∀ j b, ‖L j b‖≤C)
    (hsum : ∀ j y, ∑ b, (‖L j b y‖^2+‖ContinuousLinearMap.adjoint (L j b) y‖^2) ≤ D*‖y‖^2)
    (hcancel : ∀ j k, ∑ b, A k b • L j b = 0)
    (hmom : ∀ j, signAverage (fun e => (streamEnergy (V j) (x j) (L j) (signArray e))^(2*n)) ≤ Q)
    (hA : ∀ k b, |A k b|≤η) (hA₂ : ∀ k, ∑ b, (A k b)^2≤1) :
    let F := streamEnergyProduct (List.finRange n) V x L
    |signAverage (fun e => F (signArray e)*eval (coarseForms A (signArray e)) p) -
      signAverage (fun e => F (signArray e)) *
        (∫ z, eval (fun j => ∑ b, A j b*z b) p ∂standardGaussianLaw B)| ≤
      η*((2/3)*((m:ℝ)+3*m^2+3*m^3+m^4)*affineComparisonMoment m 1 m (streamProductMoment C D Q n)) := by
  simpa using abs_joint_streamEnergy_polynomial_comparison_residual hn V x L hL A p m hm hp hcoeff
    hC hD hQ hη hη₁ (r:=0) (by norm_num) hbound hsum (fun j k => by rw [hcancel j k,norm_zero]) hmom hA hA₂
end OrientedLines.Analysis

namespace OrientedLines.Analysis
open Finset MvPolynomial MeasureTheory
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]
variable {B K : Type*} [Fintype B] [DecidableEq B] [Fintype K] [DecidableEq K]

/-- Finite comparison with a bound linear in an arbitrary coefficient upper
bound. The squared row sums ensure that the actual maximum is at most one. -/
theorem abs_joint_streamEnergy_polynomial_comparison_linear {n : ℕ} (hn : 1≤n)
    (V : Fin n → Submodule ℝ H) (x : Fin n → H)
    (L : Fin n → B → H →L[ℝ] H) (hL : ∀ j b c z, L j b (L j c z)=0)
    (A : K → B → ℝ) (p : MvPolynomial K ℝ) (m : ℕ) (hm : 1≤m)
    (hp : p.totalDegree≤m) (hcoeff : ∑ d∈p.support, |p.coeff d|≤1)
    {C D Q η : ℝ} (hC : 0≤C) (hD : 0≤D) (hQ : 0≤Q) (hη : 0≤η)
    (hbound : ∀ j b, ‖L j b‖≤C)
    (hsum : ∀ j y, ∑ b, (‖L j b y‖^2+‖ContinuousLinearMap.adjoint (L j b) y‖^2) ≤ D*‖y‖^2)
    (hcancel : ∀ j k, ∑ b, A k b • L j b = 0)
    (hmom : ∀ j, signAverage (fun e => (streamEnergy (V j) (x j) (L j) (signArray e))^(2*n)) ≤ Q)
    (hA : ∀ k b, |A k b|≤η) (hA₂ : ∀ k, ∑ b, (A k b)^2≤1) :
    let F := streamEnergyProduct (List.finRange n) V x L
    |signAverage (fun e => F (signArray e)*eval (coarseForms A (signArray e)) p) -
      signAverage (fun e => F (signArray e)) *
        (∫ z, eval (fun j => ∑ b, A j b*z b) p ∂standardGaussianLaw B)| ≤
      η*((2/3)*((m:ℝ)+3*m^2+3*m^3+m^4)*affineComparisonMoment m 1 m (streamProductMoment C D Q n)) := by
  dsimp only
  have hA' (k : K) (b : B) : |A k b|≤min η 1 := by
    apply le_min (hA k b)
    have h := (Finset.single_le_sum (f:=fun c => (A k c)^2) (fun _ _ => sq_nonneg _) (mem_univ b)).trans (hA₂ k)
    nlinarith [sq_abs (A k b),abs_nonneg (A k b)]
  refine (abs_joint_streamEnergy_polynomial_comparison hn V x L hL A p m hm hp hcoeff
    hC hD hQ (le_min hη (by norm_num)) (min_le_right _ _) hbound hsum hcancel hmom hA' hA₂).trans ?_
  apply mul_le_mul_of_nonneg_right (min_le_left _ _)
  have h := affineComparisonMoment_nonneg (M:=streamProductMoment C D Q n) (by positivity : 0≤(m:ℝ)) (by norm_num : (0:ℝ)≤1) m
  positivity

end OrientedLines.Analysis

namespace OrientedLines.Analysis
open ContinuousLinearMap
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [FiniteDimensional ℝ H]

omit [CompleteSpace H] in
/-- Comparison of two minimum energies when their transformed fields differ
by a deterministic bounded operator. -/
theorem transformedMinimizer_norm_sq_le_of_transform (V : Submodule ℝ H) (x : H)
    (T T' R : H →L[ℝ] H) (h : ∀ z, T' z = T z+R (T z)) :
    ‖transformedMinimizer V x T'‖^2 ≤ (1+‖R‖)^2*‖transformedMinimizer V x T‖^2 := by
  obtain ⟨v,hv⟩ := transformedMinimizer_mem_affine V x T
  have hm := transformedMinimizer_norm_le V x T' v
  rw [h,← hv] at hm
  refine hm.trans ?_
  have hh := norm_add_le (transformedMinimizer V x T) (R (transformedMinimizer V x T))
  have hR := R.le_opNorm (transformedMinimizer V x T)
  have hnorm : ‖transformedMinimizer V x T+R (transformedMinimizer V x T)‖ ≤
      (1+‖R‖)*‖transformedMinimizer V x T‖ := by linarith
  exact (pow_le_pow_left₀ (norm_nonneg _) hnorm 2).trans_eq (by ring)

/-- Absolute energy difference under a nilpotent perturbation, without requiring
the unperturbed transform to have a uniformly bounded inverse. -/
theorem abs_transformedMinimizer_energy_sub_le (V : Submodule ℝ H) (x : H)
    (T T' R : H →L[ℝ] H) (hR : ∀ z, R (R z)=0) (h : ∀ z, T' z=T z+R (T z)) :
    |‖transformedMinimizer V x T'‖^2-‖transformedMinimizer V x T‖^2| ≤
      (2*‖R‖+‖R‖^2)*(‖transformedMinimizer V x T‖^2+‖transformedMinimizer V x T'‖^2) := by
  have h' (z : H) : T z=T' z+(-R) (T' z) := by
    rw [h z,neg_apply,map_add,hR,add_zero]
    abel
  have h₁ := transformedMinimizer_norm_sq_le_of_transform V x T T' R h
  have h₂ := transformedMinimizer_norm_sq_le_of_transform V x T' T (-R) h'
  rw [norm_neg] at h₂
  set a := ‖transformedMinimizer V x T‖^2
  set b := ‖transformedMinimizer V x T'‖^2
  have ha : 0≤a := by positivity
  have hb : 0≤b := by positivity
  have hr : 0≤2*‖R‖+‖R‖^2 := by positivity
  apply abs_le.mpr
  constructor
  · nlinarith [mul_nonneg hr ha, mul_nonneg hr hb]
  · nlinarith [mul_nonneg hr ha, mul_nonneg hr hb]

/-- Convergence of the two minimum energies when a sequence of transforms
converges in operator norm, and all differences annihilate the common stream. -/
theorem tendsto_transformedMinimizer_energy {ι : Type*} {l : Filter ι}
    (V : Submodule ℝ H) (x : H) (T : H →L[ℝ] H)
    (Tn Rn : ι → H →L[ℝ] H)
    (h : ∀ n z, Tn n z=T z+Rn n (T z)) (hR : ∀ n z, Rn n (Rn n z)=0)
    (ht : Filter.Tendsto Rn l (nhds 0)) :
    Filter.Tendsto (fun n => ‖transformedMinimizer V x (Tn n)‖^2) l
      (nhds (‖transformedMinimizer V x T‖^2)) := by
  let E := ‖transformedMinimizer V x T‖^2
  have hnorm : Filter.Tendsto (fun n => ‖Rn n‖) l (nhds 0) := by simpa using ht.norm
  have hcoeff : Filter.Tendsto (fun n => 2*‖Rn n‖+‖Rn n‖^2) l (nhds 0) := by
    simpa using (hnorm.const_mul 2).add (hnorm.pow 2)
  have hb : Filter.Tendsto (fun n => E+(1+‖Rn n‖)^2*E) l (nhds (E+E)) := by
    simpa using (Filter.Tendsto.const_add 1 hnorm).pow 2 |>.mul_const E |>.const_add E
  have hbound := hcoeff.mul hb
  have hle (n : ι) :
      |‖transformedMinimizer V x (Tn n)‖^2-E| ≤
        (2*‖Rn n‖+‖Rn n‖^2)*(E+(1+‖Rn n‖)^2*E) :=
    (abs_transformedMinimizer_energy_sub_le V x T (Tn n) (Rn n) (hR n) (h n)).trans
      (mul_le_mul_of_nonneg_left (add_le_add (le_refl E)
        (transformedMinimizer_norm_sq_le_of_transform V x T (Tn n) (Rn n) (h n))) (by positivity))
  have hzero : Filter.Tendsto (fun n => |‖transformedMinimizer V x (Tn n)‖^2-E|) l (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using hbound)
      (fun _ => abs_nonneg _) hle
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using hzero)

end OrientedLines.Analysis

open scoped RealInnerProductSpace
open ContinuousLinearMap
namespace OrientedLines.Analysis
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [FiniteDimensional ℝ H]

omit [FiniteDimensional ℝ H] in
theorem norm_shear_back_le (D : H →L[ℝ] H) (hD : ∀ z, D (D z)=0) (z : H) :
    ‖z‖≤(1+‖D‖)*‖z+D z‖ := by
  have he : z = (z+D z)-D (z+D z) := by rw [map_add,hD,add_zero,add_sub_cancel_right]
  calc
    ‖z‖ = ‖(z+D z)-D (z+D z)‖ := congrArg norm he
    _ ≤ ‖z+D z‖+‖D (z+D z)‖ := norm_sub_le _ _
    _ ≤ ‖z+D z‖+‖D‖*‖z+D z‖ := add_le_add_right (D.le_opNorm _) _
    _ = _ := by ring

theorem norm_shear_response_sub_le (D : H →L[ℝ] H) (hD : ∀ z, D (D z)=0)
    (Y z : H) (hYz : ⟪Y,z⟫=0)
    (horth : ⟪Y+D Y+(z+D z),z+D z⟫=0) :
    ‖(Y+D Y+(z+D z))-Y‖ ≤ ‖D‖*(3+‖D‖)*‖Y‖ := by
  let u := z+D z
  have hz : ‖z‖ ≤ (1+‖D‖)*‖u‖ := norm_shear_back_le D hD z
  have he : ‖u‖^2=-(⟪D Y,u⟫+⟪Y,D z⟫) := by
    change ⟪Y+D Y+u,u⟫=0 at horth
    rw [inner_add_left,inner_add_left,real_inner_self_eq_norm_sq] at horth
    have hY : ⟪Y,u⟫=⟪Y,D z⟫ := by dsimp [u]; rw [inner_add_right,hYz,zero_add]
    rw [hY] at horth
    linarith
  have h1 : -⟪D Y,u⟫≤‖D‖*‖Y‖*‖u‖ :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (D.le_opNorm _) (norm_nonneg _)))
  have h2 : -⟪Y,D z⟫≤‖Y‖*(‖D‖*((1+‖D‖)*‖u‖)) :=
    (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left
      ((D.le_opNorm _).trans (mul_le_mul_of_nonneg_left hz (norm_nonneg _))) (norm_nonneg _)))
  have hu : ‖u‖≤‖D‖*(2+‖D‖)*‖Y‖ := by
    by_cases h : ‖u‖=0
    · rw [h]; positivity
    · have hp : 0<‖u‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h)
      apply (mul_le_mul_iff_left₀ hp).mp
      calc
        ‖u‖*‖u‖ = -(⟪D Y,u⟫+⟪Y,D z⟫) := by rw [← pow_two,he]
        _ ≤ ‖D‖*‖Y‖*‖u‖+‖Y‖*(‖D‖*((1+‖D‖)*‖u‖)) := by linarith
        _ = _ := by ring
  change ‖Y+D Y+u-Y‖≤_
  rw [show Y+D Y+u-Y=D Y+u by abel]
  calc
    _ ≤ ‖D Y‖+‖u‖ := norm_add_le _ _
    _ ≤ ‖D‖*‖Y‖+‖D‖*(2+‖D‖)*‖Y‖ := add_le_add (D.le_opNorm _) hu
    _ = _ := by ring

theorem norm_transformedMinimizer_shear_sub_le (V : Submodule ℝ H) (x : H)
    (T T' D : H →L[ℝ] H) (hD : ∀ z, D (D z)=0)
    (hT : ∀ z, T' z=T z+D (T z)) :
    ‖transformedMinimizer V x T'-transformedMinimizer V x T‖ ≤
      ‖D‖*(3+‖D‖)*‖transformedMinimizer V x T‖ := by
  let Y := transformedMinimizer V x T
  let Y' := transformedMinimizer V x T'
  obtain ⟨v,hv⟩ := transformedMinimizer_mem_affine V x T
  obtain ⟨v',hv'⟩ := transformedMinimizer_mem_affine V x T'
  let z := T ((v':H)-v)
  have hz : z ∈ transformedVariation V T := ⟨_,V.sub_mem v'.property v.property,rfl⟩
  have hz' : z+D z ∈ transformedVariation V T' := ⟨_,V.sub_mem v'.property v.property,hT _⟩
  have he : Y'=Y+D Y+(z+D z) := by
    change transformedMinimizer V x T'=transformedMinimizer V x T+D (transformedMinimizer V x T)+(z+D z)
    rw [hv,hv',hT]
    dsimp [z]
    rw [map_sub]
    simp only [map_add,map_sub]
    abel
  have hYz : ⟪Y,z⟫=0 := transformedMinimizer_orthogonal V x T ⟨z,hz⟩
  have horth : ⟪Y+D Y+(z+D z),z+D z⟫=0 := by
    rw [← he]
    exact transformedMinimizer_orthogonal V x T' ⟨_,hz'⟩
  change ‖Y'-Y‖≤‖D‖*(3+‖D‖)*‖Y‖
  rw [he]
  exact norm_shear_response_sub_le D hD Y z hYz horth
end OrientedLines.Analysis
