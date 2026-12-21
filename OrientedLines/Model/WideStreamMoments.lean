module

public import OrientedLines.Model.WideStreamBounds

/-! # Expected energy of the stream acting on centered fields and random means -/

@[expose] public section
open MeasureTheory Finset Filter Matrix
open scoped ENNReal NNReal
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ} {S ν : ℝ}

local notation "μ" => environmentLaw dfix
variable (Q : Box 3) (a : Axis → ℝ) (m : StreamMultipliers dfix (2*Real.pi))

/-- The expected squared cell norm. -/
noncomputable def expectedEdgeSquare (F : Environment dfix → Box.EdgeField 3) : ℝ :=
  ∫ ω, Q.edgeInner (F ω) (F ω) ∂μ

noncomputable def weightedGradient (F : Environment dfix → Box.EdgeField 3)
    (ω : Environment dfix) (x : Lattice) (i : Axis) : ℝ :=
  Real.sqrt (a i) * F ω x i

noncomputable def streamAction (F : Environment dfix → Box.EdgeField 3) (ω : Environment dfix) :=
  Q.streamOp (multiplierPlaquette m ω) (F ω)

theorem expectedEdgeSquare_nonneg (F : Environment dfix → Box.EdgeField 3) :
    0 ≤ expectedEdgeSquare Q F := integral_nonneg fun _ => Q.edgeInner_self_nonneg _

theorem expectedEdgeSquare_scale (ha : ∀ i, 0 < a i) (ha' : ∀ i, a i ≤ S)
    (F : Environment dfix → Box.EdgeField 3) (hf : ∀ x i, MemLp (fun ω => F ω x i) 2 μ) :
    expectedEdgeSquare Q F ≤ S * expectedEdgeSquare Q
      (fun ω x i => (Real.sqrt (a i))⁻¹ * F ω x i) := by
  let G := fun ω x i => (Real.sqrt (a i))⁻¹ * F ω x i
  have hi := Q.integrable_edgeInner_self_of_memLp_two G
    (fun x i => (hf x i).const_mul _)
  unfold expectedEdgeSquare
  rw [← integral_const_mul]
  exact integral_mono_of_nonneg (ae_of_all _ fun _ => Q.edgeInner_self_nonneg _)
    (hi.const_mul S) (ae_of_all _ fun ω => unscaled_stream_le Q a ha ha' (F ω))

theorem expected_stream_action_le (hQ : 0 < Q.volume) (hs : 0 < S)
    (ha : ∀ i, 0 < a i) (ha' : ∀ i, a i ≤ S) {V : ℝ} (hV : 0 ≤ V)
    (hm : ∀ x i j, ‖streamLineCoeffs m x i j‖^2/(a i*a j) ≤ V)
    (F : Environment dfix → Box.EdgeField 3) (hF : ∀ x j, IsLineForm (fun ω => F ω x j)) :
    expectedEdgeSquare Q (streamAction Q m F) ≤
      S * (864*V*expectedEdgeSquare Q (weightedGradient a F)) := by
  refine (expectedEdgeSquare_scale Q a ha ha' _ (memLp_streamOp_lineForms Q m F hF)).trans ?_
  exact mul_le_mul_of_nonneg_left
    (integral_normalized_stream_of_lineForms Q hQ a ha m F hF hV hm) hs.le

/-- The difference of the stream and its value at the corner, acting on
a spatially constant random vector. -/
noncomputable def cornerStreamAction (p : Environment dfix → Axis → ℝ) (ω : Environment dfix) :=
  let κ := multiplierPlaquette m ω
  Q.streamOp (fun x i j => κ x i j - κ Q.corner i j) (constField (p ω))

variable (p : Environment dfix → Axis → ℝ) (c : Axis → ℝ)

theorem memLp_cornerStreamAction (hp : ∀ i, IsLineForm (fun ω => p ω i - c i))
    (x : Lattice) (i : Axis) :
    MemLp (fun ω => cornerStreamAction Q m p ω x i) 2 μ := by
  let κ := multiplierPlaquette m
  have h (y : Lattice) (j k t : Axis) :
      MemLp (fun ω => Q.plaquetteWeight y j k * (κ ω y j k - κ ω Q.corner j k) * p ω t / 2) 2 μ := by
    have hh := (((isLineForm_multiplierPlaquette m y j k).sub
      (isLineForm_multiplierPlaquette m Q.corner j k)).const_mul
        (Q.plaquetteWeight y j k)).affine_product (hp t) (c t)
    simp only [add_sub_cancel] at hh
    simp_rw [div_eq_mul_inv]
    exact hh.1.mul_const _
  have ha (v : Axis → ℝ) (y : Lattice) (j k : Axis) : faceA (constField v) y j k = v j := by
    simp only [faceA,constField]; ring
  have hb (v : Axis → ℝ) (y : Lattice) (j k : Axis) : faceB (constField v) y j k = v k :=
    ha v y k j
  simp only [cornerStreamAction,Box.streamOp,Q.streamNum_eq_sum,ha,hb]
  simp_rw [div_eq_mul_inv]
  apply MemLp.mul_const
  refine MemLp.sub (MemLp.sub (MemLp.add ?_ ?_) ?_) ?_
  all_goals
    apply memLp_finsetSum
    intro j _
    simp_rw [← div_eq_mul_inv]
  · exact h x i j j
  · exact h (x-unit j) i j j
  · exact h x j i j
  · exact h (x-unit j) j i j

theorem expected_corner_stream_le (hQ : 0 < Q.volume) (hs : 0 < S)
    (ha : ∀ i, 0 < a i) (ha' : ∀ i, a i ≤ S) {V : ℝ} (hV : 0 ≤ V)
    (hm : ∀ z : ↥Q.plaquettes,
      let i := z.val.2.1
      let j := z.val.2.2
      ‖streamLineCoeffs m z.val.1 i j - streamLineCoeffs m Q.corner i j‖^2/(a i*a j) ≤ V)
    (hp : ∀ i, IsLineForm (fun ω => p ω i - c i)) :
    expectedEdgeSquare Q (cornerStreamAction Q m p) ≤
      S * (864*V*expectedEdgeSquare Q (weightedGradient a (fun ω => constField (p ω)))) := by
  refine (expectedEdgeSquare_scale Q a ha ha' _ (memLp_cornerStreamAction Q m p c hp)).trans ?_
  apply mul_le_mul_of_nonneg_left _ hs.le
  choose b hb using hp
  let u := fun x i j => streamLineCoeffs m x i j - streamLineCoeffs m Q.corner i j
  let κ := multiplierPlaquette m
  have hκ (x : Lattice) (i j : Axis) : ∀ᵐ ω ∂μ,
      lineField dfix (u x i j) ω = κ ω x i j - κ ω Q.corner i j := by
    unfold u
    rw [map_sub]
    filter_upwards [Lp.coeFn_sub (lineField dfix (streamLineCoeffs m x i j))
      (lineField dfix (streamLineCoeffs m Q.corner i j)),ae_lineField_streamLineCoeffs m x i j,
      ae_lineField_streamLineCoeffs m Q.corner i j] with ω h₁ h₂ h₃
    rw [h₁,Pi.sub_apply,h₂,h₃]
    rfl
  have hf : ∀ᵐ ω ∂μ, (fun _ : Lattice => fun i => c i + lineField dfix (b i) ω) = constField (p ω) := by
    filter_upwards [ae_all_iff.mpr hb] with ω h
    funext y i
    rw [← h i,add_sub_cancel]
    rfl
  have h := Q.integral_normalized_stream_le hQ a ha u (fun _ => c) (fun _ => b) hV hm
  norm_num only [Nat.cast_ofNat,show (96:ℝ)*3^2 = 864 by norm_num] at h
  refine le_trans (le_of_eq ?_) (h.trans_eq ?_)
  · apply integral_congr_ae
    filter_upwards [hf,ae_all_iff.mpr fun x => ae_all_iff.mpr fun i => ae_all_iff.mpr (hκ x i)]
      with ω h₁ h₂
    simp only [h₁,h₂,cornerStreamAction,κ]
  · apply congrArg (864*V * ·)
    apply integral_congr_ae
    filter_upwards [hf] with ω h₁
    have hh (i : Axis) : c i + lineField dfix (b i) ω = p ω i :=
      congrFun (congrFun h₁ 0) i
    simp only [hh]
    rfl

end OrientedLines
