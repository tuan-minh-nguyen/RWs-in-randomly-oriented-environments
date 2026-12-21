module

public import OrientedLines.Model.CellTransportBounds
public import OrientedLines.Model.RestrictionStability

/-! # Stability of the cell correction current -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

namespace Discrete.Box
variable (U : Box 3)

theorem norm_cellTransport_le (hsize : ∀ j,0<U.size j)
    (v : Site 3→Axis→ℝ) (u : Site 3→ℝ) (V : ℝ) (hV : 0≤V)
    (hv : ∀ x∈U.vertices,∀ j,|v x j|≤V) :
    ‖U.weightedEdgeRestrict (fun x j=>-v x j*edgeAvg u x j)‖≤
      2*V*‖U.weightedVertexRestrict u‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [U.norm_sq_weightedEdgeRestrict,mul_pow,U.norm_sq_weightedVertexRestrict]
  have h := U.cellTransport_sq_le hsize u v V hV hv
  have he : U.edgeInner (fun x j=>-v x j*edgeAvg u x j) (fun x j=>-v x j*edgeAvg u x j)=
      U.edgeInner (fun _ _=>1) (fun x j=>(-v x j*edgeAvg u x j)^2) := by
    unfold Box.edgeInner
    congr 1
    exact sum_congr rfl fun e _=>by ring
  rw [he]
  exact h.trans (by nlinarith only [mul_nonneg (sq_nonneg V) (U.inner_self_nonneg u)])

theorem norm_cellTransport_sub_le (hsize : ∀ j,0<U.size j)
    (v v' : Site 3→Axis→ℝ) (u u' : Site 3→ℝ)
    (V D : ℝ) (hV : 0≤V) (hD : 0≤D)
    (hv : ∀ x∈U.vertices,∀ j,|v x j|≤V)
    (hd : ∀ x∈U.vertices,∀ j,|v x j-v' x j|≤D) :
    ‖U.weightedEdgeRestrict ((fun x j=>-v x j*edgeAvg u x j)-
      (fun x j=>-v' x j*edgeAvg u' x j))‖≤
      2*(D*‖U.weightedVertexRestrict u‖+(V+D)*‖U.weightedVertexRestrict (u-u')‖) := by
  have hv' : ∀ x∈U.vertices,∀ j,|v' x j|≤V+D := by
    intro x hx j
    calc
      _ = |v x j-(v x j-v' x j)| := by congr 1; ring
      _ ≤ |v x j|+|v x j-v' x j| := by simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le (v x j) 0 (v x j-v' x j)
      _ ≤ _ := add_le_add (hv x hx j) (hd x hx j)
  have he : (fun x j=>-v x j*edgeAvg u x j)-(fun x j=>-v' x j*edgeAvg u' x j)=
      (fun x j=>-(v x j-v' x j)*edgeAvg u x j)+(fun x j=>-v' x j*edgeAvg (u-u') x j) := by
    funext x j; simp only [Pi.sub_apply,Pi.add_apply,edgeAvg];ring
  rw [he,map_add]
  refine (norm_add_le _ _).trans ?_
  refine (add_le_add (U.norm_cellTransport_le hsize (fun x j=>v x j-v' x j) u D hD hd)
    (U.norm_cellTransport_le hsize v' (u-u') (V+D) (add_nonneg hV hD) hv')).trans_eq ?_
  ring

end Discrete.Box

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem moment_prod {f g : Ω→ℝ} {a b : ℝ}
    (hf : MemLp f 4 μ ∧ lpNorm f 4 μ≤a) (hg : MemLp g 4 μ ∧ lpNorm g 4 μ≤b) :
    MemLp (fun ω=>f ω*g ω) 2 μ ∧ lpNorm (fun ω=>f ω*g ω) 2 μ≤a*b := by
  have h := lpNorm_product_le_of_double (k:=2) (by decide)
    (show MemLp f ((2*2:ℕ):ℝ≥0∞) μ from by simpa using hf.1)
    (show MemLp g ((2*2:ℕ):ℝ≥0∞) μ from by simpa using hg.1)
  simp only [show (2*2:ℕ)=4 by decide,Nat.cast_ofNat] at h
  exact ⟨h.1,h.2.trans (mul_le_mul hf.2 hg.2 lpNorm_nonneg (lpNorm_nonneg.trans hf.2))⟩

private theorem moment_sum {k : ℝ≥0∞} (hk : 1≤k) {f g : Ω→ℝ} {a b : ℝ}
    (hf : MemLp f k μ ∧ lpNorm f k μ≤a) (hg : MemLp g k μ∧lpNorm g k μ≤b) :
    MemLp (fun ω=>f ω+g ω) k μ ∧ lpNorm (fun ω=>f ω+g ω) k μ≤a+b :=
  ⟨hf.1.add hg.1,(lpNorm_add_le hf.1 hk).trans (add_le_add hf.2 hg.2)⟩

private theorem moment_domination {f g : Ω→ℝ} {k : ℝ≥0∞} {a b : ℝ}
    (hb : 0≤b) (hf : AEStronglyMeasurable f μ)
    (hg : MemLp g k μ ∧ lpNorm g k μ≤a) (h : ∀ ω,‖f ω‖≤b*g ω) :
    MemLp f k μ ∧ lpNorm f k μ≤b*a := by
  have hm := lpNorm_mono_ae_real hf (hg.1.const_mul b) (Eventually.of_forall h)
  have he : lpNorm (fun ω=>b*g ω) k μ=b*lpNorm g k μ := by
    simpa only [Pi.smul_def,smul_eq_mul,coe_nnnorm,Real.norm_eq_abs,abs_of_nonneg hb] using lpNorm_const_smul (p:=k) b g μ
  exact ⟨hm.1,hm.2.trans (he.trans_le (mul_le_mul_of_nonneg_left hg.2 hb))⟩

/-- Fourth moments of the drift and potential, and their differences,
control the second moments of the two current combinations. -/
theorem cell_transport_restriction_moments (U : Box 3) (hsize : ∀ j,0<U.size j)
    (R : ℝ) (hR : 0<R)
    (v v' : Ω→Site 3→Axis→ℝ) (u u' : Ω→Site 3→ℝ)
    (hvm : ∀ x j,Measurable fun ω=>v ω x j) (hvm' : ∀ x j,Measurable fun ω=>v' ω x j)
    (hum : ∀ x,Measurable fun ω=>u ω x) (hum' : ∀ x,Measurable fun ω=>u' ω x)
    (M Z : Ω→ℝ) (hM0 : ∀ ω,0≤M ω) (hZ0 : ∀ ω,0≤Z ω)
    (hM : ∀ ω x,x∈U.vertices→∀ j,|v ω x j|≤M ω/R)
    (hZ : ∀ ω x,x∈U.vertices→∀ j,|v ω x j-v' ω x j|≤Z ω/R)
    {A B C E : ℝ}
    (hMm : MemLp M 4 μ ∧ lpNorm M 4 μ≤A)
    (hZm : MemLp Z 4 μ ∧ lpNorm Z 4 μ≤B)
    (hUm : MemLp (fun ω=>‖U.weightedVertexRestrict (u ω)‖/R) 4 μ ∧
      lpNorm (fun ω=>‖U.weightedVertexRestrict (u ω)‖/R) 4 μ≤C)
    (hGm : MemLp (fun ω=>‖U.weightedVertexRestrict (u ω-u' ω)‖/R) 4 μ ∧
      lpNorm (fun ω=>‖U.weightedVertexRestrict (u ω-u' ω)‖/R) 4 μ≤E) :
    let c := fun ω x j=>-v ω x j*edgeAvg (u ω) x j
    let c' := fun ω x j=>-v' ω x j*edgeAvg (u' ω) x j
    let N := fun ω=>‖U.weightedEdgeRestrict (c ω-c' ω)‖
    let P := fun ω=>‖U.weightedEdgeRestrict (c ω+c' ω)‖
    let H := 2*(B*C+(A+B)*E)
    (MemLp N 2 μ ∧ lpNorm N 2 μ≤H) ∧ (MemLp P 2 μ ∧ lpNorm P 2 μ≤4*A*C+H) := by
  dsimp only
  let c := fun ω x j=>-v ω x j*edgeAvg (u ω) x j
  let c' := fun ω x j=>-v' ω x j*edgeAvg (u' ω) x j
  let N := fun ω=>‖U.weightedEdgeRestrict (c ω-c' ω)‖
  let P := fun ω=>‖U.weightedEdgeRestrict (c ω+c' ω)‖
  let F := fun ω=>‖U.weightedEdgeRestrict (c ω)‖
  let U₀ := fun ω=>‖U.weightedVertexRestrict (u ω)‖/R
  let G := fun ω=>‖U.weightedVertexRestrict (u ω-u' ω)‖/R
  let H := 2*(B*C+(A+B)*E)
  have hcm : ∀ x j,Measurable fun ω=>c ω x j := fun x j=>(hvm x j).neg.mul (Box.measurable_edgeAvg_family hum x j)
  have hcm' : ∀ x j,Measurable fun ω=>c' ω x j := fun x j=>(hvm' x j).neg.mul (Box.measurable_edgeAvg_family hum' x j)
  have hFm : Measurable F := U.measurable_weightedEdgeNorm hcm
  have hNm : Measurable N := U.measurable_weightedEdgeNorm (F:=fun ω=>c ω-c' ω) (fun x j=>(hcm x j).sub (hcm' x j))
  have hPm : Measurable P := U.measurable_weightedEdgeNorm (F:=fun ω=>c ω+c' ω) (fun x j=>(hcm x j).add (hcm' x j))
  have hF : MemLp F 2 μ ∧ lpNorm F 2 μ≤2*(A*C) := by
    apply moment_domination (by norm_num : 0≤(2:ℝ)) hFm.aestronglyMeasurable (moment_prod hMm hUm)
    intro ω
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine (U.norm_cellTransport_le hsize (v ω) (u ω) (M ω/R) (div_nonneg (hM0 ω) hR.le) (hM ω)).trans_eq ?_
    ring
  have hN : MemLp N 2 μ ∧ lpNorm N 2 μ≤H := by
    apply moment_domination (by norm_num : 0≤(2:ℝ)) hNm.aestronglyMeasurable
      (moment_sum (by norm_num) (moment_prod hZm hUm)
        (moment_prod (moment_sum (by norm_num) hMm hZm) hGm))
    intro ω
    rw [Real.norm_of_nonneg (norm_nonneg _)]
    refine (U.norm_cellTransport_sub_le hsize (v ω) (v' ω) (u ω) (u' ω) (M ω/R) (Z ω/R)
      (div_nonneg (hM0 ω) hR.le) (div_nonneg (hZ0 ω) hR.le) (hM ω) (hZ ω)).trans_eq ?_
    ring
  refine ⟨hN,?_⟩
  have hF2 : MemLp (fun ω=>2*F ω) 2 μ ∧ lpNorm (fun ω=>2*F ω) 2 μ≤4*A*C := by
    refine ⟨hF.1.const_mul _,?_⟩
    rw [show (fun ω=>2*F ω)=(2:ℝ) • F from rfl,lpNorm_const_smul,coe_nnnorm,show ‖(2:ℝ)‖=2 by norm_num]
    exact (mul_le_mul_of_nonneg_left hF.2 (by norm_num)).trans_eq (by ring)
  simpa only [one_mul] using moment_domination zero_le_one hPm.aestronglyMeasurable
    (moment_sum (by norm_num) hF2 hN) (fun ω=>by
      rw [Real.norm_of_nonneg (norm_nonneg _),one_mul]
      change ‖U.weightedEdgeRestrict (c ω+c' ω)‖≤_
      rw [show c ω+c' ω=(2:ℝ) • c ω-(c ω-c' ω) by module,map_sub,map_smul]
      exact (norm_sub_le _ _).trans_eq (by rw [norm_smul,show ‖(2:ℝ)‖=2 by norm_num]))

end OrientedLines
