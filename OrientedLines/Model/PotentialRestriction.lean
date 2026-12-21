module

public import OrientedLines.Model.LocalRestrictionMoments

/-! # Fourth-moment restriction estimate for the minimizing potential -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}

namespace Discrete.Box
variable {d : ℕ} (U : Box d)

theorem measurable_weightedVertexNorm {Ω : Type*} [MeasurableSpace Ω] {u : Ω→Site d→ℝ}
    (hu : ∀ x,Measurable fun ω=>u ω x) :
    Measurable fun ω=>‖U.weightedVertexRestrict (u ω)‖ := by
  have h : (fun ω=>‖U.weightedVertexRestrict (u ω)‖)=fun ω=>Real.sqrt (U.inner (u ω) (u ω)) := by
    funext ω; rw [←U.norm_sq_weightedVertexRestrict,Real.sqrt_sq (norm_nonneg _)]
  rw [h]
  apply Measurable.sqrt
  unfold Box.inner
  exact (Finset.measurable_sum _ fun x _=>((measurable_const.mul (hu x)).mul (hu x))).div_const _

/-- The first minimizing field is one component of the transformed minimizer. -/
theorem norm_potential_difference_le (hsize : ∀ i,0<U.size i) (hU : 0<U.volume)
    (κ κ' : Site d→Fin d→Fin d→ℝ) (P : Datum d) (i : Fin d) :
    let Y := transformedMinimizer (U.responseVariations 1) (U.responseBase 1 P) (1+U.responseCoefficient 1 κ)
    let Y' := transformedMinimizer (U.responseVariations 1) (U.responseBase 1 P) (1+U.responseCoefficient 1 κ')
    let u := (U.minimisingPotential hU (fun _ _=>zero_lt_one) κ P : Site d→ℝ)
    let u' := (U.minimisingPotential hU (fun _ _=>zero_lt_one) κ' P : Site d→ℝ)
    ‖U.weightedVertexRestrict (u'-u)‖≤Real.sqrt ((U.size i:ℝ)*(U.size i+1))*‖Y'-Y‖ := by
  dsimp only
  let Y := transformedMinimizer (U.responseVariations 1) (U.responseBase 1 P) (1+U.responseCoefficient 1 κ)
  let Y' := transformedMinimizer (U.responseVariations 1) (U.responseBase 1 P) (1+U.responseCoefficient 1 κ')
  let Z := U.minimiser hU (fun _ _=>zero_lt_one) κ P
  let Z' := U.minimiser hU (fun _ _=>zero_lt_one) κ' P
  let ψ := U.secondMinimisingPotential hU zero_lt_one κ P
  let ψ' := U.secondMinimisingPotential hU zero_lt_one κ' P
  let u := (U.minimisingPotential hU (fun _ _=>zero_lt_one) κ P : Site d→ℝ)
  let u' := (U.minimisingPotential hU (fun _ _=>zero_lt_one) κ' P : Site d→ℝ)
  have hY : Y=WithLp.toLp 2 (U.weightedEdgeRestrict Z.1,U.weightedEdgeRestrict (grad ψ)) :=
    U.transformedMinimizer_eq_weightedPotentials hsize hU κ P
  have hY' : Y'=WithLp.toLp 2 (U.weightedEdgeRestrict Z'.1,U.weightedEdgeRestrict (grad ψ')) :=
    U.transformedMinimizer_eq_weightedPotentials hsize hU κ' P
  have hF : ‖U.weightedEdgeRestrict (Z'.1-Z.1)‖≤‖Y'-Y‖ := by
    rw [map_sub]
    have h := WithLp.norm_fst_le U.EdgeSpace (Y'-Y)
    rw [hY,hY'] at h
    simpa only [hY,hY',WithLp.fst,WithLp.snd,WithLp.ofLp_sub,WithLp.ofLp_toLp,Prod.fst_sub,Prod.snd_sub] using h
  have hf : grad (u'-u)=Z'.1-Z.1 := by
    rw [show grad (u'-u)=grad u'-grad u from map_sub gradHom _ _]
    rw [show Z'.1=constField P.1+grad u' from U.minimiser_fst_eq_potential i hU _ κ' P,
      show Z.1=constField P.1+grad u from U.minimiser_fst_eq_potential i hU _ κ P]
    abel
  have hu : u∈U.zeroBoundary := (U.minimisingPotential hU (fun _ _=>zero_lt_one) κ P).property
  have hu' : u'∈U.zeroBoundary := (U.minimisingPotential hU (fun _ _=>zero_lt_one) κ' P).property
  have hp := U.inner_self_le_poincare i (U.zeroBoundary.sub_mem hu' hu)
  rw [←U.norm_sq_weightedVertexRestrict,←U.norm_sq_weightedEdgeRestrict,hf] at hp
  have hpos : 0≤(U.size i:ℝ)*(U.size i+1) := by positivity
  change ‖U.weightedVertexRestrict (u'-u)‖≤_
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow,Real.sq_sqrt hpos]
  exact hp.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hF 2) hpos)

end Discrete.Box

/-- Fourth moment of the difference of the two cell potentials, divided
by the cell diameter. The estimate uses the original minimizing field,
not the flux moment bound. -/
theorem exists_dyadic_potential_restriction (hd : dfix=2∨dfix=3) :
    ∃ C>0, ∀ᶠ l : ℕ in atTop,
      let S := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
      let m := dyadicMultipliers (S:=S) dfix (dyadicDiffusivity_pos _ _ _) zero_lt_one l
      ∀ (U : Box 3) (_hs : ∀ i,U.size i=2^l) (hU : 0<U.volume)
        (D : ℝ), 4*(2:ℝ)^l≤D → ∀ p q,CorrectorDatum dfix S p q →
        let κ := multiplierPlaquette m
        let κ' := restrictedPlaquette m U D
        let u := fun ω=>(U.minimisingPotential hU (fun _ _=>zero_lt_one) (κ ω) (p,q) : Site 3→ℝ)
        let u' := fun ω=>(U.minimisingPotential hU (fun _ _=>zero_lt_one) (κ' ω) (p,q) : Site 3→ℝ)
        let G := fun ω=>‖U.weightedVertexRestrict (u' ω-u ω)‖/((2:ℝ)^l)
        MemLp G 4 (environmentLaw dfix) ∧ lpNorm G 4 (environmentLaw dfix)≤C*S^7*Real.sqrt ((2:ℝ)^l/D) := by
  obtain ⟨C₀,hC₀,hrange⟩ := exists_corrector_scale_range hd
  obtain ⟨B,hB,hΔ⟩ := exists_dyadic_restriction_coeff_moments C₀ hC₀
  let H := 8*(2+2304*(Real.exp 2)^2*(2*Real.pi*(5*C₀)))*4
  let C := 2*(24*B+256*B^2)*Real.sqrt H
  have hH : 0<H := by dsimp [H]; positivity
  refine ⟨C,by dsimp [C]; positivity,?_⟩
  filter_upwards [hrange,eventually_ge_atTop (1:ℕ)] with l hr hl
  dsimp only
  intro U hs hU D hD p q hP
  let R := (2:ℝ)^l
  let S := dyadicDiffusivity (show 0<dfix by omega) zero_lt_one l
  let m := dyadicMultipliers dfix (dyadicDiffusivity_pos _ _ _ : 0<S) zero_lt_one l
  let μ := environmentLaw dfix
  let κ := multiplierPlaquette m
  let κ' := restrictedPlaquette m U D
  let Y := fun ω=>transformedMinimizer (U.responseVariations 1) (U.responseBase 1 (p,q)) (1+U.responseCoefficient 1 (κ ω))
  let Y' := fun ω=>transformedMinimizer (U.responseVariations 1) (U.responseBase 1 (p,q)) (1+U.responseCoefficient 1 (κ' ω))
  let e := fun ω=>‖Y' ω-Y ω‖
  let Δ := fun ω=>‖U.responseCoefficient 1 (κ' ω)-U.responseCoefficient 1 (κ ω)‖
  let t := Real.sqrt (R/D)
  let u := fun ω=>(U.minimisingPotential hU (fun _ _=>zero_lt_one) (κ ω) (p,q) : Site 3→ℝ)
  let u' := fun ω=>(U.minimisingPotential hU (fun _ _=>zero_lt_one) (κ' ω) (p,q) : Site 3→ℝ)
  let G := fun ω=>‖U.weightedVertexRestrict (u' ω-u ω)‖/R
  have hR : 1≤R := one_le_pow₀ (by norm_num)
  have hS : 1≤S := dyadicDiffusivity_ge _ _ _
  have hS0 : 0≤S := by linarith
  have hD0 : 0<D := by linarith
  have ht : 0≤t := Real.sqrt_nonneg _
  have ht1 : t≤1 := by
    rw [show t=Real.sqrt (R/D) from rfl,←Real.sqrt_one]
    exact Real.sqrt_le_sqrt ((div_le_one hD0).mpr (by linarith))
  have hsize : ∀ i,0<U.size i := fun i=>by rw [hs];positivity
  have hE := corrector_energy_moments hd C₀ hC₀ U l hs S hS hr 4 (by decide) p q hP
  have hE' : lpNorm (fun ω=>U.coarseForm (fun _ _=>1) (κ ω) p q) 4 μ≤H*S^2 := by
    simpa only [H,Nat.cast_ofNat] using hE.2
  have hΔ8 := hΔ hd U l hl hs S hS D hD hr 8 (by decide)
  have hΔ16 := hΔ hd U l hl hs S hS D hD hr 16 (by decide)
  have hstab := U.lpNorm_responseMinimizer_sub_le hU zero_lt_one (p,q) (k:=4) (by decide)
    (show ∀ x i j,MemLp (fun ω=>κ ω x i j) ((4*4:ℕ):ℝ≥0∞) μ from memLp_multiplierPlaquette_nat m (4*4))
    (show ∀ x i j,MemLp (fun ω=>κ' ω x i j) ((4*4:ℕ):ℝ≥0∞) μ from memLp_restrictedPlaquette m U D (4*4)) hE.1
  have hrev : (fun ω=>‖U.responseCoefficient 1 (κ ω)-U.responseCoefficient 1 (κ' ω)‖)=Δ :=
    funext fun ω=>norm_sub_rev _ _
  simp only [show (2*4:ℕ)=8 by decide,show (4*4:ℕ)=16 by decide,Nat.cast_ofNat] at hstab
  rw [hrev] at hstab
  have h8 : lpNorm Δ 8 μ≤8*B*S^3*t := by
    refine (show lpNorm Δ 8 μ≤B*S^3*8*t from hΔ8.2).trans_eq ?_;ring
  have h16 : lpNorm Δ 16 μ≤16*B*S^3*t := by
    refine (show lpNorm Δ 16 μ≤B*S^3*16*t from hΔ16.2).trans_eq ?_;ring
  have he : MemLp e 4 μ ∧ lpNorm e 4 μ≤(24*B+256*B^2)*Real.sqrt H*S^7*t := by
    refine ⟨hstab.1,hstab.2.trans ?_⟩
    calc
      _ ≤ (3*(8*B*S^3*t)+(16*B*S^3*t)^2)*Real.sqrt (H*S^2) := by
        gcongr <;> exact lpNorm_nonneg
      _ = (24*B*S^3*t+256*B^2*S^6*t^2)*(Real.sqrt H*S) := by
        rw [Real.sqrt_mul hH.le,Real.sqrt_sq hS0];ring
      _ ≤ (24*B*S^6*t+256*B^2*S^6*t)*(Real.sqrt H*S) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply add_le_add
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
            (pow_le_pow_right₀ hS (by decide : (3:ℕ)≤6)) (by positivity)) ht
        · exact mul_le_mul_of_nonneg_left (show t^2≤t by nlinarith) (by positivity)
      _ = _ := by ring
  have hGm : Measurable G := (U.measurable_weightedVertexNorm (u:=fun ω=>u' ω-u ω)
    (fun x=>(U.measurable_minimisingPotential_apply hU (fun _ _=>zero_lt_one)
      (measurable_restrictedPlaquette m U D) (p,q) x).sub
      (U.measurable_minimisingPotential_apply hU (fun _ _=>zero_lt_one)
        (measurable_multiplierPlaquette m) (p,q) x))).div_const _
  have hG (ω) : ‖G ω‖≤2*e ω := by
    have hh := U.norm_potential_difference_le hsize hU (κ ω) (κ' ω) (p,q) 0
    dsimp only at hh
    have hR' : (U.size 0:ℝ)=R := by rw [hs];push_cast;rfl
    rw [hR'] at hh
    have hh' : Real.sqrt (R*(R+1))≤2*R := by
      apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
      rw [Real.sq_sqrt (by positivity)];nlinarith
    rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (by positivity))]
    refine (div_le_iff₀ (by positivity : 0<R)).mpr ?_
    exact hh.trans ((mul_le_mul_of_nonneg_right hh' (norm_nonneg _)).trans_eq (by ring))
  have hh := lpNorm_mono_ae_real hGm.aestronglyMeasurable (he.1.const_mul 2) (Eventually.of_forall hG)
  refine ⟨hh.1,hh.2.trans ?_⟩
  rw [show (fun ω=>2*e ω)=(2:ℝ) • e from rfl,lpNorm_const_smul,coe_nnnorm,show ‖(2:ℝ)‖=2 by norm_num]
  exact (mul_le_mul_of_nonneg_left he.2 (by norm_num)).trans_eq (by dsimp [C];ring)

end OrientedLines
