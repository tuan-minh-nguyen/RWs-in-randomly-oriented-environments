module

public import OrientedLines.Model.WideOscillation

/-! # Integrability of the local trial error -/

@[expose] public section
open MeasureTheory Finset Set Filter
open scoped ENNReal NNReal RealInnerProductSpace
namespace OrientedLines
open Analysis Discrete

local instance : Fact (0 < 2*Real.pi) := ⟨by positivity⟩
variable {dfix : ℕ}

theorem memLp_streamOp_affine_lineForms (Q : Box 3) (m : StreamMultipliers dfix (2*Real.pi))
    (F : Environment dfix → Box.EdgeField 3) (c : Axis→ℝ)
    (hc : ∀ x i,IsLineForm (fun ω=>F ω x i-c i)) (x : Lattice) (i : Axis) :
    MemLp (fun ω=>Q.streamOp (multiplierPlaquette m ω) (F ω) x i) 2 (environmentLaw dfix) := by
  let D := fun ω=>F ω-constField c
  have hD := memLp_streamOp_lineForms Q m D hc x i
  have hC := Q.memLp_streamOp (memLp_multiplierPlaquette m) (constField c) x i
  have he (ω : Environment dfix) : F ω=D ω+constField c := by unfold D; abel
  have h (ω : Environment dfix) : Q.streamOp (multiplierPlaquette m ω) (F ω) =
      Q.streamOp (multiplierPlaquette m ω) (D ω)+Q.streamOp (multiplierPlaquette m ω) (constField c) := by
    rw [←Q.streamOp_add,←he]
  simp_rw [h,Pi.add_apply]
  exact hD.add hC

theorem integrable_trialErrorSquare (Q : Box 3) (hQ : 0 < Q.volume) {ν : ℝ}
    (m₀ m : StreamMultipliers dfix (2*Real.pi)) (F G : Environment dfix→Box.EdgeField 3)
    (c : Axis→ℝ) (hc : ∀ x i,IsLineForm (fun ω=>F ω x i-c i))
    (hg : ∀ x i,MemLp (fun ω=>G ω x i) 2 (environmentLaw dfix)) :
    Integrable (fun ω=>trialErrorSquare Q ν (multiplierPlaquette m₀ ω)
      (multiplierPlaquette m ω) (F ω) (G ω)) (environmentLaw dfix) := by
  let μ := environmentLaw dfix
  let D := cellFluctuation F Q
  let H := fun ω=>G ω-Q.streamOp (multiplierPlaquette m ω) (F ω)
  let J := fun ω=>H ω-constField (Q.edgeMean (H ω))-Q.streamOp (multiplierPlaquette m₀ ω) (D ω)
  have hd := (isLineForm_centered Q F hQ c hc).2
  have hD (x i) : MemLp (fun ω=>D ω x i) 2 μ := (hd x i).memLp_two
  have hH (x i) : MemLp (fun ω=>H ω x i) 2 μ :=
    (hg x i).sub (memLp_streamOp_affine_lineForms Q m F c hc x i)
  have hJ (x i) : MemLp (fun ω=>J ω x i) 2 μ :=
    ((hH x i).sub (Q.memLp_edgeMean_of_memLp H hH i)).sub (memLp_streamOp_lineForms Q m₀ D hd x i)
  exact ((Q.integrable_edgeInner_self_of_memLp_two D hD).const_mul ν).add
    ((Q.integrable_edgeInner_self_of_memLp_two J hJ).div_const ν)

end OrientedLines

