module

public import OrientedLines.Discrete.AdjointExpectedContraction
/-! # Uniform aligned rectangular partitions and their volume weights. -/

@[expose] public section

namespace OrientedLines.Discrete
open Finset
variable {d : ℕ}

namespace Box
variable (U : Box d)

/-- The aligned partition into equal rectangles, with prescribed number and
length of intervals on each axis. -/
def uniformPartition (n r : Fin d→ℕ) (hn : ∀ i,0<n i)
    (hr : ∀ i,0<r i) (hsize : ∀ i,U.size i=n i*r i) : Partition U where
  grid i := { m := n i
              c := fun k => U.corner i+(k:ℤ)*(r i:ℤ)
              lt := fun k _ => by
                have h : (0:ℤ)<r i := by exact_mod_cast hr i
                push_cast
                nlinarith }
  pos := hn
  base i := by simp
  top i := by simp [hsize]

end Box

namespace Partition
variable {U : Box d}
variable (n r : Fin d→ℕ) (hn : ∀ i,0<n i) (hr : ∀ i,0<r i) (hsize : ∀ i,U.size i=n i*r i)

theorem uniform_cell_corner (k : (U.uniformPartition n r hn hr hsize).Index) (i : Fin d) :
    ((U.uniformPartition n r hn hr hsize).cell k).corner i=U.corner i+((k i:ℕ):ℤ)*(r i:ℤ) := rfl

theorem uniform_cell_size (k : (U.uniformPartition n r hn hr hsize).Index) (i : Fin d) :
    ((U.uniformPartition n r hn hr hsize).cell k).size i=r i := by
  change ((U.corner i+(((k i:ℕ)+1:ℕ):ℤ)*(r i:ℤ))-(U.corner i+((k i:ℕ):ℤ)*(r i:ℤ))).toNat=r i
  push_cast
  rw [show U.corner i+(((k i:ℕ):ℤ)+1)*(r i:ℤ)-(U.corner i+((k i:ℕ):ℤ)*(r i:ℤ))=(r i:ℤ) by ring]
  simp

theorem uniform_cellFraction (k : (U.uniformPartition n r hn hr hsize).Index) :
    (U.uniformPartition n r hn hr hsize).cellFraction k=(∏ i : Fin d,(n i:ℝ))⁻¹ := by
  unfold cellFraction Box.volume
  simp_rw [uniform_cell_size n r hn hr hsize k,hsize,Nat.cast_prod,Nat.cast_mul,Finset.prod_mul_distrib]
  have hn0 : (∏ i : Fin d,(n i:ℝ))≠0 := ne_of_gt (Finset.prod_pos fun i _=>by exact_mod_cast hn i)
  have hr0 : (∏ i : Fin d,(r i:ℝ))≠0 := ne_of_gt (Finset.prod_pos fun i _=>by exact_mod_cast hr i)
  field_simp

end Partition
end OrientedLines.Discrete
