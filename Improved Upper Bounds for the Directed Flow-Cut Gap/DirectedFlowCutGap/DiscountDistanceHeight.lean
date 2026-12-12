import DirectedFlowCutGap.DiscountAuxiliaryGraph

/-! Build admissible potentials directly from an input graph and
its original demand list. One auxiliary distance table supports
all choices of root. -/
namespace DirectedFlowCutGap.DiscountDistanceHeight

open scoped NNReal NNRat ENNReal
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalClippedThresholdDistance (rows read)
open RationalPotentialDiscount (floorQ floor_cast)
open DiscountAuxiliaryGraph (complete costs price read_exact adjacent costs_eq)
open PotentialDiscountPaths (Arc)
variable {n : ℕ}

def height (A : Adjacency n) (D : List (Arc n)) (root i : Fin n) : ℚ≥0 :=
  read (rows (complete n) (costs A D)) root i

theorem start (A : Adjacency n) (D : List (Arc n)) (root : Fin n) :
    height A D root root = 0 := by
  have h := read_exact A D root root
  rw [edgeDistance_self] at h
  exact_mod_cast h

theorem bounded (A : Adjacency n) (D : List (Arc n)) (root i j : Fin n) :
    height A D root j ≤ height A D root i + price A D (i,j) := by
  have tri := edgeDistance_triangle (graph (complete n)) (weights (costs A D)) root i j
  have h := tri.trans (add_le_add le_rfl
    (edgeDistance_le_of_adj (weights (costs A D)) (adjacent n i j)))
  rw [← read_exact,← read_exact,costs_eq] at h
  unfold height
  exact_mod_cast h

theorem steps (A : Adjacency n) (D : List (Arc n)) (root : Fin n) (e : Arc n)
    (actual : e ∈ graphEdges (graph A)) :
    floorQ n + height A D root e.2 ≤ (n : ℚ≥0)⁻¹ + height A D root e.1 := by
  have edge : A[e.1.val][e.2.val] = true := (mem_graphEdges _ _).mp actual
  have rate : price A D (e.1,e.2) ≤ floorQ n := by
    simp only [price,edge,ite_true]
    split
    · exact zero_le
    · exact le_rfl
  have two : floorQ n + floorQ n = (n : ℚ≥0)⁻¹ := by
    rw [← NNRat.cast_inj (α:=ℝ≥0),NNRat.cast_add,floor_cast,← two_mul,
      VertexDiscountFamily.twice_floor,NNRat.cast_inv,NNRat.cast_natCast]
  calc
    _ ≤ floorQ n + (height A D root e.1 + floorQ n) :=
      add_le_add le_rfl ((bounded A D root e.1 e.2).trans (add_le_add le_rfl rate))
    _ = _ := by rw [← two]; ac_rfl

theorem ordered (A : Adjacency n) (D : List (Arc n)) (root : Fin n) (e : Arc n)
    (demand : e ∈ D) : height A D root e.1 ≤ height A D root e.2 := by
  have h := bounded A D root e.2 e.1
  simpa only [price,Prod.mk.eta,demand,ite_true,add_zero] using h

end DirectedFlowCutGap.DiscountDistanceHeight
