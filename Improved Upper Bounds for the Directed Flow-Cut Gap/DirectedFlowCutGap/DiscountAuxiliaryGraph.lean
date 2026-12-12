import DirectedFlowCutGap.RationalPotentialDiscount

/-! Reverse every original demand at zero cost. Original arcs have
cost at most 1/(2n). Unit-cost completion makes every auxiliary
distance finite without disturbing either type of inequality. -/
namespace DirectedFlowCutGap.DiscountAuxiliaryGraph

open scoped NNReal NNRat ENNReal
open BinaryFractionalWalkOracle (Adjacency graph decodeCost)
open RationalEdgeThresholds (Weights weights cost demands_iff)
open RationalClippedThresholdDistance (rows read read_eq thresholdDemands_eq)
open RationalPotentialDiscount (floorQ floor_cast)
open VertexDiscountPaths (floorAt floor_le_one)
open PotentialDiscountPaths (Arc)
variable {n : ℕ}

def complete (n : ℕ) : Adjacency n := Vector.replicate n (Vector.replicate n true)

def price (A : Adjacency n) (D : List (Arc n)) (e : Arc n) : ℚ≥0 :=
  if (e.2,e.1) ∈ D then 0 else if A[e.1.val][e.2.val] then floorQ n else 1

def costs (A : Adjacency n) (D : List (Arc n)) : Weights n :=
  Vector.ofFn fun i => Vector.ofFn fun j =>
    (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat (price A D (i,j)))).1

theorem costs_eq (A : Adjacency n) (D : List (Arc n)) (e : Arc n) :
    weights (costs A D) e = (price A D e : ℝ≥0) := by
  obtain ⟨i,j⟩ := e
  simp [weights,costs,decodeCost,cost,BinaryRawRational.encode_eq]

theorem adjacent (n : ℕ) (i j : Fin n) : (graph (complete n)).Adj i j := by
  change (complete n)[i.val][j.val] = true
  simp [complete]

theorem price_le (A : Adjacency n) (D : List (Arc n)) (e : Arc n) :
    weights (costs A D) e ≤ 1 := by
  rw [costs_eq,price]
  split
  · simp
  · split
    · rw [floor_cast]
      exact floor_le_one (Nat.zero_lt_of_lt e.1.isLt)
    · simp

theorem read_exact (A : Adjacency n) (D : List (Arc n)) (i j : Fin n) :
    ((read (rows (complete n) (costs A D)) i j : ℝ≥0) : ℝ≥0∞) =
      edgeDistance (graph (complete n)) (weights (costs A D)) i j := by
  have le : edgeDistance (graph (complete n)) (weights (costs A D)) i j ≤ 1 :=
    (edgeDistance_le_of_adj _ (adjacent n i j)).trans
      (by exact_mod_cast price_le A D (i,j))
  have eq := RationalSparsestEdgeDistances.distance_exact (complete n) (costs A D) (i,j)
  dsimp only at eq
  rw [read_eq,RationalClippedThresholdDistance.distance,← eq]
  rw [← eq] at le
  cases result : RationalSparsestEdgeDistances.distance (complete n) (costs A D) (i,j) with
  | none =>
    rw [result] at le
    exact (not_le_of_gt ENNReal.one_lt_top le).elim
  | some r =>
    rw [result] at le
    change (((min 1 r : ℚ≥0) : ℝ≥0) : ℝ≥0∞) = ((r : ℝ≥0) : ℝ≥0∞)
    have hr : r ≤ 1 := by
      change ((r : ℝ≥0) : ℝ≥0∞) ≤ 1 at le
      exact_mod_cast le
    rw [min_eq_right hr]

end DirectedFlowCutGap.DiscountAuxiliaryGraph
