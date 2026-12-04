import DirectedFlowCutGap.WeightedTriangleConflict
import DirectedFlowCutGap.RationalInstanceEdgeFactor

/-! Exact integer factor on the directed three-cycle with actual weights
in the half-to-unit interval. The branch reads three original weights. -/
namespace DirectedFlowCutGap.RationalWeightedTriangleFactor

open scoped NNReal NNRat BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (originalWeight originalWeight_eq)
open RationalInstanceEdgeFactor (least least_valid least_le_of_factor emptyCutAccepted_zero emptyCutAccepted_iff)

/-- Orientation `0 → 1 → 2 → 0`. -/
def triangle : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[true,false,false]]

private def triangleEdges : List (Fin 3 × Fin 3) := [(0,1),(1,2),(2,0)]

private theorem triangle_arcs : graphEdges (graph triangle) =
    ({(0,1),(1,2),(2,0)} : Finset (Fin 3 × Fin 3)) := by
  ext ⟨u,v⟩
  rw [mem_graphEdges]
  fin_cases u <;> fin_cases v <;> decide

private theorem mem_triangleEdges (e : Fin 3 × Fin 3) :
    e ∈ triangleEdges ↔ e ∈ graphEdges (graph triangle) := by
  rw [triangle_arcs]
  simp [triangleEdges]

private def acceptedWeights (w : Weights 3) : Bool :=
  triangleEdges.all fun e =>
    let q := originalWeight triangle w e
    decide (1 / 2 ≤ q ∧ q < 1)

private def totalQ (w : Weights 3) : ℚ≥0 :=
  originalWeight triangle w (0,1) + originalWeight triangle w (1,2) + originalWeight triangle w (2,0)

private theorem weight_cast (w : Weights 3) (e : Fin 3 × Fin 3)
    (actual : e ∈ graphEdges (graph triangle)) :
    (originalWeight triangle w e : ℝ≥0) = weights w e := by
  rw [originalWeight_eq, actualEdgeWeight_of_adj _ _ ((mem_graphEdges _ _).mp actual)]

private theorem guard_spec (w : Weights 3) (accept : acceptedWeights w = true) :
    (∀ e ∈ graphEdges (graph triangle), (1 / 2 : ℝ≥0) ≤ weights w e) ∧
      (∀ e ∈ graphEdges (graph triangle), weights w e < 1) := by
  simp only [acceptedWeights, List.all_eq_true, decide_eq_true_eq, mem_triangleEdges] at accept
  constructor
  · intro e actual
    rw [← weight_cast w e actual]
    have bound : (((1 / 2 : ℚ≥0) : ℝ≥0)) ≤ (originalWeight triangle w e : ℝ≥0) :=
      NNRat.cast_le.mpr ((accept e actual).1)
    simpa only [NNRat.cast_div, NNRat.cast_one, NNRat.cast_ofNat] using bound
  · intro e actual
    rw [← weight_cast w e actual]
    have bound := (accept e actual).2
    exact_mod_cast bound

private theorem totalQ_cast (w : Weights 3) :
    (totalQ w : ℝ≥0) = totalEdgeWeight (graph triangle) (weights w) := by
  unfold totalQ totalEdgeWeight
  push_cast
  rw [weight_cast w (0,1) (by simp [triangle_arcs]),
      weight_cast w (1,2) (by simp [triangle_arcs]),
      weight_cast w (2,0) (by simp [triangle_arcs]), triangle_arcs]
  norm_num [Finset.sum_insert, add_assoc]

/-- The exact least integer factor is selected by comparing the original
total with two once the three weights meet the guard. -/
def evaluate (w : Weights 3) : Option ℕ :=
  if acceptedWeights w then some (if 2 ≤ totalQ w then 1 else 2) else none

theorem evaluate_spec (w : Weights 3) {k : ℕ} (result : evaluate w = some k) : least triangle w = k := by
  unfold evaluate at result
  split at result
  · rename_i accept
    obtain ⟨half, subunit⟩ := guard_spec w accept
    have factorOne := WeightedTriangleConflict.cycle_factor_one_iff (graph triangle) (weights w)
      (show (0 : Fin 3) ≠ 1 by decide) (show (1 : Fin 3) ≠ 2 by decide)
      (show (2 : Fin 3) ≠ 0 by decide) triangle_arcs half subunit
    have noDirect : ¬ (graph triangle).Adj 0 2 := by decide
    have demand := WeightedTriangleConflict.demand_of_distinct_no_direct (graph triangle) (weights w) half
      (show (0 : Fin 3) ≠ 2 by decide) noDirect
    have positive : 1 ≤ least triangle w := Nat.one_le_iff_ne_zero.mpr fun zero => by
      have empty := (emptyCutAccepted_iff triangle w).mp ((emptyCutAccepted_zero triangle w).mpr zero)
      have cuts := empty 0 2 demand
      have first : (graph triangle).Adj 0 1 := by decide
      have second : (graph triangle).Adj 1 2 := by decide
      exact (edgeCutsPair_iff_no_deleted_walk _ _ _ _).mp cuts
        ⟨.cons ⟨first, by simp⟩ (.cons ⟨second, by simp⟩ (.refl 2))⟩
    split at result
    · rename_i enough
      cases result
      have enoughReal : (2 : ℝ≥0) ≤ (totalQ w : ℝ≥0) := by exact_mod_cast enough
      rw [totalQ_cast] at enoughReal
      have valid : HasEdgeRoundingFactor (graph triangle) (weights w) (1 : ℕ) := by
        simpa only [Nat.cast_one] using factorOne.mpr enoughReal
      exact le_antisymm (least_le_of_factor triangle w 1 valid) positive
    · rename_i small
      cases result
      have tooSmall : ¬ (2 : ℝ≥0) ≤ totalEdgeWeight (graph triangle) (weights w) := by
        rw [← totalQ_cast]
        intro enough
        exact small (by exact_mod_cast enough)
      have valid : HasEdgeRoundingFactor (graph triangle) (weights w) (2 : ℕ) := by
        simpa only [Nat.cast_ofNat] using WeightedTriangleConflict.factor_two_of_half_le (graph triangle) (weights w) half
      have upper := least_le_of_factor triangle w 2 valid
      have notOne : least triangle w ≠ 1 := by
        intro eq
        have original := least_valid triangle w
        rw [eq, Nat.cast_one] at original
        exact tooSmall (factorOne.mp original)
      omega
  · cases result

end DirectedFlowCutGap.RationalWeightedTriangleFactor
