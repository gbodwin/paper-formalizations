import DirectedFlowCutGap.CompactGroupedSupport
import DirectedFlowCutGap.MeasuredGroupedAllowance

/-! Check the compressed list itself, to avoid spending the worst-case
factor-two allowance when the actual frequencies are better. -/
namespace DirectedFlowCutGap.CheckedCompactGroupedSupport

open scoped NNReal
open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open CompactGroupedSupport (family family_spec)

variable {n : Nat}

private def rows (cuts : List (Finset (Fin n × Fin n))) : List (GroupedCutRows n) :=
  cuts.map fun cut => GroupedCutRows.select (fun e => decide (e ∈ cut))

private theorem rows_value (cuts : List (Finset (Fin n × Fin n))) :
    (rows cuts).map GroupedCutRows.edges = cuts := by
  induction cuts with
  | nil => rfl
  | cons cut rest ih =>
    simp only [rows,List.map_cons,List.cons.injEq] at ih ⊢
    refine ⟨?_,ih⟩
    ext e
    simp [GroupedCutRows.select_mem]

private def checkCuts (A : Adjacency n) (w : Weights n)
    (cuts : List (Finset (Fin n × Fin n))) (positive : 0 < cuts.length) (bound : Bits) : Bool :=
  (MeasuredGroupedAllowance.run A w (rows cuts) (by
    simpa only [rows,List.length_map] using positive) bound).1

/-- Test the reweighted family at the supplied bound. -/
def check (A : Adjacency n) (w : Weights n) (bound : Bits) : Bool :=
  checkCuts A w (family A w) (family_spec A w).1 bound

theorem check_value (A : Adjacency n) (w : Weights n) (bound : Bits) :
    check A w bound = true ↔
      ∀ e ∈ graphEdges (graph A), ((family A w).countP (fun X => decide (e ∈ X)) : ℝ≥0) ≤
        (family A w).length*(value bound : ℝ≥0)*weights w e := by
  rw [check,checkCuts,MeasuredGroupedAllowance.run_value,rows_value]
  simp only [rows,List.length_map]

def checked (A : Adjacency n) (w : Weights n) (bound : Bits) :
    Option (List (Finset (Fin n × Fin n))) :=
  if check A w bound then some (family A w) else none

def checkedFromCuts (A : Adjacency n) (w : Weights n)
    (original : List (Finset (Fin n × Fin n))) (positive : 0 < original.length) (bound : Bits) :
    Option (List (Finset (Fin n × Fin n))) :=
  let compact := CompactUniformSupport.compact original
  if checkCuts A w compact (CompactUniformSupport.compact_nonempty original positive) bound then
    some compact
  else none

theorem checkedFromCuts_eq (A : Adjacency n) (w : Weights n)
    (original : List (Finset (Fin n × Fin n))) (positive : 0 < original.length) (bound : Bits)
    (same : original = TwoSidedGroupedDistanceCover.family A w) :
    checkedFromCuts A w original positive bound = checked A w bound := by
  subst original
  rfl

theorem checked_spec (A : Adjacency n) (w : Weights n) (bound : Bits)
    {cuts : List (Finset (Fin n × Fin n))} (result : checked A w bound = some cuts) :
    0 < cuts.length ∧ cuts.length ≤ 2*(TwoSidedGroupedDistanceCover.family A w).dedup.length ∧
      (∀ X ∈ cuts, X ⊆ graphEdges (graph A) ∧ IsIntegralEdgeCut (graph A) X
        (edgeThresholdDemands (graph A) (weights w))) ∧
      ∀ e ∈ graphEdges (graph A), (cuts.countP (fun X => decide (e ∈ X)) : ℝ≥0) ≤
        cuts.length*(value bound : ℝ≥0)*weights w e := by
  unfold checked at result
  split at result
  · rename_i accepted
    obtain rfl := Option.some.inj result
    obtain ⟨positive,short,valid⟩ := family_spec A w
    exact ⟨positive,short,valid,(check_value A w bound).mp accepted⟩
  · contradiction

theorem checked_linear_original (A : Adjacency n) (w : Weights n) (bound : Bits)
    {cuts : List (Finset (Fin n × Fin n))} (result : checked A w bound = some cuts)
    (support : (TwoSidedGroupedDistanceCover.family A w).dedup.length ≤ n)
    (fits : value bound ≤ ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))) :
    0 < cuts.length ∧ cuts.length ≤ 2*n ∧
      (∀ X ∈ cuts, X ⊆ graphEdges (graph A) ∧ IsIntegralEdgeCut (graph A) X
        (edgeThresholdDemands (graph A) (weights w))) ∧
      ∀ e ∈ graphEdges (graph A), (cuts.countP (fun X => decide (e ∈ X)) : ℝ≥0) ≤
        cuts.length*(ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) : ℝ≥0)*weights w e := by
  obtain ⟨positive,short,valid,marginal⟩ := checked_spec A w bound result
  refine ⟨positive,short.trans (Nat.mul_le_mul_left 2 support),valid,fun e actual => ?_⟩
  have lifted : (value bound : ℝ≥0) ≤ ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w)) :=
    by exact_mod_cast fits
  exact (marginal e actual).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left lifted bot_le) bot_le)

end DirectedFlowCutGap.CheckedCompactGroupedSupport
