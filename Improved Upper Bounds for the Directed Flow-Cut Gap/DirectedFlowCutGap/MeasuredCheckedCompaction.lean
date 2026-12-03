import DirectedFlowCutGap.MeasuredKeyedCutCompaction
import DirectedFlowCutGap.MeasuredGroupedAllowance
import DirectedFlowCutGap.CompactGroupedSupport

/-! Charge the compact-family construction and its exact marginal check
while retaining the actual rows for subsequent sampling. -/
namespace DirectedFlowCutGap.MeasuredCheckedCompaction

open scoped NNReal
open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)

variable {n : Nat}

def run (A : Adjacency n) (w : Weights n) (source : List (GroupedCutRows n)) (bound : Bits) :
    Option (List (GroupedCutRows n)) × Nat :=
  let prepared := MeasuredKeyedCutCompaction.run source
  if positive : 0 < prepared.1.length then
    let reached := MeasuredGroupedAllowance.run A w prepared.1 positive bound
    (if reached.1 then some prepared.1 else none,prepared.2+reached.2+8)
  else (none,prepared.2+4)

private theorem capped (source : List (GroupedCutRows n)) :
    (MeasuredKeyedCutCompaction.run source).1.length ≤ 2*source.length := by
  let old := source.map GroupedCutRows.edges
  have lengthEq : (MeasuredKeyedCutCompaction.run source).1.length =
      (CompactUniformSupport.compact old).length := by
    simpa only [List.length_map] using (MeasuredKeyedCutCompaction.run_perm source).length_eq
  rw [lengthEq]
  by_cases positive : 0 < old.length
  · exact (CompactUniformSupport.compact_horizon old positive).2.trans
      (Nat.mul_le_mul_left 2 ((List.dedup_sublist old).length_le.trans_eq (List.length_map ..)))
  · have empty : old = [] := List.length_eq_zero_iff.mp (by omega)
    simp [empty,MeasuredQuotaRefinement.compact_flatMap]

theorem run_spec (A : Adjacency n) (w : Weights n) (source : List (GroupedCutRows n)) (bound : Bits)
    {cuts : List (GroupedCutRows n)}
    (same : source.map GroupedCutRows.edges = TwoSidedGroupedDistanceCover.family A w)
    (returned : (run A w source bound).1 = some cuts) :
    0 < cuts.length ∧ cuts.length ≤ 2*(TwoSidedGroupedDistanceCover.family A w).dedup.length ∧
      (∀ X ∈ cuts.map GroupedCutRows.edges, X ⊆ graphEdges (graph A) ∧
        IsIntegralEdgeCut (graph A) X (edgeThresholdDemands (graph A) (weights w))) ∧
      ∀ e ∈ graphEdges (graph A), (((cuts.map GroupedCutRows.edges).countP (fun X => decide (e ∈ X))) : ℝ≥0) ≤
        cuts.length*(value bound : ℝ≥0)*weights w e := by
  let prepared := MeasuredKeyedCutCompaction.run source
  change (if positive : 0 < prepared.1.length then
      let reached := MeasuredGroupedAllowance.run A w prepared.1 positive bound
      (if reached.1 then some prepared.1 else none,prepared.2+reached.2+8)
    else (none,prepared.2+4)).1 = some cuts at returned
  by_cases positive : 0 < prepared.1.length
  · by_cases allArcs : (MeasuredGroupedAllowance.run A w prepared.1 positive bound).1 = true
    · have chosen : prepared.1 = cuts := by simpa [positive,allArcs] using returned
      have order := MeasuredKeyedCutCompaction.run_perm source
      rw [same] at order
      change (prepared.1.map GroupedCutRows.edges).Perm (CompactGroupedSupport.family A w) at order
      have size : prepared.1.length = (CompactGroupedSupport.family A w).length := by
        simpa only [List.length_map] using order.length_eq
      obtain ⟨_,short,valid⟩ := CompactGroupedSupport.family_spec A w
      rw [← chosen]
      exact ⟨positive,size.trans_le short,fun X chosen => valid X (order.mem_iff.mp chosen),
        (MeasuredGroupedAllowance.run_value A w prepared.1 positive bound).mp allArcs⟩
    · simp [positive,allArcs] at returned
  · simp [positive] at returned

def budget (n slots width : Nat) : Nat :=
  MeasuredKeyedCutCompaction.budget n slots width+
    MeasuredGroupedAllowance.budget n (2*slots) (2*width+1)+8

theorem run_paid (A : Adjacency n) (w : Weights n) (source : List (GroupedCutRows n)) (bound : Bits)
    {width : Nat} (dimension : n.size ≤ width) (slots : source.length ≤ width) (word : bound.length ≤ width)
    (weights : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) :
    (run A w source bound).2 ≤ budget n source.length width := by
  let prepared := MeasuredKeyedCutCompaction.run source
  have prep := MeasuredKeyedCutCompaction.run_paid source dimension
  have short : prepared.1.length ≤ 2*source.length := capped source
  have inflate : width ≤ 2*width+1 := by omega
  have plenty : prepared.1.length ≤ 2*width+1 := short.trans (by omega)
  have lengthFields (s t : Fin n) : BinaryRational.StoredBounded w[s.val][t.val] (2*width+1) :=
    ⟨(weights s t).1.trans inflate,(weights s t).2.trans inflate⟩
  unfold run
  dsimp only
  split
  · rename_i positive
    have checkedFee := (MeasuredGroupedAllowance.run_paid A w prepared.1 positive bound
      (dimension.trans inflate) (word.trans inflate) (by omega) plenty lengthFields).trans
        (MeasuredGroupedAllowance.budget_mono le_rfl short)
    exact Nat.add_le_add_right (Nat.add_le_add prep checkedFee) 8
  · unfold budget
    omega

end DirectedFlowCutGap.MeasuredCheckedCompaction
