import DirectedFlowCutGap.MeasuredComputedAllowance
import DirectedFlowCutGap.MeasuredOrientedFamilyWire

/-! Compute the exact allowance of the chosen uniform family from a literal
graph frame, reusing its parsed rational fields and prepared cut rows. -/
namespace DirectedFlowCutGap.ComputedGroupedAllowanceWire

open BinaryArithmetic (Bits value)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open MeasuredOrientedFamilyWire (familyWithGraphOnSource familyWithGraphOnSource_some
  familyWithGraphOnSource_none familyWithGraphOnSource_paid)

def compute (source : Bits) : Option Bits × Nat :=
  let ready := familyWithGraphOnSource source
  match ready.1 with
  | none => (none,ready.2+4)
  | some ⟨_,A,w,cuts⟩ =>
    if positive : 0 < cuts.length then
      let result := MeasuredComputedAllowance.run A w cuts positive
      (some result.1,ready.2+result.2+8)
    else (none,ready.2+4)

private theorem source_result {source : Bits} {n : Nat} {A : Adjacency n} {w : Weights n}
    (parsed : MeasuredRescaleWire.unpack source = some ⟨n,A,w⟩) :
    ∃ cuts : List (GroupedCutRows n), (familyWithGraphOnSource source).1 = some ⟨n,A,w,cuts⟩ ∧
      cuts.map GroupedCutRows.edges = TwoSidedGroupedDistanceCover.family A w ∧ 0 < cuts.length := by
  obtain ⟨cuts,ready,same⟩ := familyWithGraphOnSource_some parsed
  have length : cuts.length = (TwoSidedGroupedDistanceCover.family A w).length := by
    simpa only [List.length_map] using congrArg List.length same
  exact ⟨cuts,ready,same,length ▸ (TwoSidedGroupedDistanceCover.family_spec A w).1⟩

theorem compute_value (source : Bits) :
    (compute source).1.map value = (MeasuredRescaleWire.unpack source).map fun ⟨_,A,w⟩ =>
      ActualGroupedMarginal.allowance A w := by
  cases parsed : MeasuredRescaleWire.unpack source with
  | none => simp [compute,familyWithGraphOnSource_none parsed]
  | some graph =>
    obtain ⟨n,A,w⟩ := graph
    obtain ⟨cuts,ready,same,positive⟩ := source_result parsed
    have result := MeasuredComputedAllowance.run_value A w cuts positive same
    simp [compute,ready,positive,result]

private theorem family_length {n : Nat} (A : Adjacency n) (w : Weights n) :
    (TwoSidedGroupedDistanceCover.family A w).length ≤ 2*(n*n+1) := by
  have sources : DistancePotentialCover.sourceCount A w ≤ n := by
    unfold DistancePotentialCover.sourceCount
    exact (List.length_filter_le _ _).trans_eq List.length_finRange
  have groups := (TwoSidedGroupedDistanceCover.orientationCount_le_endpoints A w).trans
    ((min_le_left _ _).trans sources)
  exact (TwoSidedGroupedDistanceCover.family_spec A w).2.1.trans
    (Nat.mul_le_mul_left 2 (Nat.add_le_add_right (Nat.mul_le_mul_right n groups) 1))

private def width (source : Nat) : Nat := 2*(source*source+1)+source+1

def budget (source : Nat) : Nat :=
  (MeasuredOrientedFamilyWire.familyBudget source+8)+
    MeasuredComputedAllowance.budget source (2*(source*source+1)) (width source)+8

theorem compute_paid (source : Bits) : (compute source).2 ≤ budget source.length := by
  have familyFee := familyWithGraphOnSource_paid source
  cases parsed : MeasuredRescaleWire.unpack source with
  | none =>
    simp only [compute,familyWithGraphOnSource_none parsed]
    unfold budget
    omega
  | some formula =>
    obtain ⟨n,A,w⟩ := formula
    obtain ⟨cuts,ready,same,positive⟩ := source_result parsed
    have length : cuts.length = (TwoSidedGroupedDistanceCover.family A w).length := by
      simpa only [List.length_map] using congrArg List.length same
    obtain ⟨vertices,rawFields⟩ := MeasuredRescaleWire.unpack_fields parsed
    have short : cuts.length ≤ 2*(source.length*source.length+1) := by
      rw [length]
      exact (family_length A w).trans (by gcongr)
    have size : n.size ≤ width source.length := (BinaryNaturalOperations.size_le_self n).trans
      (vertices.trans (by unfold width; omega))
    have enough : cuts.length ≤ width source.length := short.trans (by unfold width; omega)
    have lengths (s t : Fin n) : BinaryRational.StoredBounded w[s.val][t.val] (width source.length) :=
      ⟨(rawFields s t).1.trans (by unfold width; omega),
        (rawFields s t).2.trans (by unfold width; omega)⟩
    have fees := (MeasuredComputedAllowance.run_paid A w cuts positive size enough lengths).trans
      (MeasuredComputedAllowance.budget_mono vertices short)
    have paid := Nat.add_le_add_right (Nat.add_le_add familyFee fees) 8
    simpa [compute,ready,positive,budget] using paid

end DirectedFlowCutGap.ComputedGroupedAllowanceWire
