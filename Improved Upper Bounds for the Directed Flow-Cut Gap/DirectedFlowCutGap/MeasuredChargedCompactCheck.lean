import DirectedFlowCutGap.MeasuredKeyedCutCompaction
import DirectedFlowCutGap.MeasuredCheckedCompaction
import DirectedFlowCutGap.MeasuredGroupedAllowance

/-! Exact marginal checking with binary coordinates in the preceding
compaction. The compact row order is preserved. -/
namespace DirectedFlowCutGap.MeasuredChargedCompactCheck

open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)

variable {n : Nat}

private def finish (A : Adjacency n) (w : Weights n) (bound : Bits)
    (rows : List (GroupedCutRows n)) (prepFee : Nat) :
    Option (List (GroupedCutRows n)) × Nat :=
  if positive : 0 < rows.length then
    let reached := MeasuredGroupedAllowance.run A w rows positive bound
    (if reached.1 then some rows else none,prepFee+reached.2+8)
  else (none,prepFee+4)

def run (A : Adjacency n) (w : Weights n) (source : List (GroupedCutRows n)) (bound : Bits) :
    Option (List (GroupedCutRows n)) × Nat :=
  let prepared := MeasuredKeyedCutCompaction.runCharged source
  finish A w bound prepared.1 prepared.2

theorem run_value (A : Adjacency n) (w : Weights n) (source : List (GroupedCutRows n)) (bound : Bits) :
    (run A w source bound).1 = (DirectedFlowCutGap.MeasuredCheckedCompaction.run A w source bound).1 := by
  let charged := MeasuredKeyedCutCompaction.runCharged source
  let standard := MeasuredKeyedCutCompaction.run source
  change (finish A w bound charged.1 charged.2).1 = (finish A w bound standard.1 standard.2).1
  have same : charged.1 = standard.1 := MeasuredKeyedCutCompaction.runCharged_rows source
  rw [same]
  unfold finish
  split <;> rfl

theorem run_fee (A : Adjacency n) (w : Weights n) (source : List (GroupedCutRows n)) (bound : Bits) :
    (run A w source bound).2 ≤ (MeasuredCheckedCompaction.run A w source bound).2+
      (MeasuredKeyedCutCompaction.runCharged source).2 := by
  let charged := MeasuredKeyedCutCompaction.runCharged source
  let standard := MeasuredKeyedCutCompaction.run source
  change (finish A w bound charged.1 charged.2).2 ≤
    (finish A w bound standard.1 standard.2).2+charged.2
  rw [show charged.1 = standard.1 from MeasuredKeyedCutCompaction.runCharged_rows source]
  unfold finish
  split <;> dsimp only <;> omega

def budget (n slots width : Nat) : Nat :=
  MeasuredKeyedCutCompaction.chargedBudget n slots width+
    MeasuredGroupedAllowance.budget n (2*slots) (2*width+1)+8

theorem run_paid (A : Adjacency n) (w : Weights n) (source : List (GroupedCutRows n)) (bound : Bits)
    {width : Nat} (dimension : n.size ≤ width) (slots : source.length ≤ width) (word : bound.length ≤ width)
    (weights : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) :
    (run A w source bound).2 ≤ budget n source.length width := by
  let prepared := MeasuredKeyedCutCompaction.runCharged source
  have prep : prepared.2 ≤ MeasuredKeyedCutCompaction.chargedBudget n source.length width :=
    MeasuredKeyedCutCompaction.runCharged_paid source dimension
  have short : prepared.1.length ≤ 2*source.length := by
    change (MeasuredKeyedCutCompaction.runCharged source).1.length ≤ _
    rw [MeasuredKeyedCutCompaction.runCharged_rows]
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
  have inflate : width ≤ 2*width+1 := by omega
  have plenty : prepared.1.length ≤ 2*width+1 := short.trans (by omega)
  have lengthFields (s t : Fin n) : BinaryRational.StoredBounded w[s.val][t.val] (2*width+1) :=
    ⟨(weights s t).1.trans inflate,(weights s t).2.trans inflate⟩
  change (finish A w bound prepared.1 prepared.2).2 ≤ _
  unfold finish
  split
  · rename_i positive
    have checkedFee := (MeasuredGroupedAllowance.run_paid A w prepared.1 positive bound
      (dimension.trans inflate) (word.trans inflate) (by omega) plenty lengthFields).trans
        (MeasuredGroupedAllowance.budget_mono le_rfl short)
    exact Nat.add_le_add_right (Nat.add_le_add prep checkedFee) 8
  · unfold budget
    omega

def runWithMeasuredMarginal (A : Adjacency n) (w : Weights n)
    (source : List (GroupedCutRows n)) (bound : Bits) : Option (List (GroupedCutRows n)) × Nat :=
  let prepared := MeasuredKeyedCutCompaction.runCharged source
  if positive : 0 < prepared.1.length then
    let reached := MeasuredGroupedAllowance.runCharged A w prepared.1 positive bound
    (if reached.1 then some prepared.1 else none,prepared.2+reached.2+8)
  else (none,prepared.2+4)

theorem runWithMeasuredMarginal_value (A : Adjacency n) (w : Weights n)
    (source : List (GroupedCutRows n)) (bound : Bits) :
    (runWithMeasuredMarginal A w source bound).1 = (run A w source bound).1 := by
  unfold runWithMeasuredMarginal run finish
  dsimp only
  split <;> simp only [MeasuredGroupedAllowance.runCharged_value]

theorem runWithMeasuredMarginal_fee (A : Adjacency n) (w : Weights n)
    (source : List (GroupedCutRows n)) (bound : Bits) {width : Nat} (dimension : n.size ≤ width) :
    (runWithMeasuredMarginal A w source bound).2 ≤ (run A w source bound).2+
      MeasuredGroupedAllowance.gridBudget n width := by
  let prepared := MeasuredKeyedCutCompaction.runCharged source
  unfold runWithMeasuredMarginal run finish
  dsimp only
  split
  · rename_i positive
    have additional := MeasuredGroupedAllowance.runCharged_extra A w prepared.1 positive bound dimension
    have compared := Nat.add_le_add_left additional prepared.2
    simpa only [Nat.add_assoc,Nat.add_comm 8] using Nat.add_le_add_right compared 8
  · exact Nat.le_add_right _ _

private def finishPhysical (A : Adjacency n) (w : Weights n) (bound : Bits)
    (rows : List (GroupedCutRows n)) (prepFee : Nat) : Option (List (GroupedCutRows n)) × Nat :=
  if positive : 0 < rows.length then
    let reached := MeasuredGroupedAllowance.runPhysical A w rows positive bound
    (if reached.1 then some rows else none,prepFee+reached.2+8)
  else (none,prepFee+4)

def runPhysical (A : Adjacency n) (w : Weights n)
    (source : List (GroupedCutRows n)) (bound : Bits) : Option (List (GroupedCutRows n)) × Nat :=
  let prepared := MeasuredKeyedCutCompaction.runPhysical source
  finishPhysical A w bound prepared.1 prepared.2

theorem runPhysical_value (A : Adjacency n) (w : Weights n)
    (source : List (GroupedCutRows n)) (bound : Bits) :
    (runPhysical A w source bound).1 = (run A w source bound).1 := by
  let physical := MeasuredKeyedCutCompaction.runPhysical source
  let standard := MeasuredKeyedCutCompaction.runCharged source
  change (finishPhysical A w bound physical.1 physical.2).1 =
    (finish A w bound standard.1 standard.2).1
  have same : physical.1 = standard.1 := (MeasuredKeyedCutCompaction.runPhysical_rows source).trans
    (MeasuredKeyedCutCompaction.runCharged_rows source).symm
  rw [same]
  unfold finishPhysical finish
  split <;> simp only [MeasuredGroupedAllowance.runPhysical_value]

def physicalBudget (n slots width : Nat) : Nat :=
  MeasuredKeyedCutCompaction.physicalBudget n slots width+
    MeasuredGroupedAllowance.physicalBudget n (2*slots) (2*width+1)+8

private theorem physical_length (source : List (GroupedCutRows n)) :
    (MeasuredKeyedCutCompaction.runPhysical source).1.length ≤ 2*source.length := by
  let prepared := MeasuredKeyedCutCompaction.runPhysical source
  have order := MeasuredKeyedCutCompaction.run_perm source
  rw [← MeasuredKeyedCutCompaction.runPhysical_rows] at order
  let old := source.map GroupedCutRows.edges
  have lengthEq : prepared.1.length = (CompactUniformSupport.compact old).length := by
    simpa only [List.length_map] using order.length_eq
  change prepared.1.length ≤ _
  rw [lengthEq]
  by_cases positive : 0 < old.length
  · exact (CompactUniformSupport.compact_horizon old positive).2.trans
      (Nat.mul_le_mul_left 2 ((List.dedup_sublist old).length_le.trans_eq (List.length_map ..)))
  · have empty : old = [] := List.length_eq_zero_iff.mp (by omega)
    simp [empty,MeasuredQuotaRefinement.compact_flatMap]

theorem runPhysical_paid (A : Adjacency n) (w : Weights n)
    (source : List (GroupedCutRows n)) (bound : Bits)
    {width : Nat} (dimension : n.size ≤ width) (slots : source.length ≤ width) (word : bound.length ≤ width)
    (weights : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) :
    (runPhysical A w source bound).2 ≤ physicalBudget n source.length width := by
  let prepared := MeasuredKeyedCutCompaction.runPhysical source
  have prep : prepared.2 ≤ MeasuredKeyedCutCompaction.physicalBudget n source.length width :=
    MeasuredKeyedCutCompaction.runPhysical_paid source dimension
  have short : prepared.1.length ≤ 2*source.length := physical_length source
  have inflate : width ≤ 2*width+1 := by omega
  have plenty : prepared.1.length ≤ 2*width+1 := short.trans (by omega)
  have lengthFields (s t : Fin n) : BinaryRational.StoredBounded w[s.val][t.val] (2*width+1) :=
    ⟨(weights s t).1.trans inflate,(weights s t).2.trans inflate⟩
  change (finishPhysical A w bound prepared.1 prepared.2).2 ≤ _
  unfold finishPhysical
  split
  · rename_i positive
    have checkedFee := (MeasuredGroupedAllowance.runPhysical_paid A w prepared.1 positive bound
      (dimension.trans inflate) (word.trans inflate) (by omega) plenty lengthFields).trans
        (MeasuredGroupedAllowance.physicalBudget_mono le_rfl short)
    exact Nat.add_le_add_right (Nat.add_le_add prep checkedFee) 8
  · unfold physicalBudget
    omega

private def finishGraphFields
    (check : (rows : List (GroupedCutRows n)) → 0 < rows.length → Bool × Nat)
    (rows : List (GroupedCutRows n)) (prepFee : Nat) : Option (List (GroupedCutRows n)) × Nat :=
  if positive : 0 < rows.length then
    let reached := check rows positive
    (if reached.1 then some rows else none,prepFee+reached.2+8)
  else (none,prepFee+4)

def runWithStoredFields (A : Adjacency n) (w : Weights n)
    (source : List (GroupedCutRows n)) (bound : Bits) : Option (List (GroupedCutRows n)) × Nat :=
  let prepared := MeasuredKeyedCutCompaction.runPhysical source
  finishGraphFields (fun rows positive => MeasuredGroupedAllowance.runWithStoredFields A w rows positive bound)
    prepared.1 prepared.2

def runWithFlatFields (A : Adjacency n) (w : Vector BinaryRational.Fraction (n*n))
    (source : List (GroupedCutRows n)) (bound : Bits) : Option (List (GroupedCutRows n)) × Nat :=
  let prepared := MeasuredKeyedCutCompaction.runPhysical source
  finishGraphFields (fun rows positive => MeasuredGroupedAllowance.runWithFlatFields A w rows positive bound)
    prepared.1 prepared.2

def runWithReadyFields (store : PhysicalAllowanceFields.Store)
    (source : List (GroupedCutRows n)) (bound : Bits) : Option (List (GroupedCutRows n)) × Nat :=
  let prepared := MeasuredKeyedCutCompaction.runPhysical source
  finishGraphFields (fun rows positive => MeasuredGroupedAllowance.runWithReadyFields store rows positive bound)
    prepared.1 prepared.2

theorem runWithReadyFields_refines (A : Adjacency n) (w : Vector BinaryRational.Fraction (n*n))
    (source : List (GroupedCutRows n)) (bound : Bits) :
    let store := (PhysicalAllowanceFields.prepareFlat A w).1
    (runWithReadyFields store source bound).1 = (runWithFlatFields A w source bound).1 ∧
      (runWithReadyFields store source bound).2 ≤ (runWithFlatFields A w source bound).2 := by
  unfold runWithReadyFields runWithFlatFields finishGraphFields
  dsimp only
  by_cases positive : 0 < (MeasuredKeyedCutCompaction.runPhysical source).1.length
  · simp only [dite_eq_left positive]
    obtain ⟨same,paid⟩ := MeasuredGroupedAllowance.runWithReadyFields_refines A w _ positive bound
    rw [same]
    constructor
    · rfl
    · omega
  · simp only [dite_eq_right positive,true_and,le_rfl]

theorem runWithFlatFields_refines (A : Adjacency n) (w : Weights n)
    (source : List (GroupedCutRows n)) (bound : Bits) :
    (runWithFlatFields A w.flatten source bound).1 = (runWithStoredFields A w source bound).1 ∧
      (runWithFlatFields A w.flatten source bound).2 ≤ (runWithStoredFields A w source bound).2 := by
  unfold runWithFlatFields runWithStoredFields finishGraphFields
  dsimp only
  by_cases positive : 0 < (MeasuredKeyedCutCompaction.runPhysical source).1.length
  · simp only [dite_eq_left positive]
    obtain ⟨same,fee⟩ := MeasuredGroupedAllowance.runWithFlatFields_refines A w _ positive bound
    rw [same]
    exact ⟨rfl,Nat.add_le_add_right (Nat.add_le_add_left fee _) _⟩
  · simp only [dite_eq_right positive,true_and,le_rfl]

theorem runWithStoredFields_value (A : Adjacency n) (w : Weights n)
    (source : List (GroupedCutRows n)) (bound : Bits) :
    (runWithStoredFields A w source bound).1 = (runPhysical A w source bound).1 := by
  unfold runWithStoredFields runPhysical finishGraphFields finishPhysical
  dsimp only
  split <;> simp only [MeasuredGroupedAllowance.runWithStoredFields_value,MeasuredGroupedAllowance.runPhysical_value]

def storedFieldsBudget (n slots width : Nat) : Nat :=
  MeasuredKeyedCutCompaction.physicalBudget n slots width+
    MeasuredGroupedAllowance.storedFieldsBudget n (2*slots) (2*width+1)+8

theorem runWithStoredFields_paid (A : Adjacency n) (w : Weights n)
    (source : List (GroupedCutRows n)) (bound : Bits)
    {width : Nat} (dimension : n.size ≤ width) (slots : source.length ≤ width) (word : bound.length ≤ width)
    (weights : ∀ s t : Fin n, BinaryRational.StoredBounded w[s.val][t.val] width) :
    (runWithStoredFields A w source bound).2 ≤ storedFieldsBudget n source.length width := by
  let prepared := MeasuredKeyedCutCompaction.runPhysical source
  have prep : prepared.2 ≤ MeasuredKeyedCutCompaction.physicalBudget n source.length width :=
    MeasuredKeyedCutCompaction.runPhysical_paid source dimension
  have short : prepared.1.length ≤ 2*source.length := physical_length source
  have inflate : width ≤ 2*width+1 := by omega
  have plenty : prepared.1.length ≤ 2*width+1 := short.trans (by omega)
  have lengthFields (s t : Fin n) : BinaryRational.StoredBounded w[s.val][t.val] (2*width+1) :=
    ⟨(weights s t).1.trans inflate,(weights s t).2.trans inflate⟩
  change (finishGraphFields (fun rows positive => MeasuredGroupedAllowance.runWithStoredFields A w rows positive bound)
    prepared.1 prepared.2).2 ≤ _
  unfold finishGraphFields
  split
  · rename_i positive
    have checkedFee := (MeasuredGroupedAllowance.runWithStoredFields_paid A w prepared.1 positive bound
      (dimension.trans inflate) (word.trans inflate) (by omega) plenty lengthFields).trans
        (MeasuredGroupedAllowance.storedFieldsBudget_mono le_rfl short)
    exact Nat.add_le_add_right (Nat.add_le_add prep checkedFee) 8
  · unfold storedFieldsBudget
    omega

end DirectedFlowCutGap.MeasuredChargedCompactCheck
