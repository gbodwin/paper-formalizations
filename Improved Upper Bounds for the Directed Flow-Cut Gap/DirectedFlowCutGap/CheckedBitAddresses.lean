import DirectedFlowCutGap.BitIndexedRecords
import DirectedFlowCutGap.CheckedDispatchWidths

namespace DirectedFlowCutGap.CheckedBitAddresses

open DispatchCore BinaryArithmetic

/-- At every supplied fuel from the empty start, a reached register can
be read through a binary index of bounded width. -/
theorem register_read {slots threshold : Nat} (program : Fin slots → Instruction slots)
    (positive : 0 < threshold) (fuel : Nat) (pc : Fin slots) (source : Bits) (key : Register) :
    let reached := CheckedCompactDispatch.run program threshold fuel (initial pc source)
    let address := reached.state.registers.get key
    let checked := BitIndexedRecords.read reached.state.heap.toList address.bits
    checked.1 = reached.state.heap[address]? ∧
      checked.2 ≤ BitIndexedRecords.scanBound fuel fuel.size := by
  let reached := CheckedCompactDispatch.run program threshold fuel (initial pc source)
  let address := reached.state.registers.get key
  have state := CheckedDispatchWidths.initial_addresses program positive fuel pc source
  have addressFit : address ≤ fuel := Nat.le_of_lt_succ (state.1 key)
  have heapFit : reached.state.heap.size ≤ fuel :=
    (CheckedCompactFootprint.initial_run_space program threshold fuel pc source).1
  obtain ⟨value,cost⟩ := BitIndexedRecords.natural_read reached.state.heap addressFit
  refine ⟨value,cost.trans ?_⟩
  unfold BitIndexedRecords.scanBound
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right heapFit 1)

/-- The same bound applies to replacing a cell via a reached register. -/
theorem register_write {slots threshold : Nat} (program : Fin slots → Instruction slots)
    (positive : 0 < threshold) (fuel : Nat) (pc : Fin slots) (source : Bits) (key : Register) (cell : Cell) :
    let reached := CheckedCompactDispatch.run program threshold fuel (initial pc source)
    let address := reached.state.registers.get key
    let checked := BitIndexedRecords.write reached.state.heap.toList address.bits cell
    checked.1 = (reached.state.heap.setIfInBounds address cell).toList ∧
      checked.2 ≤ BitIndexedRecords.scanBound fuel fuel.size := by
  let reached := CheckedCompactDispatch.run program threshold fuel (initial pc source)
  let address := reached.state.registers.get key
  have state := CheckedDispatchWidths.initial_addresses program positive fuel pc source
  have addressFit : address ≤ fuel := Nat.le_of_lt_succ (state.1 key)
  have heapFit : reached.state.heap.size ≤ fuel :=
    (CheckedCompactFootprint.initial_run_space program threshold fuel pc source).1
  obtain ⟨value,cost⟩ := BitIndexedRecords.natural_write reached.state.heap addressFit cell
  refine ⟨value,cost.trans ?_⟩
  unfold BitIndexedRecords.scanBound
  exact Nat.mul_le_mul_right _ (Nat.add_le_add_right heapFit 1)

end DirectedFlowCutGap.CheckedBitAddresses
