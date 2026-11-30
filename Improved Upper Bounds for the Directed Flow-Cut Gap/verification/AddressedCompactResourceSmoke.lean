import DirectedFlowCutGap.AddressedCompactResourcePolynomial

open DirectedFlowCutGap BinaryArithmetic ImmutableReferenceSimulation

private def program : Program 8 := fun pc =>
  match pc.val with
  | 0 => .request .r0 1
  | 1 => .make .r1 (.pair .r0 .r0) 2
  | 2 => .field .r2 .r1 true 3
  | 3 => .call 4 5 .r3
  | 4 => .ret .r2
  | 5 => .emit .r3 6
  | _ => .halt

def main : IO Unit := do
  let initial := (AddressedCompactExecution.start (0 : Fin 8) [true,false]).1
  let some run := AddressedCompactExecution.execute program 6 initial |
    throw (IO.userError "the metered compact controller did not finish")
  let some (extent,_) := AddressedRetainedExtent.read run.state.physical |
    throw (IO.userError "the metered compact controller lost its stored extent")
  let records := AddressedCompactResourcePolynomial.recordLimit initial.physical.records 0 0 1 0 6
  let work := AddressedCompactResourcePolynomial.runLimit 8 initial.physical.records 0 0 1 0 6
  unless decide (run.events = [.request true,.emit true]) && run.state.physical.source == [false] &&
      run.state.pc == 6 && run.state.stack.isEmpty && value extent == 6 &&
      run.state.physical.heap.take initial.physical.heap.length == initial.physical.heap &&
      decide (extent.length ≤ 3*(6+1) ∧ run.state.physical.records ≤ records ∧ 0 < run.operations ∧ run.operations ≤ work) do
    throw (IO.userError "the compact controller changed its trace or exceeded its measured bounds")
  IO.println "PASS complete compact run preserves its physical prefix and literal events within the extent, record and work caps"
