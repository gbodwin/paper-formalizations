import DirectedFlowCutGap.AddressedCachedBootstrap

open DirectedFlowCutGap
open BinaryArithmetic ImmutableReferenceSimulation

private def singleRequest : Program 2 := fun pc =>
  if pc.val = 0 then .request .r0 1 else .halt

def main : IO Unit := do
  let suffix : Bits := [false,true]
  let raw : Bits := true::suffix
  let first := AddressedCachedBootstrap.start (0 : Fin 2) raw
  let some got := AddressedCachedController.execute singleRequest 1 first.1 |
    throw (IO.userError "the initialized cache did not execute a request")
  let some flag := AddressedCachedCellRead.read got.state.physical .r1 got.state.base got.state.registers.a |
    throw (IO.userError "the request result could not be read from the addressed cache")
  unless first.2 > 0 && got.state.physical.source == suffix && got.events == [.request true] &&
      got.state.pc == 1 && got.state.next == [true] && got.state.registers.a == [] &&
      got.state.base == (8 : ℕ).bits && flag.cell == some (.flag true) &&
      got.state.physical.heap.take first.1.physical.heap.length == first.1.physical.heap do
    throw (IO.userError "the bootstrapped first request disagrees with its live cache or tape")
  IO.println "PASS fixed empty-cache initialization feeds a source request with exact event, heap prefix and tape"
