import DirectedFlowCutGap.FullPackedRom

open DirectedFlowCutGap BinaryArithmetic DispatchCore

def main (args : List String) : IO Unit := do
  let tape : Bits := (args.head?.getD "1010").toList.map fun bit => bit == '1'
  unless tape == [true, false, true, false] do
    throw (IO.userError "fixture expected tape 1010")
  let literal := FullPackedRom.source
  unless literal.1 == CanonicalInstructionRom.source && literal.1.length == 455179 && literal.2 == 1820943 do
    throw (IO.userError "packed literal stream changed the checked program")
  let checked := FullPackedRom.run 1 0 tape
  let prior := CanonicalInstructionRom.run 1 0 tape
  let some result := checked.1 | throw (IO.userError "the packed program did not load")
  unless result.ticks == 0 && decide (result.reason = .fuel) && result.state.source == tape &&
      checked.2 == literal.2 + prior.2 do
    throw (IO.userError "packed checked execution changed its state, tape or fee")
  IO.println s!"PASS packed literal ROM reproduced {literal.1.length} bits, emission charge {literal.2}, zero-fuel charge {checked.2} and exact unread tape"
