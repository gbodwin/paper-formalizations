import DirectedFlowCutGap.StoredResidualLaw

open DirectedFlowCutGap BinaryArithmetic ImmutableReferenceSimulation

private def check (xs : List Bits) (i padding : ℕ) (tape : Bits) : IO Unit := do
  let key := i.bits ++ List.replicate padding false
  let (start,prep) := StoredWordFamily.prepare xs key tape
  let N := StoredWordFamily.cells xs key
  let some (out,fee) := StoredFamilyMachine.execute xs.length key.length start
    | throw (IO.userError "stored lookup did not halt")
  let word := PhysicalCoverAccess.readWord out.heap out.registers.d
  let steps := StoredFamilyTrace.budget xs.length key.length
  let stop := ImmutableReferenceTerminal.completeBound 64 (N+1) N steps
  unless value key == i && start.heap.length == N && prep ≤ 64*N^3+16 &&
      word.1 == xs[i]? && out.source == tape && out.stack.isEmpty && out.pc == 63 &&
      out.heap.take N == start.heap && out.heap.length == value out.next &&
      out.heap.length ≤ N+StoredFamilyTrace.space (i+1) key.length && 0 < fee && fee ≤ stop &&
      (StoredFamilyMachine.execute 0 key.length start).isNone do
    throw (IO.userError s!"incorrect stored word, suffix, memory, charge or fuel at {i} with padding {padding}")

def main : IO Unit := do
  let rows : List Bits := [[],[false,true],[true],[false,true],[false],[],[true,false,true],[false,false],[true,true]]
  for i in [:rows.length] do
    for padding in [:4] do
      check rows i padding [true,false,false,true]
  IO.println "PASS binary reference lookup at all nine positions and four padding widths with duplicates and empty payloads"
  let paid : BinaryFractionalWalkOracle.Adjacency 2 := Vector.ofFn fun i => Vector.ofFn fun j => i == 0 && j == 1
  let cuts : List (SelectedResidualDraw.Cut 2) := [∅,{(1,0)},{(0,1),(1,1)}]
  let stored := (StoredResidualFrames.build paid cuts).1
  for i in [:3] do
    let rest := [false,true,true]
    check stored i 1 rest
    let some cut := cuts[i]? | throw (IO.userError "missing cut")
    let some word := stored[i]? | throw (IO.userError "missing word")
    let joined := StoredResidualFrames.finish ((word,true),(rest,4))
    unless joined.1 == (SelectedResidualDraw.emit paid ((cut,true),(rest,4))).1 &&
        joined.2 == 2*word.length+1 do throw (IO.userError "cut frame or suffix mismatch")
  IO.println "PASS three paid-mask frames agree byte for byte with direct emission after suffix restoration"
  unless (StoredResidualWire.drawCuts paid cuts [true,true,true]).1.isNone &&
      (StoredResidualWire.drawCuts paid [] [false,false]).1.isNone &&
      (StoredResidualWire.draw [] [true,false]).1.isNone do
    throw (IO.userError "exhausted tape, empty family or malformed input produced a frame")
  IO.println "PASS empty list, malformed graph and tape exhausted after rejection all return no frame"
  let tape := [true,false,true]
  let sample := StoredFamilyDraw.draw [[]] (by decide) tape
  unless sample.1 == some (([],true),([false,true],1)) && 0 < sample.2 &&
      sample.1 == (BinaryFamilyDraw.draw [[]] (by decide) tape).1 do
    throw (IO.userError "wrong addressed default draw or tape")
  IO.println "PASS addressed import, terminal lookup and payload read after a default preserve the exact suffix"
