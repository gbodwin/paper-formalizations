import DirectedFlowCutGap.FusedResidualLaw

open DirectedFlowCutGap BinaryArithmetic ImmutableReferenceSimulation

private def check (xs : List Bits) (tape : Bits) : IO (Option (Bits × Bits)) := do
  if pos : 0 < xs.length then
    let (start,prep) := FusedFamilyMachine.input xs tape
    let N := start.heap.length
    let cap := FusedFamilyTrace.limit xs.length xs.length.size
    let ran := GuardedReferenceExecution.execute FusedFamilyProgram.program (cap+1) start 0
    let expected := (BinaryFamilyDraw.draw xs pos tape).1.map FusedFamilySemantics.project
    let got := FusedFamilyRejection.result xs.length tape
    match ran with
    | none =>
      unless expected.isNone && tape.length < got.requests.length do
        throw (IO.userError "guarded sampler missed a sufficient tape")
      return none
    | some (out,fee) =>
      let some payload := (PhysicalCoverAccess.readWord out.heap out.registers.d).1
        | throw (IO.userError "invalid chosen word")
      let answer := some (payload,out.source)
      unless expected == answer && out.source == got.suffix &&
          xs[value got.index]? == some payload && got.requests.length ≤ tape.length &&
          N == StoredCountExecution.cells xs && out.heap.take N == start.heap &&
          value out.next == out.heap.length && out.stack.isEmpty && out.pc == 168 &&
          0 < fee && prep ≤ FusedFamilyMachine.preparation N do
        throw (IO.userError s!"bad payload, tape, halt or heap on {xs.length} rows and tape {tape}")
      return answer
  else throw (IO.userError "reference sampler needs a nonempty family")

def main : IO Unit := do
  let rows : List Bits := [[false],[true],[false,true]]
  let mut hits := #[0,0,0]
  for n in [:7] do
    for mask in [:2^n] do
      let tape := (List.range n).map (fun i => mask.testBit i)
      let answer ← check rows tape
      if n == 4 then
        let some (payload,_) := answer | throw (IO.userError "lost full tape")
        let i := rows.idxOf payload
        hits := hits.modify i (·+1)
  unless hits == #[6,5,5] do throw (IO.userError s!"bad histogram {hits}")
  IO.println "PASS the guarded 169-slot reference agrees on all 127 tapes through six bits with frequencies 6 5 5 on four bits"
  for m in [1,2,4,7,8,9] do
    let family := (List.range m).map fun i => (i%3).bits
    for tape in [[],[true],List.replicate 20 true,List.replicate 20 false,(m-1).bits++[true,false,true]] do
      let _ ← check family tape
  IO.println "PASS six family sizes with repeated and empty words cover carries, short tapes, accepted indices and defaults"
  let paid : BinaryFractionalWalkOracle.Adjacency 2 := Vector.ofFn fun i => Vector.ofFn fun j => i == 0 && j == 1
  let cuts : List (SelectedResidualDraw.Cut 2) := [∅,{(1,0)},{(0,1),(1,1)}]
  let stored := (StoredResidualFrames.build paid cuts).1
  for mask in [:16] do
    let tape := (List.range 4).map (fun i => mask.testBit i) ++ [true,false,true]
    let answer ← check stored tape
    let joined := answer.map fun pair => (BinaryCounterMaterialization.appendCopy pair.1 pair.2).1
    unless joined == (SelectedResidualDraw.drawCuts paid cuts tape).1 do
      throw (IO.userError "different paid mask or suffix")
  IO.println "PASS all sixteen full prefixes with trailing bits give the exact direct paid cut frame and unused suffix"
  unless (FusedResidualWire.draw [] [true]).1.isNone && (FusedResidualWire.sample [] []).1.isNone do
    throw (IO.userError "empty input produced an output")
  IO.println "PASS malformed graphs and empty stored families produce no frame"
