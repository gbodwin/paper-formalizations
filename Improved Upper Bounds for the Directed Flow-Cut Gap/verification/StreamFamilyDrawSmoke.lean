import DirectedFlowCutGap.StreamResidualLaw

open DirectedFlowCutGap ImmutableReferenceSimulation BinaryArithmetic
open StreamFamilyProgram (program initial)

private def record : ℕ → BitState 208 → List Event → ℕ → Option (BitState 208 × List Event × ℕ)
  | 0,_,_,_ => none
  | fuel+1,s,rev,steps =>
    match tick program s with
    | none => some (s,rev.reverse,steps)
    | some next => record fuel next.state (next.events.reverse++rev) (steps+1)

private def check (xs : List Bits) (tape : Bits) : IO (Option Bits) := do
  if pos : 0 < xs.length then
    let (src,fee) := FamilyInputEncoding.write tape xs
    let header := FamilyInputProgram.encode xs
    let start := initial src
    let got := FusedFamilyRejection.result xs.length tape
    let some payload := xs[value got.index]? | throw (IO.userError "invalid sampled index")
    let cap := FamilyInputProgram.steps xs+4+FusedFamilyTrace.limit xs.length xs.length.size+
      (4*payload.length+2)
    let some (out,events,steps) := record (cap+1) start [] 0
      | throw (IO.userError "failed to halt within the tight reference bound")
    let answer := EmittedFamilyGuard.collect out.source events src
    let expected := (BinaryFamilyDraw.draw xs pos tape).1.map fun r => r.1.1 ++ r.2.1
    let required := (header++got.requests).map Event.request ++ payload.map Event.emit
    unless start.heap.isEmpty && src == header++tape && fee == 4*header.length &&
        events == required && out.source == got.suffix && answer.1 == expected &&
        answer.2 ≤ 8*(events.length+1) && out.stack.isEmpty && out.pc == 207 &&
        value out.next == out.heap.length && steps ≤ StreamFamilyTrace.gas header.length do
      throw (IO.userError s!"bad source, requests, emitted bits, suffix or halt with {xs.length} rows and tape {tape}")
    return answer.1
  else throw (IO.userError "missing input family")

def main : IO Unit := do
  let rows : List Bits := [[false],[true],[false,true]]
  for n in [:7] do
    for mask in [:2^n] do
      let tape := (List.range n).map fun i => mask.testBit i
      let _ ← check rows tape
  IO.println "PASS 127 complete 208-slot binary reference traces match every family read, random request, emission and guarded suffix"
  for xs in [[[]],[[],[]],[[false,true,false],[],[false,true,false]],[[],[true],[],[false]]] do
    for tape in [[],[true],[true,true,true],List.replicate 12 true,List.replicate 12 false] do
      let _ ← check xs tape
  IO.println "PASS twenty traces cover repeated and empty words, padding, truncated requests, default and immediate acceptance"
  let paid : BinaryFractionalWalkOracle.Adjacency 2 := Vector.ofFn fun i => Vector.ofFn fun j => i == 0 && j == 1
  let cuts : List (SelectedResidualDraw.Cut 2) := [∅,{(1,0)},{(0,1),(1,1)}]
  let stored := (StoredResidualFrames.build paid cuts).1
  for mask in [:16] do
    let tape := (List.range 4).map (fun i => mask.testBit i) ++ [true,false,true]
    let answer ← check stored tape
    unless answer == (SelectedResidualDraw.drawCuts paid cuts tape).1 do
      throw (IO.userError "unequal cut frames")
  IO.println "PASS all sixteen four-bit prefixes and a trailing suffix produce the direct paid cut bytes from empty logical memory"
  unless (StreamResidualWire.draw [] [true]).1.isNone && (StreamResidualWire.sample [] []).1.isNone do
    throw (IO.userError "empty branch emitted a frame")
  IO.println "PASS malformed graph and empty family return no frame"
