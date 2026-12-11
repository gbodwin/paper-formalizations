import DirectedFlowCutGap.UniformCycleWire

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)

def main : IO Unit := do
  let graph : Adjacency 18 := Vector.ofFn fun s => Vector.ofFn fun t => t == s+5
  let weight : Fraction := ⟨[true],(17 : ℕ).bits,by decide⟩
  let lengths : Weights 18 := Vector.ofFn fun s => Vector.ofFn fun t =>
    if graph[s.val][t.val] then weight else zero
  let some rotations := UniformCycleOrbitFactor.build 18 graph lengths |
    throw (IO.userError "the orbit certificate did not produce a family")
  let family := List.ofFn rotations
  let demands := RationalEdgeThresholds.demands graph lengths
  let valid := family.all (RationalExactEdgeOracle.checkDemandCut graph demands)
  let twice := (List.finRange 18).all fun u => family.countP (fun cut => decide ((u,u+5) ∈ cut)) == 2
  unless family.length == 18 && valid && twice do
    throw (IO.userError "a relabeled cycle cut or marginal count was wrong")
  IO.println "PASS all 18 relabeled cycle cuts hit the original demands and use each original arc twice"

  let source := MeasuredRescaleWire.encode graph lengths
  let width := FairBitWords.width 18
  let suffix := [false,true,true,false]
  let accepted := true :: List.replicate (width-1) false ++ suffix
  let exhausted := List.replicate (DefaultFamilySampler.tapeBudget 18) true ++ suffix
  unless (UniformCycleWire.draw source accepted).isNone do
    throw (IO.userError "the ordered entry unexpectedly accepted relabeled input")
  for (tape,index) in [(accepted,(1 : Fin 18)),(exhausted,0)] do
    let output := UniformCycleWire.drawOrbit source tape
    unless ComputedPotentialWire.selectedEdges 18 output == some (rotations index) do
      throw (IO.userError "the orbit wire selected the wrong original cut")
    let some ⟨18,.cut _,remaining⟩ := output.bind MeasuredPairedOutputCodec.readEdge |
      throw (IO.userError "the orbit wire did not return a standard frame")
    unless remaining == suffix do
      throw (IO.userError "the orbit wire did not preserve the unread tape")
  let chord := graph.set 0 (graph[0].set 1 true)
  unless (UniformCycleWire.drawOrbit (MeasuredRescaleWire.encode chord lengths) accepted).isNone do
    throw (IO.userError "the orbit wire accepted a chord")
  IO.println "PASS the orbit wire preserves the exact suffix on accepted and defaulted draws and refuses a chord"
