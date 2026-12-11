import DirectedFlowCutGap.UniformCycleWire

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)

def main : IO Unit := do
  let graph : Adjacency 5 := Vector.ofFn fun s => Vector.ofFn fun t => t == s+2
  let first : Fraction := ⟨[true,false],(3 : ℕ).bits,by decide⟩
  let second : Fraction := ⟨(2 : ℕ).bits ++ [false],(6 : ℕ).bits ++ [false],by decide⟩
  let lengths : Weights 5 := Vector.ofFn fun s => Vector.ofFn fun t =>
    if graph[s.val][t.val] then (if s.val % 2 == 0 then first else second) else zero
  let some rotations := UniformRationalCycleOrbit.build 5 graph lengths |
    throw (IO.userError "the equivalent padded rational cycle was refused")
  let family := List.ofFn rotations
  let demands := RationalEdgeThresholds.demands graph lengths
  let twice := (List.finRange 5).all fun u => family.countP (fun cut => decide ((u,u+2) ∈ cut)) == 2
  unless family.length == 5 && family.all (RationalExactEdgeOracle.checkDemandCut graph demands) && twice do
    throw (IO.userError "a relabeled cycle cut or its arc count was wrong")
  IO.println "PASS five relabeled rotations at 1/3 hit every original demand and use each original arc twice"

  let suffix := [false,true,true,false]
  let accepted := [true,false,false] ++ suffix
  let exhausted := List.replicate (DefaultFamilySampler.tapeBudget 5) true ++ suffix
  let source := MeasuredRescaleWire.encode graph lengths
  for (tape,index) in [(accepted,(1 : Fin 5)),(exhausted,0)] do
    let output := UniformCycleWire.drawRationalOrbit source tape
    unless ComputedPotentialWire.selectedEdges 5 output == some (rotations index) do
      throw (IO.userError "the rational sampler selected the wrong rotation")
    let some ⟨5,.cut _,remaining⟩ := output.bind MeasuredPairedOutputCodec.readEdge |
      throw (IO.userError "the rational sampler did not return a standard cut frame")
    unless remaining == suffix do
      throw (IO.userError "the rational sampler changed the unread suffix")
  IO.println "PASS accepted and default rational-cycle draws preserve the exact unread suffix"

  let inactive : Fraction := ⟨[true],(5 : ℕ).bits,by decide⟩
  let short : Weights 5 := Vector.ofFn fun s => Vector.ofFn fun t =>
    if graph[s.val][t.val] then inactive else zero
  let some empty := UniformRationalCycleOrbit.build 5 graph short |
    throw (IO.userError "the inactive rational cycle was refused")
  let chord := graph.set 0 (graph[0].set 1 true)
  let different := lengths.set 0 (lengths[0].set 2 inactive)
  unless (List.ofFn empty).all (fun cut => cut.card == 0) &&
      (UniformRationalCycleOrbit.build 5 chord lengths).isNone &&
      (UniformRationalCycleOrbit.build 5 graph different).isNone do
    throw (IO.userError "inactive, chorded, or nonuniform cycle handling was wrong")
  IO.println "PASS the inactive case produces empty rotations and the guard refuses chords and unequal arc values"
