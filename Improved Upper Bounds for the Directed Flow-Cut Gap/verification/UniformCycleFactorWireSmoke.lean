import DirectedFlowCutGap.UniformCycleFactorWire

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)

def main : IO Unit := do
  let graph : Adjacency 18 := Vector.ofFn fun s => Vector.ofFn fun t => t == s+1
  let num := (2 : ℕ).bits ++ List.replicate 12 false
  let den := (7 : ℕ).bits ++ List.replicate 9 false
  let weight : Fraction := ⟨num,den,by decide⟩
  let lengths : Weights 18 := Vector.ofFn fun s => Vector.ofFn fun t =>
    if graph[s.val][t.val] then weight else zero
  let source := MeasuredRescaleWire.encode graph lengths
  let raw := MeasuredUniformCycleFactor.evaluate (18 : ℕ).bits num den
  let some reached := UniformCycleFactorWire.evaluate source |
    throw (IO.userError "the framed uniform-cycle certificate refused its input")
  unless reached == raw && reached.1 == 1 && reached.2 ≤ 4000*(source.length+2)^2 do
    throw (IO.userError "the framed uniform-cycle factor or scalar charge did not match")
  IO.println s!"PASS the framed 2/7 cycle returns factor one and preserves the padded scalar charge {reached.2}"

  let chord := graph.set 0 (graph[0].set 2 true)
  unless (UniformCycleFactorWire.evaluate []).isNone &&
      (UniformCycleFactorWire.evaluate (MeasuredRescaleWire.encode chord lengths)).isNone do
    throw (IO.userError "invalid frame or chorded cycle was accepted")
  IO.println "PASS malformed source and a well-framed graph with a chord both refuse the cycle route"
