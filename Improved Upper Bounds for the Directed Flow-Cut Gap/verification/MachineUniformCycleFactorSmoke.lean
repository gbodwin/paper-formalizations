import DirectedFlowCutGap.MachineUniformCycleFactorWire

open DirectedFlowCutGap
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)

private def padded (n zeros : ℕ) : Bits := n.bits ++ List.replicate zeros false

def main : IO Unit := do
  let vertices := padded 18 2
  for (num,den,factor) in [(1,3,1),(1,4,2),(2,7,1),(1,18,0)] do
    let reached := MachineUniformCycleFactor.evaluate vertices (padded num 2) (padded den 2)
    unless reached.1 == factor && reached.2 ≤ MachineUniformCycleFactor.budget 7 do
      throw (IO.userError "addressed cycle factor or recorded arithmetic charge did not match")
    IO.println s!"PASS padded addressed cycle factor for 18 vertices at {num}/{den} is {factor}, charge {reached.2}"

  let graph : Adjacency 5 := Vector.ofFn fun s => Vector.ofFn fun t => t == s+1
  let num := padded 1 2
  let den := padded 3 2
  let weight : Fraction := ⟨num,den,by decide⟩
  let lengths : Weights 5 := Vector.ofFn fun s => Vector.ofFn fun t =>
    if graph[s.val][t.val] then weight else zero
  let source := MeasuredRescaleWire.encode graph lengths
  let some reached := MachineUniformCycleFactorWire.evaluate source |
    throw (IO.userError "well-framed positive uniform cycle was refused")
  let raw := MachineUniformCycleFactor.evaluate (5 : ℕ).bits num den
  unless reached == raw && reached.1 == 2 && reached.2 ≤ 10^14*(source.length+2)^6 do
    throw (IO.userError "literal cycle factor or scalar charge did not match execution")
  let chord := graph.set 0 (graph[0].set 2 true)
  unless (MachineUniformCycleFactorWire.evaluate []).isNone &&
      (MachineUniformCycleFactorWire.evaluate (MeasuredRescaleWire.encode chord lengths)).isNone do
    throw (IO.userError "malformed or chorded input was accepted")
  IO.println s!"PASS the framed five-cycle returns factor two at scalar charge {reached.2}, and refuses malformed or chorded input"
