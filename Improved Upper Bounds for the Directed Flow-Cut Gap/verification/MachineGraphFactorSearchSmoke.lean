import DirectedFlowCutGap.MachineGraphFactorWire

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)

def main : IO Unit := do
  let graph : Adjacency 3 := Vector.ofFn fun s => Vector.ofFn fun t => t == s+1
  let half : Fraction := ⟨[true,false],[false,true,false],by decide⟩
  let lengths : Weights 3 := Vector.ofFn fun s => Vector.ofFn fun t =>
    if graph[s.val][t.val] then half else zero
  let reached := MachineGraphFactorSearch.run graph lengths
  let prior := MeasuredFallbackFactorSearch.runWithBinarySearch graph lengths
  unless reached.factor == 2 && reached.calls == 2 && reached.factor == prior.factor &&
      reached.calls == prior.calls && reached.trialWork > 0 do
    throw (IO.userError "the typed graph route did not reproduce the exact reference factor and calls")
  IO.println s!"PASS the padded half-weight triangle assembles its own cap and inventory and returns factor {reached.factor} in {reached.calls} trials with charge {reached.trialWork}"

  let short : Weights 3 := Vector.ofFn fun s => Vector.ofFn fun t =>
    if graph[s.val][t.val] then (⟨[true],[true,true],by decide⟩ : Fraction) else zero
  let inactive := MachineGraphFactorSearch.run graph short
  unless inactive.factor == 0 && inactive.calls == 0 && inactive.trialWork == 0 do
    throw (IO.userError "an instance without threshold demands reached the terminal oracle")
  IO.println "PASS a triangle with all arcs at 1/3 returns factor zero without invoking a trial"

  let source := MeasuredRescaleWire.encode graph lengths
  let some framed := MachineGraphFactorWire.run source |
    throw (IO.userError "the literal graph route refused its padded triangle")
  unless (framed.factor,framed.calls,framed.trialWork) == (reached.factor,reached.calls,reached.trialWork) &&
      (MachineGraphFactorWire.run []).isNone do
    throw (IO.userError "the literal route changed the exact factor or accepted a malformed frame")
  IO.println "PASS the original graph frame returns the same exact factor, trial count and charge, and rejects empty input"
