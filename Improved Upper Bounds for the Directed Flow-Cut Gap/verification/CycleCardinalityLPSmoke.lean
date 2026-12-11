import DirectedFlowCutGap.CycleCardinalityLP

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)

def main : IO Unit := do
  let twoCycle : Adjacency 2 := #v[#v[false,true],#v[true,false]]
  let unit : Fraction := ⟨[true],[true],by decide⟩
  let uneven : Weights 2 := #v[#v[zero,unit],#v[zero,zero]]
  let result := CycleCardinalityLP.evaluateSource (MeasuredRescaleWire.encode twoCycle uneven)
  unless result == some 1 && result == some (RationalInstanceEdgeFactor.least twoCycle uneven) do
    throw (IO.userError "the uneven 2-cycle LP did not match the exhaustive factor")
  IO.println "PASS a literal 2-cycle with lengths 1 and 0 has LP factor 1, matching the exact reference"
  let directedPath : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  unless (CycleCardinalityLP.evaluateSource (MeasuredRescaleWire.encode directedPath uneven)).isNone &&
      (CycleCardinalityLP.evaluateSource []).isNone do
    throw (IO.userError "the LP route accepted a noncycle")
  IO.println "PASS the ordered-cycle LP route refuses a directed path and malformed source"
