import DirectedFlowCutGap.RationalStableDyadicEdgeWire

open DirectedFlowCutGap BinaryFractionalWalkOracle BinaryRational BinaryArithmetic
open scoped NNRat

def main : IO Unit := do
  let graph : Adjacency 2 := #v[#v[false, true], #v[false, false]]
  let weights : RationalEdgeThresholds.Weights 2 := #v[#v[zero, one], #v[zero, zero]]
  let zeroWeights : RationalEdgeThresholds.Weights 2 := #v[#v[zero, zero], #v[zero, zero]]
  let width := FairBitWords.width 17
  let suffix : Bits := [true, false, true, false]
  let tape := List.replicate width false ++ suffix
  let source := MeasuredRescaleWire.encode graph weights
  match RationalStableDyadicEdgeWire.draw source 1 tape with
  | some ⟨2, some ((some cut, _), (rest, used))⟩ =>
    let target : Finset (Fin 2 × Fin 2) := {(0, 1)}
    unless decide (cut = target) && rest == suffix && used == width do
      throw (IO.userError "a guarded draw changed the cut, consumed prefix or unread tape")
  | _ => throw (IO.userError "the certified stable original frame did not return a cut")
  unless (RationalStableDyadicEdgeWire.draw (MeasuredRescaleWire.encode graph zeroWeights) 1 tape).isNone &&
      (RationalStableDyadicEdgeWire.draw [true] 1 tape).isNone &&
      ExactFlowCutGap.rationalDyadicStable 4 16 do
    throw (IO.userError "the guarded sampler or saturated-band check classified an input incorrectly")
  IO.println "PASS guarded original frame retained four unread bits, rejected two inputs and accepted saturation"
