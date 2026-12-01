import DirectedFlowCutGap.MeasuredNearUnitTotalWire

open DirectedFlowCutGap BinaryArithmetic BinaryFractionalWalkOracle BinaryRational
open scoped NNRat

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def cycle : Adjacency 4 :=
  #v[#v[false,true,false,false],#v[false,false,true,false],#v[true,false,false,false],#v[false,false,false,false]]

private def cycleWeights (turn : ℚ≥0) : RationalEdgeThresholds.Weights 4 :=
  #v[#v[zero,word (1/8),zero,zero],#v[zero,zero,word (7/8),zero],
     #v[word turn,zero,zero,zero],#v[zero,zero,zero,zero]]

def main : IO Unit := do
  let lengths := cycleWeights (1/8)
  let source := MeasuredRescaleWire.encode cycle lengths
  let prep := (MeasuredRescaleWire.unpackPaid source).2+(MeasuredNearUnitEdgePreparation.prepare cycle lengths).2
  let shortTape : Bits := [false,false,false]
  let short := MeasuredNearUnitTotalWire.draw source 1 shortTape
  let some ⟨4,none⟩ := short.1 | throw (IO.userError "the truncated frame produced a sample")
  let some ⟨4,none⟩ := RationalNearUnitEdgeWire.draw source 1 shortTape |
    throw (IO.userError "the previous wire did not reject the truncated tape")
  unless short.2 == prep+4099 do throw (IO.userError "the wire lost part of the short-tape fee")
  IO.println s!"PASS truncated original near-unit draw retains parse, preparation and 4099 draw work, total {short.2}"
  let suffix : Bits := [true,false,true,false]
  let tape := [false,false,false,false] ++ suffix
  let complete := MeasuredNearUnitTotalWire.draw source 1 tape
  let some ⟨4,some ((some cut,drawFee),(rest,read))⟩ := complete.1 |
    throw (IO.userError "the supplied near-unit draw did not complete")
  let some ⟨4,some ((some prior,priorFee),(priorRest,priorRead))⟩ := RationalNearUnitEdgeWire.draw source 1 tape |
    throw (IO.userError "the earlier draw did not complete")
  unless decide (cut = {(1,2)} ∧ cut = prior) && drawFee == priorFee && drawFee == 4181 &&
      rest == suffix && rest == priorRest && read == 4 && read == priorRead && complete.2 == prep+drawFee do
    throw (IO.userError "the charged wire changed the sample, fee or unread tape")
  IO.println s!"PASS completed original near-unit draw has the exact earlier cut, fee and suffix, total {complete.2}"
  let some ⟨4,graphFrame⟩ := EncodedEdgeInput.parse source | throw (IO.userError "fixture graph failed to parse")
  let demandSource := EncodedEdgeInput.encode { graphFrame with demands := [(0,1)] }
  for rejected in [[true],demandSource] do
    let result := MeasuredNearUnitTotalWire.draw rejected 1 tape
    unless result.1.isNone && result.2 == (MeasuredRescaleWire.unpackPaid rejected).2 do
      throw (IO.userError "the malformed or explicit-demand frame entered the preparation phase")
  let more := cycleWeights (1/8+1/(2^40))
  let outside := MeasuredRescaleWire.encode cycle more
  let result := MeasuredNearUnitTotalWire.draw outside 1 tape
  unless result.1.isNone && result.2 == (MeasuredRescaleWire.unpackPaid outside).2 +
      (MeasuredNearUnitEdgePreparation.prepare cycle more).2 do
    throw (IO.userError "the off-budget frame did not stop before sampling")
  IO.println "PASS malformed, explicit-demand and off-budget frames stop at their checked prefixes"
