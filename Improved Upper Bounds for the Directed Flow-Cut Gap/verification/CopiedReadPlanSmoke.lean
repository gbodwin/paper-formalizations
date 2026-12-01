import DirectedFlowCutGap.RelocatedReadPlan

open DirectedFlowCutGap DispatchCore RelocatedReadPlan

private def bank : Array Cell :=
  #[.nil,.flag true,.flag false,.pair 1 0,.pair 0 3,.pair 2 4,.pair 1 0,
    .pair 3 3,.pair 7 0,.pair 8 0,.pair 0 9,.pair 10 0,.pair 0 11,.pair 2 2,.pair 15 0]

def main : IO Unit := do
  let badInput := readCopied 2 bank 8 0
  let lacked := readCopied 2 bank 8 5
  let zero := readCopied 0 bank 8 6
  let covered := readCopied 1 bank 8 12
  let wrongBody := readCopied 2 bank 8 13
  let missingTag := readCopied 2 bank 8 14
  let missingRoot := readCopied 2 bank 8 15
  let some .invalid := badInput.1 | throw (IO.userError "invalid plan tag changed")
  let some (.infeasible (left,right)) := lacked.1 |
    throw (IO.userError "infeasible demand missing")
  let some (.zero flags) := zero.1 | throw (IO.userError "zero plan missing")
  let some (.covers [row]) := covered.1 | throw (IO.userError "decoded cover missing")
  unless left.val == 0 && right.val == 1 && flags.toList.isEmpty &&
      FractionalCoverRawCore.rational (FractionalCoverRawCore.get row 0) == 1 do
    throw (IO.userError "full demand, mask or rational value disagrees")
  unless wrongBody.1.isNone && missingTag.1.isNone && missingRoot.1.isNone &&
      0 < wrongBody.2 && 0 < missingTag.2 && 0 < missingRoot.2 &&
      covered.2 ≤ copiedReadWork 1 bank.size 8 do
    throw (IO.userError "a malformed record changed the result or lost its charge")
  IO.println s!"PASS copied terminal reads for invalid, infeasible, zero and one 1/1 row, fees {badInput.2}/{lacked.2}/{zero.2}/{covered.2}"
  IO.println s!"PASS malformed body, missing tag and missing root retain fees {wrongBody.2}/{missingTag.2}/{missingRoot.2}"
