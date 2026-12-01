import DirectedFlowCutGap.RationalOriginalEdgeSampler

open DirectedFlowCutGap BinaryArithmetic BinaryFractionalWalkOracle BinaryRational
open scoped NNRat

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def arc : Adjacency 2 := #v[#v[false,true],#v[false,false]]

private def oneArc (q : ℚ≥0) : RationalEdgeThresholds.Weights 2 :=
  #v[#v[zero,word q],#v[zero,zero]]

private def cycle : Adjacency 4 :=
  #v[#v[false,true,false,false],#v[false,false,true,false],#v[true,false,false,false],#v[false,false,false,false]]

private def cycleLengths : RationalEdgeThresholds.Weights 4 :=
  #v[#v[zero,word (1/8),zero,zero],#v[zero,zero,word (7/8),zero],
     #v[word (1/8),zero,zero,zero],#v[zero,zero,zero,zero]]

def main : IO Unit := do
  let rest : Bits := [true,false,true,false]
  let unitFamily := RationalOriginalEdgeSampler.cuts arc (oneArc 1)
  unless decide (unitFamily = List.replicate 4 ({(0,1)} : Finset (Fin 2 × Fin 2))) do
    throw (IO.userError "the original sampler chose a different unit family")
  let unit := MeasuredRescaleWire.encode arc (oneArc 1)
  let unitTape := [true,true,true,false,false,false] ++ rest
  let some ⟨2,some ((some oneCut,unitPaid),(unitRest,unitRead))⟩ :=
      RationalOriginalEdgeSampler.draw unit 2 unitTape |
    throw (IO.userError "the unit frame did not finish the second trial")
  unless decide (oneCut = {(0,1)}) && unitRead == 6 && unitRest == rest && unitPaid > 0 do
    throw (IO.userError "the unit frame changed bounded rejection or its unread tape")
  IO.println s!"PASS unit budget selects four singleton cuts, reads six bits across rejection and success, and retains the exact suffix with {unitPaid} draw work"
  let some ⟨2,some ((some measuredCut,measuredPaid),(measuredRest,measuredRead))⟩ :=
      (RationalOriginalEdgeSampler.drawWithFee unit 2 unitTape).1 |
    throw (IO.userError "the charged unit frame did not finish the second trial")
  unless decide (measuredCut = oneCut) && measuredPaid == unitPaid && measuredRest == unitRest &&
      measuredRead == unitRead && (RationalOriginalEdgeSampler.drawWithFee unit 2 unitTape).2 == unitPaid do
    throw (IO.userError "the charged unit frame changed the completed sample or fee")
  let short := RationalOriginalEdgeSampler.drawWithFee unit 2 [true,true,true,false]
  let some ⟨2,none⟩ := short.1 | throw (IO.userError "a truncated second trial produced a sample")
  unless short.2 == 1070 do
    throw (IO.userError "the truncated unit frame lost its reached sampler fee")
  IO.println s!"PASS original unit frame keeps {short.2} draw work on a truncated second trial"
  let nearFamily := RationalOriginalEdgeSampler.cuts cycle cycleLengths
  unless decide (nearFamily = List.replicate 14 ({(1,2)} : Finset (Fin 4 × Fin 4))) do
    throw (IO.userError "the original sampler chose a different near-unit family")
  let near := MeasuredRescaleWire.encode cycle cycleLengths
  let some ⟨4,some ((some nearCut,nearPaid),(nearRest,nearRead))⟩ :=
      RationalOriginalEdgeSampler.draw near 1 ([false,false,false,false] ++ rest) |
    throw (IO.userError "the near-unit frame did not yield a cut")
  unless decide (nearCut = {(1,2)}) && nearRead == 4 && nearRest == rest && nearPaid > 0 do
    throw (IO.userError "the near-unit frame changed its cut or unread tape")
  IO.println s!"PASS near-unit budget chooses fourteen copies of the mandatory arc, reads four bits, and retains the exact suffix with {nearPaid} draw work"
  let shortNear := RationalOriginalEdgeSampler.drawWithFee near 1 [false,false,false]
  let some ⟨4,none⟩ := shortNear.1 | throw (IO.userError "a short near-unit tape produced a sample")
  unless 0 < shortNear.2 && shortNear.2 < nearPaid do
    throw (IO.userError "the near-unit frame did not retain its short-tape work")
  IO.println s!"PASS original near-unit frame keeps {shortNear.2} draw work through the missing bit"
  let outside := MeasuredRescaleWire.encode arc (oneArc (1/2))
  let prior := RationalResidualGuardedEdgeWire.draw outside 1 (false::rest)
  let output := RationalOriginalEdgeSampler.draw outside 1 (false::rest)
  let some ⟨2,some ((some empty,paid),(suffix,used))⟩ := output |
    throw (IO.userError "the earlier residual entry did not yield its empty cut")
  let some ⟨2,some ((some expected,previousFee),(previousSuffix,previousUsed))⟩ := prior |
    throw (IO.userError "the old fallback did not yield a draw to compare")
  unless decide (empty = ∅ ∧ empty = expected) && paid == previousFee && suffix == rest &&
      suffix == previousSuffix && used == 1 && used == previousUsed &&
      (RationalOriginalEdgeSampler.draw [] 1 rest).isNone &&
      (RationalOriginalEdgeSampler.drawWithFee outside 1 (false::rest)).2 == paid &&
      (RationalOriginalEdgeSampler.drawWithFee [] 1 rest).1.isNone &&
      (RationalOriginalEdgeSampler.drawWithFee [] 1 rest).2 == 0 do
    throw (IO.userError "the fallback or malformed input behavior changed")
  IO.println "PASS other budget uses the earlier exact residual draw and malformed input is rejected"
