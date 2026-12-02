import DirectedFlowCutGap.MeasuredPrecisionGap
open DirectedFlowCutGap RawNonnegativeRational

def main : IO Unit := do
  let input : Code := ⟨2,1,by decide⟩
  let boundary : Code := ⟨9,4,by decide⟩
  let same : Code := ⟨4,2,by decide⟩
  let below : Code := ⟨7,4,by decide⟩
  let chosen := MeasuredPrecisionGap.choose input boundary
  unless chosen.1 == 9 && 0 < chosen.2 && chosen.2 ≤ MeasuredPrecisionGap.budget 4 do
    throw (IO.userError "the positive rational gap changed the precision or exceeded the ledger")
  unless (MeasuredPrecisionGap.choose input same).1 == 1 && (MeasuredPrecisionGap.choose input below).1 == 1 do
    throw (IO.userError "an equal or decreasing boundary changed the saturated choice")
  IO.println s!"PASS charged cutoff precision nine, saturated zero and negative gaps, charge {chosen.2}"
