import DirectedFlowCutGap.BinaryRejectionAttemptBounds

open DirectedFlowCutGap BinaryArithmetic BinaryCounters

def main : IO Unit := do
  let bound : Bits := [false,false,true]
  let positive : 0 < value bound := by decide
  let trials : Bits := [false,true]
  let rest : Bits := [true,false,true,false]
  let shortTape : Bits := [true,true,true,false]
  let short := BinaryRejectionAttempt.run bound positive trials shortTape
  let width := sizeBits bound
  let first := BinaryRandomWordAttempt.run width.1 shortTape
  let rejection := BinaryArithmetic.compare [true,true,true] bound
  let next := predecessor trials
  let second := BinaryRandomWordAttempt.run width.1 first.rest
  let expected := (isZero trials).2 + width.2 + first.steps + rejection.steps + next.2 +
    ((isZero next.1).2 + width.2 + second.steps + 8) + 12
  unless short.sample.isNone && short.rest.isEmpty && short.used == 4 && short.steps == expected &&
      short.steps ≤ BinarySamplerCost.instructionBound bound trials &&
      ((BinaryBoundedSampler.draw BinaryRandomWordAttempt.literalBit bound positive trials).run (shortTape,0)).isNone do
    throw (IO.userError "exhaustion in the second trial changed the exact partial execution")
  IO.println s!"PASS one rejection and a truncated second trial consume four real bits and retain {short.steps} work"
  let completeTape := [true,true,true,false,false,false] ++ rest
  let complete := BinaryRejectionAttempt.run bound positive trials completeTape
  let some taken := complete.sample |
    throw (IO.userError "the measured second trial did not yield a sample")
  let some (earlier,suffix,reads) :=
      (BinaryBoundedSampler.draw BinaryRandomWordAttempt.literalBit bound positive trials).run (completeTape,9) |
    throw (IO.userError "the established bounded draw did not finish")
  unless !taken.failed && value taken.index == 0 && value taken.trials == 2 && value taken.consumed == 6 &&
      taken.index == earlier.index && taken.trials == earlier.trials && taken.consumed == earlier.consumed &&
      taken.failed == earlier.failed && taken.steps == earlier.steps && complete.steps == taken.steps &&
      complete.used == 6 && complete.rest == rest && suffix == rest && reads == 15 do
    throw (IO.userError "the successful draw, its counters, exact suffix or fee changed")
  IO.println s!"PASS second-trial success matches all earlier binary fields, suffix and {complete.steps} work"
  let failed := BinaryRejectionAttempt.run bound positive [true] ([true,true,true] ++ rest)
  let noTrials := BinaryRejectionAttempt.run bound positive [] rest
  let some exhausted := failed.sample | throw (IO.userError "bounded rejection discarded its default result")
  let some noneTried := noTrials.sample | throw (IO.userError "zero trials discarded its default result")
  unless exhausted.failed && failed.used == 3 && failed.rest == rest && noneTried.failed &&
      noTrials.used == 0 && noTrials.rest == rest do
    throw (IO.userError "the finite trial-failure cases changed the exact suffix")
  IO.println "PASS rejected final trial and zero trials retain their exact unread tape"
