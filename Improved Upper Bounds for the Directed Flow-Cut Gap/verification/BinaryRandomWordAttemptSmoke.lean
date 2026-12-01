import DirectedFlowCutGap.BinaryRandomWordAttempt

open DirectedFlowCutGap BinaryArithmetic BinaryRandomWordAttempt

def main : IO Unit := do
  let width : Bits := [true,true,false,false]
  let remaining : Bits := [false,true]
  let noTail : Bits := [true,false]
  let short := run width noTail
  let two := predecessor width
  let one := predecessor two.1
  let stopped := predecessor one.1
  let expected := (isZero width).2 + two.2 + (isZero two.1).2 + one.2 +
    (isZero one.1).2 + stopped.2 + 36
  unless short.bits.isNone && short.rest.isEmpty && short.used == 2 && short.steps == expected do
    throw (IO.userError "the missing final bit changed the reached prefix or its charge")
  IO.println s!"PASS two real bits and one missing request retain an empty suffix and {short.steps} work"
  let tape := [true,false,true] ++ remaining
  let complete := run width tape
  let some (old,rest,counter) := (BinaryRandomWord.word literalBit width).run (tape,9) |
    throw (IO.userError "the established word runner returned no word")
  unless complete.bits == some [true,false,true] && complete.rest == remaining && complete.used == 3 &&
      complete.bits == some old.bits && complete.steps == old.steps && rest == remaining && counter == 12 do
    throw (IO.userError "the complete word changed the earlier result, tape or fee")
  IO.println s!"PASS the complete padded-width run matches the earlier word and exact suffix with {complete.steps} work"
  let zero := run [false,false] tape
  unless zero.bits == some [] && zero.rest == tape && zero.used == 0 &&
      zero.steps == (isZero [false,false]).2 + 4 do
    throw (IO.userError "zero width unexpectedly read the tape")
  IO.println "PASS padded zero width retains the whole tape"
