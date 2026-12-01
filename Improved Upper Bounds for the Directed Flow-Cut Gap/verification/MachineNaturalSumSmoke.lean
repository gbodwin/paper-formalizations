import DirectedFlowCutGap.MachineNaturalSum

open DirectedFlowCutGap BinaryArithmetic MachineNaturalSum

private def check (left right : Bits) (expected : ℕ) : IO Unit := do
  let suffix : Bits := [false,true,false,true]
  let width := left.length+right.length
  let read := observe (input left right++suffix) (fuel width)
  let some (word,tape) := read.1 | throw (IO.userError "the machine sum did not emit a word")
  unless word == (BinaryArithmetic.add false left right).1 && value word == expected &&
      tape == suffix && read.2 > 0 && read.2 ≤ budget width do
    throw (IO.userError "the machine sum changed its complete word, suffix, or recorded bound")
  IO.println s!"PASS exact binary sum {expected} and literal tape suffix"

def main : IO Unit := do
  check [true,true] [true] 4
  check [true,false,false] [true,false] 2
  check [] [] 0
  let result := runNat 123 19
  unless result.1 == 142 && result.2 ≤ naturalBudget ((123 : ℕ).size+(19 : ℕ).size) do
    throw (IO.userError "the typed machine sum or adapter bound disagrees")
  IO.println "PASS typed machine sum and charged binary adapters"
