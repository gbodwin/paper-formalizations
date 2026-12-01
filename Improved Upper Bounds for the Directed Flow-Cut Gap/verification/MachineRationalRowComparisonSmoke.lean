import DirectedFlowCutGap.InputRationalRowComparison

open DirectedFlowCutGap BinaryArithmetic
open BinaryRational (Fraction)
open InputRationalRowComparison

private def third : Fraction := ⟨[true],[true,true],by decide⟩
private def sixth : Fraction := ⟨[true],[false,true,true],by decide⟩
private def half : Fraction := ⟨[false,true,false],[false,false,true,false],by decide⟩
private def threeHalves : Fraction := ⟨[true,true],[false,true],by decide⟩

private def check (left right : List Fraction) (wanted : Bool) (suffix : Bits) : IO Unit := do
  let packed := prepareInputs left right
  let seen := observe (packed.1++suffix) (fuelBudget 2 4)
  unless packed.1 == encode left right && packed.2 ≤ preparationBudget 2 4 &&
      seen.1 == some (wanted,suffix) && 0 < seen.2 && seen.2 ≤ observationBudget 2 4 do
    throw (IO.userError "the row interpreter changed input framing, comparison, unread tape or charged work")

def main : IO Unit := do
  let suffix : Bits := [true,false,true,false,true]
  check [third,sixth] [half] true suffix
  IO.println "PASS the machine sums two unequal-width rows and emits the first-on-tie comparison"
  check [threeHalves] [third,sixth] false suffix
  IO.println "PASS the fixed program sums and compares a strictly larger first row with the exact suffix"
  check [] [] true suffix
  IO.println "PASS two empty framed rows compare at zero and keep the exact unread source"
  let short := observe [] (fuelBudget 2 4)
  let oneTerminator := observe [false] (fuelBudget 2 4)
  unless short.1.isNone && oneTerminator.1.isNone do
    throw (IO.userError "a missing source terminator reached a successful row comparison")
  IO.println "PASS empty and single-terminator sources return no comparison"
