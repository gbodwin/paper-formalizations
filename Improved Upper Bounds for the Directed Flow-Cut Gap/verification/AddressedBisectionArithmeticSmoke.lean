import DirectedFlowCutGap.MeasuredFactorBisectionControl

open DirectedFlowCutGap
open BinaryArithmetic

private def check (ok : Bool) (label : String) : IO Unit :=
  unless ok do throw (IO.userError label)

private def literalCompare (left right suffix : Bits) :=
  MachineNaturalCompare.observe
    (FramedBinaryOperands.input left right ++ suffix)
    (MachineNaturalCompare.fuel (left.length + right.length))

private def literalSubtract (left right suffix : Bits) :=
  MachineNaturalDifference.observe
    (MachineNaturalDifference.input left right ++ suffix)
    (MachineNaturalDifference.fuel (left.length + right.length))

def main : IO Unit := do
  let tail := [true, false, true]
  check ((literalCompare [false, true, false, false] [false, true] tail).1 ==
    some ([true], tail)) "equal zero-padded words"
  check ((literalCompare [false, true] [true] tail).1 == some ([false], tail))
    "strictly greater word"
  check ((literalCompare [] [false, false] tail).1 == some ([true], tail))
    "empty word compared with padded zero"
  check ((literalSubtract [false, true] [true, true, true] tail).1 ==
    some ([true, true], tail)) "fixed-width underflow"
  check ((MachineBisectionMidpoint.step 5 14).1 == some 9 &&
    (MachineBisectionMidpoint.step 14 14).1 == none &&
    (MachineBisectionMidpoint.step 14 5).1 == none) "midpoint interval guard"
  IO.println "PASS addressed comparison and midpoint preserve padded words, the interval guard and the literal tape"
  let accept := fun x : Nat => (decide (7 ≤ x), 100 + x)
  let search := MeasuredFactorBisectionControl.searchAddressedArithmetic accept 13
  check (search.factor == 7 && search.trials == 3 && search.trialWork == 317 &&
    search.controlWork ≤ MeasuredFactorBisectionControl.addressedArithmeticBudget 4)
    "addressed factor control"
  let singleton := MeasuredFactorBisectionControl.searchAddressedArithmetic accept 1
  check (singleton.factor == 1 && singleton.trials == 0 && singleton.trialWork == 0)
    "no trial on singleton interval"
  IO.println "PASS addressed factor control returns seven, three reached trials and the exact mixed-branch oracle bill"
