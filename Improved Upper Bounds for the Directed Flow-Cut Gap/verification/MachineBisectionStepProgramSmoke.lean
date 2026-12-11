import DirectedFlowCutGap.MachineBisectionStepProgram

open DirectedFlowCutGap
open BinaryArithmetic
open MachineBisectionStepProgram

private def check (ok : Bool) (label : String) : IO Unit :=
  unless ok do throw (IO.userError label)

private def literal (upper lower suffix : Bits) :=
  observe (FramedBinaryOperands.input upper lower ++ suffix) (fuel (upper.length + lower.length))

def main : IO Unit := do
  let suffix := [true, false, true]
  let openPadded := literal [false, true, true, true, false] [true, false, true, false] suffix
  check (openPadded.1 == some ([false, true, false, false, true], suffix))
    "open padded midpoint and tape"
  check ((literal [true, false] [] suffix).1 == some ([false, false], suffix))
    "open interval with zero midpoint"
  check ((literal [false, true, false] [false, true] suffix).1 == some ([true], suffix))
    "equal padded endpoints"
  check ((literal [] [true] suffix).1 == some ([true], suffix))
    "reversed endpoints"
  check ((run 5 14).1 == some 9 && (run 14 5).1 == none && (run 0 1).1 == some 0 &&
    (run 5 14).2 ≤ budget 4) "typed value and width-specific fee"
  IO.println "PASS one addressed bisection step reads both endpoints once and preserves the guard, midpoint and unread tape"
