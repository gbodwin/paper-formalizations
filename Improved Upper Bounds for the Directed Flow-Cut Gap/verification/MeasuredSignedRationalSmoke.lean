import DirectedFlowCutGap.MeasuredSignedRational

open DirectedFlowCutGap.MeasuredSignedRational

def main : IO Unit := do
  let a := (encode (-3/4 : ℚ)).1
  let b := (encode (5/6 : ℚ)).1
  let more := add a b
  let fewer := sub a b
  let product := mul a b
  let quotient := div a b
  let order := less a b
  unless decode a == -3/4 && decode b == 5/6 && decode more.1 == 1/12 && decode fewer.1 == -19/12 &&
      decode product.1 == -5/8 && decode quotient.1 == -9/10 && order.1 && !(less b a).1 do
    throw (IO.userError "signed binary arithmetic differs from the exact rational operations")
  let cap := stepBudget 3
  unless decide (more.2 ≤ cap ∧ fewer.2 ≤ cap ∧ product.2 ≤ cap ∧ quotient.2 ≤ cap ∧ order.2 ≤ cap) do
    throw (IO.userError "one of the reached signed rational operations exceeded the proof budget")
  IO.println s!"PASS exact signed add/subtract/multiply/divide/compare, charged {more.2}/{fewer.2}/{product.2}/{quotient.2}/{order.2} binary steps"
  let cancelled := add a (negate a)
  unless decode cancelled.1 == 0 && decode (div b cancelled.1).1 == 0 && !(less cancelled.1 zero).1 do
    throw (IO.userError "signed cancellation and division by zero changed exact behavior")
  IO.println "PASS signed cancellation compares as zero and division by zero returns exact zero"
