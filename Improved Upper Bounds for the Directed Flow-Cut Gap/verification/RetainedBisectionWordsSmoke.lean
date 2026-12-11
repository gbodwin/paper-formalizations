import DirectedFlowCutGap.RetainedBisectionWords

open DirectedFlowCutGap
open BinaryArithmetic

def main : IO Unit := do
  let accept := fun x : Nat => (decide (7 ≤ x), 100 + x)
  let retained := RetainedBisectionWords.search accept 13
  let original := MeasuredFactorBisectionControl.searchAddressedStep accept 13
  unless retained.factor == 7 && retained.trials == 3 && retained.trialWork == 317 &&
      retained.factor == original.factor && retained.trials == original.trials &&
      retained.trialWork == original.trialWork &&
      retained.controlWork ≤ RetainedBisectionWords.searchBudget 4 do
    throw (IO.userError "the typed word-retaining control changed a reached oracle trial or its fee")
  IO.println "PASS retained endpoints give factor seven and preserve the mixed three-trial oracle ledger"
  let padded := RetainedBisectionWords.run accept 4 [true,false,false,false,false] [true,false,true,true,false]
  let exhausted := RetainedBisectionWords.run accept 0 [true,true,false,false] [true,false,true,true]
  unless padded.factor == 7 && padded.trials == 3 && padded.trialWork == 317 &&
      padded.controlWork ≤ RetainedBisectionWords.runBudget 4 5 &&
      exhausted.factor == 3 && exhausted.trials == 0 && exhausted.trialWork == 0 do
    throw (IO.userError "padding or fuel exhaustion changed the endpoint result")
  IO.println "PASS padded endpoints and exhausted fuel preserve their exact numeric results"
