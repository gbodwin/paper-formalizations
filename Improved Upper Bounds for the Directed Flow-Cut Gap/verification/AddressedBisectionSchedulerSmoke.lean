import DirectedFlowCutGap.AddressedBisectionScheduler

open DirectedFlowCutGap

def main : IO Unit := do
  let accept := fun x : Nat => (decide (7 ≤ x), 100 + x)
  let some result := AddressedBisectionScheduler.search accept 13 |
    throw (IO.userError "the physically retained bisection did not terminate")
  let reference := RetainedBisectionWords.search accept 13
  unless result.factor == 7 && result.trials == 3 && result.trialWork == 317 &&
      result.factor == reference.factor && result.trials == reference.trials &&
      result.trialWork == reference.trialWork && result.controlWork > 0 &&
      result.controlWork ≤ AddressedBisectionScheduler.searchBudget 4 do
    throw (IO.userError "the physically retained search changed an oracle decision or its fee")
  IO.println "PASS the addressed-state scheduler returns seven with the exact three-trial oracle ledger and the bounded control fee"
  let some singleton := AddressedBisectionScheduler.search accept 1 |
    throw (IO.userError "the scheduler rejected a closed singleton interval")
  unless singleton.factor == 1 && singleton.trials == 0 && singleton.trialWork == 0 do
    throw (IO.userError "the scheduler called the oracle after detecting a closed interval")
  IO.println "PASS the scheduler emits and reads the stored endpoint without an oracle call on a closed interval"
