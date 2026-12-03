import DirectedFlowCutGap.StoredThresholdCoordinates

open DirectedFlowCutGap

private def entries : Vector (Vector MeasuredDistanceCoordinates.Entry 2) 2 :=
  #v[#v[(true,0),(false,2^90+5)],#v[(false,7),(true,13)]]

def main : IO Unit := do
  let bank := StoredThresholdCoordinates.prepare entries
  let yes := StoredThresholdCoordinates.flag bank.1 (0 : Fin 2) (0 : Fin 2)
  let no := StoredThresholdCoordinates.flag bank.1 (0 : Fin 2) (1 : Fin 2)
  let wide := StoredThresholdCoordinates.coordinate bank.1 (0 : Fin 2) (1 : Fin 2)
  let ordinary := StoredThresholdCoordinates.coordinate bank.1 (1 : Fin 2) (0 : Fin 2)
  unless yes.1 && !no.1 && wide.1 == 2^90+5 && ordinary.1 == 7 do
    throw (IO.userError "the addressed bank changed a flag or a retained coordinate")
  unless bank.2 ≤ StoredThresholdCoordinates.prepareBudget 2 91 &&
      no.2 ≤ StoredThresholdCoordinates.flagBudget 2 91 &&
      wide.2 ≤ StoredThresholdCoordinates.coordinateBudget 2 91 && no.2 < wide.2 do
    throw (IO.userError "the flag and coordinate reads exceeded their recorded envelopes")
  IO.println s!"PASS addressed coordinates restore 91-bit and ordinary values, with flag-only charge {no.2} and coordinate charge {wide.2}"
