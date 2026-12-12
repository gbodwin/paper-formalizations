import DirectedFlowCutGap.RationalAutomaticPositiveSupport

open scoped NNRat
open DirectedFlowCutGap.RationalAutomaticPositiveSupport

def main : IO Unit := do
  unless spanBound (3/2) 2 3 == 8 && spanBound (5/2) 3 2 == 9 do
    throw (IO.userError "the automatic span must round down at the exact rational bound")
  unless spanBound 1 0 3 == 0 && spanBound 1 1 3 == 0 &&
      spanBound 0 3 2 == 0 && (run [] 1).isNone do
    throw (IO.userError "zero allowances and a malformed frame must not produce a cut list")
  IO.println "PASS automatic support spans use exact rational floors"
