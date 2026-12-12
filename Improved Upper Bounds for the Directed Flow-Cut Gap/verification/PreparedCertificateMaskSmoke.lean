import DirectedFlowCutGap.PhysicalCertificateMaskReads

open DirectedFlowCutGap
open RationalExactEdgeOracle (Edge)
open StoredCorridorCutMask (Mask)
open PhysicalCertificateMaskReads

def main : IO Unit := do
  let mask : Mask 2 := #v[false,true,false,false]
  let source := [false,true,false]
  let ready := prepare mask source
  let first : List (Edge 2) := [(1,1),(0,1)]
  let second : List (Edge 2) := [(1,0),(1,0),(0,0)]
  let some (a,restA,feeA) := lookup ready first
    | throw (IO.userError "first read refused")
  let some (b,restB,feeB) := lookup ready second
    | throw (IO.userError "second read refused")
  unless a == [[false],[true]] && b == [[false],[false],[false]] &&
      restA == source && restB == source && ready.operations ≤ prepareBudget 2 &&
      feeA ≤ lookupBudget 2 first.length && feeB ≤ lookupBudget 2 second.length do
    throw (IO.userError "reused mask heap changed its flags, tape or fee bound")
  IO.println "PASS one prepared certificate mask serves two addressed lookup batches and preserves the input tape"
