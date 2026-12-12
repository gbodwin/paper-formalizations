import DirectedFlowCutGap.PhysicalCertificateMaskReads

open DirectedFlowCutGap
open RationalExactEdgeOracle (Edge)
open StoredCorridorCutMask (Mask)
open PhysicalCertificateMaskReads

def main : IO Unit := do
  let mask : Mask 2 := #v[false,true,false,false]
  let source := [false,true,false]
  let ready := prepareMeteredCache mask source
  let first : List (Edge 2) := [(1,1),(0,1)]
  let second : List (Edge 2) := [(1,0),(1,0),(0,0)]
  let some (a,restA,feeA) := lookupCached ready first
    | throw (IO.userError "first read refused")
  let some (b,restB,feeB) := lookupCached ready second
    | throw (IO.userError "second read refused")
  unless a == [[false],[true]] && b == [[false],[false],[false]] &&
      restA == source && restB == source && ready.operations > (prepareCached mask source).operations &&
      ready.operations ≤ prepareBudget 2+cacheCost (AddressedVectorSetup.heapBudget 4 5 1)+4 &&
      feeA ≤ lookupBudget 2 first.length && feeB ≤ lookupBudget 2 second.length do
    throw (IO.userError "reused mask heap changed its flags, tape or fee bound")
  IO.println "PASS charged cache installation preserves both addressed lookup batches and tape"
