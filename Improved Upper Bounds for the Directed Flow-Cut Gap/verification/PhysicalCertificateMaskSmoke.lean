import DirectedFlowCutGap.PhysicalCertificateMaskReads

open DirectedFlowCutGap
open RationalExactEdgeOracle (Edge)
open StoredCorridorCutMask (Mask)
open PhysicalCertificateMaskReads (gather budget)

def main : IO Unit := do
  let mask : Mask 2 := #v[false,true,true,false]
  let query : List (Edge 2) := [(0,1),(1,1),(1,0),(0,1)]
  let suffix := [true,false,false]
  let some out := gather mask query suffix | throw (IO.userError "addressed mask gather refused")
  unless out.words == [[true],[false],[true],[true]] && out.state.source == suffix &&
      out.operations > 0 && out.operations ≤ budget 2 query.length do
    throw (IO.userError "addressed mask gather changed bits or tape")
  let noneMask : Mask 0 := #v[]
  let some empty := gather noneMask [] suffix | throw (IO.userError "empty mask gather refused")
  unless empty.words.isEmpty && empty.state.source == suffix && empty.operations ≤ budget 0 0 do
    throw (IO.userError "empty mask gather changed words or tape")
  IO.println "PASS physical trie loads return ordered certificate flags and preserve the actual unread tape"
