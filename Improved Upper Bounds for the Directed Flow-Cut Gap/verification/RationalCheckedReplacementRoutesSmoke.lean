import DirectedFlowCutGap.RationalCheckedReplacementRoutes

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalCheckedReplacementRoutes (accepts liftCut shortRoute)
open RationalExactEdgeOracle (Edge)

private def original : Adjacency 3 := #v[#v[false,true,true],#v[false,false,true],#v[false,false,false]]
private def chain : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[false,false,false]]
private def broken : Adjacency 3 := #v[#v[false,true,false],#v[false,false,false],#v[false,false,false]]
private def extra : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[true,false,false]]
private def half : BinaryRational.Fraction := ⟨(1 : Nat).bits,(2 : Nat).bits,by decide⟩
private def inputWeights (shortcut : BinaryRational.Fraction) : Weights 3 :=
  let z := BinaryRational.zero
  #v[#v[z,half,shortcut],#v[z,z,half],#v[z,z,z]]

def main : IO Unit := do
  let w := inputWeights BinaryRational.one
  unless decide (accepts original chain w = true ∧
      shortRoute chain w ((0,2) : Edge 3) = some [(0,1),(1,2)]) do
    throw (IO.userError "the equal-length positive bypass should be accepted")
  IO.println "PASS the retained positive two-arc route replaces the unit shortcut"
  unless decide (liftCut original chain w {(0,1)} = {(0,1),(0,2)} ∧
      liftCut original chain w {(1,2)} = {(1,2),(0,2)}) do
    throw (IO.userError "both lifts must also cut the original bypassed shortcut")
  IO.println "PASS each retained cut lifts to the original shortcut and its own arc"
  unless decide (accepts original broken w = false ∧ accepts original extra w = false ∧
      accepts original chain (inputWeights half) = false) do
    throw (IO.userError "a missing, external, or too-long route must be rejected")
  IO.println "PASS incomplete, non-subgraph, and excessive-length proposals decline"
