import DirectedFlowCutGap.RationalCheckedReplacementFamily

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalCheckedReplacementFamily (cuts draw)
open RationalExactEdgeOracle (Edge)

private def original : Adjacency 3 := #v[#v[false,true,true],#v[false,false,true],#v[false,false,false]]
private def chain : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[false,false,false]]
private def broken : Adjacency 3 := #v[#v[false,true,false],#v[false,false,false],#v[false,false,false]]
private def half : BinaryRational.Fraction := ⟨(1 : Nat).bits,(2 : Nat).bits,by decide⟩
private def w : Weights 3 :=
  let z := BinaryRational.zero
  #v[#v[z,half,BinaryRational.one],#v[z,z,half],#v[z,z,z]]

def main : IO Unit := do
  let X : Finset (Edge 3) := {(0,1),(0,2),(1,2)}
  unless decide (cuts original chain w = some [X] ∧ cuts original broken w = none) do
    throw (IO.userError "expected one valid lifted cut and exact refusal for the broken proposal")
  IO.println "PASS a checked two-arc family lifts to one original cut and a broken proposal declines"
  let suffix := [true,false,true]
  let some ((some found,_),unread,used) := draw original chain w 1 (false :: suffix) |
    throw (IO.userError "expected a successful checked replacement draw")
  let some ((none,_),rejectedSuffix,usedReject) := draw original chain w 1 (true :: suffix) |
    throw (IO.userError "expected one-bit bounded rejection")
  unless decide (found = X ∧ unread = suffix ∧ rejectedSuffix = suffix ∧ used = 1 ∧ usedReject = 1 ∧
      draw original broken w 1 (false :: suffix) = none) do
    throw (IO.userError "the checked family changed the selected cut, unread suffix, or refusal")
  IO.println "PASS fair one-bit acceptance and bounded rejection preserve the suffix after cut lifting"
