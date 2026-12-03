import DirectedFlowCutGap.GroupedEdgeFairTape

open DirectedFlowCutGap
open BinaryRational (one zero)

private def dense : Vector (Vector Bool 4) 4 := Vector.ofFn fun u => Vector.ofFn fun v => u != v
private def lengths : RationalEdgeThresholds.Weights 4 :=
  Vector.ofFn fun u => Vector.ofFn fun v => if u.val < 2 ∧ 2 ≤ v.val then one else zero

def main : IO Unit := do
  let required : Finset (Fin 4 × Fin 4) := {(0,2),(0,3),(1,2),(1,3)}
  let result := GroupedEdgeFairTape.draw dense lengths 1 [true,false,true]
  let some ((some cut,_),(rest,used)) := result.1 | throw (IO.userError "valid tape did not yield a group cut")
  unless cut == required && rest == [true] && used == 2 do
    throw (IO.userError "group draw changed the cut or exact suffix")
  IO.println s!"PASS shorter grouped family returns the demanded cut and exact unread suffix, recorded draw fee {result.2}"
  unless (GroupedEdgeFairTape.draw dense lengths 1 []).1.isNone do
    throw (IO.userError "group draw accepted a depleted tape")
  IO.println "PASS grouped draw releases no cut on insufficient tape"
