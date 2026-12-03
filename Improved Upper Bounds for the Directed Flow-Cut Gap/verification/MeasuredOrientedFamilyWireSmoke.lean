import DirectedFlowCutGap.MeasuredOrientedFamilyWire

open DirectedFlowCutGap
open BinaryRational (one)

private def half : BinaryRational.Fraction := ⟨[true],[false,true],by decide⟩
private def dense : BinaryFractionalWalkOracle.Adjacency 5 :=
  Vector.ofFn fun u => Vector.ofFn fun v => u != v
private def demanded (u v : Fin 5) : Bool :=
  (u == 0 && v == 3) || (u == 1 && v == 4) || (u == 2 && (v == 3 || v == 4))
private def weights : RationalEdgeThresholds.Weights 5 :=
  Vector.ofFn fun u => Vector.ofFn fun v => if demanded u v then one else half
private def mask {n : Nat} (cut : Finset (Fin n × Fin n)) : List Bool :=
  (List.finRange n).flatMap fun u => (List.finRange n).map fun v => decide ((u,v) ∈ cut)

def main : IO Unit := do
  let raw := MeasuredRescaleWire.encode dense weights
  let tape := [true,false,false,true]
  let sample := MeasuredOrientedFamilyWire.drawOnSource raw 1 tape
  let some ⟨n,some ((some cut,fee),(rest,used))⟩ := sample.1
    | throw (IO.userError "the measured reversed family did not produce a cut")
  let some ((some reference,referenceFee),(referenceRest,referenceUsed)) :=
    (GroupedEdgeFairTape.draw dense weights 1 tape).1
    | throw (IO.userError "the typed reference did not produce a cut")
  unless n == 5 && mask cut == mask reference && fee == referenceFee && rest == referenceRest &&
      used == referenceUsed && rest == [true] && used == 3 &&
      sample.2 ≤ MeasuredOrientedFamilyWire.drawBudget raw.length 1 do
    throw (IO.userError "the raw draw changed the reversed cut, fee, suffix or source work bound")
  IO.println s!"PASS measured literal two-sided sampler preserves the reference cut and unread bit, total recorded work {sample.2}"
  let depleted := MeasuredOrientedFamilyWire.drawOnSource raw 1 []
  let malformed := MeasuredOrientedFamilyWire.drawOnSource (raw ++ [false]) 1 tape
  let some ⟨size,none⟩ := depleted.1 | throw (IO.userError "depleted tape did not retain the validated graph")
  unless size == 5 && malformed.1.isNone do
    throw (IO.userError "valid-input tape failure and malformed parsing were confused")
  IO.println "PASS malformed source and depleted tape remain distinct"
  let rejected := MeasuredOrientedFamilyWire.drawOnSource raw 1 [true,false,true,true]
  let some ⟨size,some ((none,_),(unread,used))⟩ := rejected.1
    | throw (IO.userError "the out-of-range trial did not return bounded rejection")
  unless size == 5 && unread == [true] && used == 3 do
    throw (IO.userError "bounded rejection did not preserve the exact unread suffix")
  IO.println "PASS bounded rejection consumes three bits and preserves the unread suffix"
