import DirectedFlowCutGap.AddressedHeapReplicaPreparation
import DirectedFlowCutGap.ClosedPortInputLayout
import DirectedFlowCutGap.ClosedShortcutMatrix

open DirectedFlowCutGap EncodedUnitCostReplication EncodedPortPreparation
open RawNonnegativeRational (Code)

example {n : ℕ} (D : Input n) :
    BinaryPortPreparation.buildWithMeasuredSurvivors (n := n) (D := D) =
      BinaryPortPreparation.buildWithMeasuredSurvivors D := rfl

private def digits (values : List Code) : List (ℕ × ℕ) :=
  values.map fun code => (code.num,code.den)

def main : IO Unit := do
  let D : Input 2 := ⟨#v[#v[false,true],#v[false,false]],#v[Code.zero,Code.one],#v[Code.one,Code.one]⟩
  let ports := (ClosedPortInputLayout.run D (lowMask D)).1
  let closed := ClosedShortcutMatrix.run ports
  let matrix : EncodedShortcutReachability.Input.Matrix (3*2) := ⟨closed.1,closed.2⟩
  let expected := EncodedUnitCostPreparation.buildFromMatrix D ports
    (MeasuredSurvivorPreparation.portWeight D.weights) matrix
  let reached := MeasuredSurvivorPreparation.buildUsing AddressedHeapHeavyResidual.matrix D ports D.weights matrix
  let actual := reached.1
  unless actual.size == 5 && (actual.ports.toList.map Fin.val) == [1,2,3,4,5] &&
      actual.data.adjacency.toList.map Vector.toList == expected.data.adjacency.toList.map Vector.toList &&
      digits actual.data.weights.toList == [(1,1),(0,1),(0,1),(0,1),(0,1)] &&
      digits actual.data.costs.toList == digits expected.data.costs.toList &&
      actual.work == expected.work && 0 < reached.2 do
    throw (IO.userError "the retained survivor builder changed the selected layout, rational fields or work")
  IO.println "PASS the addressed closed-port survivor builder retains five ordered labels, all induced cells, rational fields and the original fee"
  let empty : Input 0 := ⟨#v[],#v[],#v[]⟩
  let ports := (ClosedPortInputLayout.run empty #v[]).1
  let closure := ClosedShortcutMatrix.run ports
  let result := MeasuredSurvivorPreparation.buildUsing AddressedHeapHeavyResidual.matrix empty ports #v[] ⟨closure.1,closure.2⟩
  unless result.1.size == 0 && result.1.data.adjacency.toList.isEmpty && 0 < result.2 do
    throw (IO.userError "the empty survivor builder changed the shape or lost its initial charge")
  IO.println "PASS the empty addressed closed-port survivor layout retains its initial charge"
