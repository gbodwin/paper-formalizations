import DirectedFlowCutGap.AddressedShortcutMatrix

open DirectedFlowCutGap

private def input : EncodedShortcutReachability.Input 4 :=
  ⟨#v[#v[false,true,false,false],#v[false,false,true,false],
    #v[false,true,false,true],#v[true,false,false,false]],#v[false,true,true,false]⟩

private def original {m : ℕ} (D : EncodedShortcutReachability.Input m) :
    RetainedGridState.PairFlags m × ℕ :=
  let storage : ClosedShortcutMatrix.Storage :=
    ⟨ImmutableReferenceSimulation.BitState 1,fun table => AddressedClosedBooleanMatrix.pack table [],
      AddressedClosedBooleanMatrix.read⟩
  let flags := AddressedFlagVector.pack D.removed []
  let output := ClosedShortcutMatrix.runUsingFlags storage D (AddressedFlagVector.read flags.1)
  (output.1,flags.2+output.2+4)

def main : IO Unit := do
  let found := AddressedShortcutMatrix.runWithAddressedFlags input
  let reference := original input
  unless found.1 == reference.1 && found.1 == input.materialize.adjacency &&
      found.2 == reference.2 && found.2 > 0 do
    throw (IO.userError "the retained shortcut evaluator changed a raw addressed result or fee")
  IO.println "PASS retained pivot and adjacency reads preserve the complete table and exact reference charge"
  let empty : EncodedShortcutReachability.Input 0 := ⟨#v[],#v[]⟩
  let emptyFound := AddressedShortcutMatrix.runWithAddressedFlags empty
  unless emptyFound.1.toList.isEmpty && emptyFound.2 == (original empty).2 && emptyFound.2 > 0 do
    throw (IO.userError "the retained empty table changed the reference setup charge")
  IO.println "PASS the retained empty table preserves its exact setup charge"
