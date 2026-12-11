import DirectedFlowCutGap.RationalResidualInventoryWire

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights demands)
open RationalCertifiedShortUniformSearch (constraints)
open RationalCertifiedResidualUniform (certifiedPaid residualBound inventoryCuts inventoryFamilyCount inventorySearch)
open RationalExactEdgeOracle (checkDemandCut)
open RationalShortUniformSearch (loss)
open RationalResidualInventoryWire (draw tapeBudget)

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def mixed : Adjacency 3 :=
  #v[#v[false,true,false],#v[false,false,true],#v[false,false,false]]

private def mixedWeights : Weights 3 :=
  #v[#v[zero,word 1,zero],#v[zero,zero,word (1/4)],#v[zero,zero,zero]]

private def chain : Adjacency 4 :=
  #v[#v[false,true,false,false],#v[false,false,true,false],#v[false,false,false,true],#v[false,false,false,false]]

private def chainWeights : Weights 4 :=
  #v[#v[zero,word (1/3),zero,zero],#v[zero,zero,word (1/3),zero],
    #v[zero,zero,zero,word (1/3)],#v[zero,zero,zero,zero]]

def main : IO Unit := do
  let original := demands mixed mixedWeights
  let paid := certifiedPaid mixed mixedWeights
  unless original.length == 5 && constraints mixed mixedWeights == {(1,2)} &&
      paid == {(0,1)} && residualBound mixed mixedWeights == ∅ &&
      inventoryCuts mixed mixedWeights == [paid] && inventorySearch mixed mixedWeights == some [paid] &&
      checkDemandCut mixed original paid do
    throw (IO.userError "the paid cut must meet both reachable original demands and omit the irrelevant unpaid arc")
  let literal := MeasuredRescaleWire.encode mixed mixedWeights
  match draw literal 0 [],draw literal 0 [true,false] with
  | some ⟨3,some ((some a,0),([],0))⟩, some ⟨3,some ((some b,0),([true,false],0))⟩ =>
    unless tapeBudget mixed mixedWeights 0 == 0 && a == paid && b == paid do
      throw (IO.userError "the zero-coordinate literal must produce the same certified cut on both tapes")
  | _,_ => throw (IO.userError "the certified literal cut must use no tape at zero trials")
  IO.println "PASS the zero-coordinate literal emits the single certified paid cut and preserves empty or nonempty tape at zero trials"
  let original := demands chain chainWeights
  let pending := residualBound chain chainWeights
  let inventory := inventoryCuts chain chainWeights
  match inventorySearch chain chainWeights with
  | some cuts =>
    unless original.length == 7 && pending == {(0,1),(1,2),(2,3)} &&
        inventory.length == 7 && inventoryFamilyCount chain chainWeights == 2800 &&
        cuts.length == 3 && loss chain chainWeights cuts == 1 &&
        cuts.all (checkDemandCut chain original) do
      throw (IO.userError s!"the remaining corridor needs the exact three-slot optimum, got {cuts.length} slots and ratio {(loss chain chainWeights cuts : ℚ)}")
    IO.println "PASS three residual coordinates generate seven valid cuts and 2800 short families with exact optimum ratio one"
    let literal := MeasuredRescaleWire.encode chain chainWeights
    let accepted := draw literal 1 [false,false,true,false]
    let rejected := draw literal 1 [true,true,false,true]
    match accepted,rejected with
    | some ⟨4,some ((some selected,_),([true,false],2))⟩, some ⟨4,some ((none,_),([false,true],2))⟩ =>
      unless cuts.head? == some selected && tapeBudget chain chainWeights 1 == 2 do
        throw (IO.userError "the accepted word must return the first cut")
      IO.println "PASS the two-bit literal sampler returns the first cut or rejection with the exact unread suffix"
    | _,_ => throw (IO.userError "the residual literal draw did not preserve the expected outcomes and suffixes")
  | none => throw (IO.userError "the residual search returned no family")
  unless (draw [false,true] 1 [true]).isNone do
    throw (IO.userError "a malformed source must fail before drawing")
  IO.println "PASS the malformed source refuses before drawing"
