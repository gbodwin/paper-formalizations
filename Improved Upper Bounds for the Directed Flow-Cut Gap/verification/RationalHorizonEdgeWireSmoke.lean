import DirectedFlowCutGap.RationalHorizonEdgeWire

open DirectedFlowCutGap BinaryFractionalWalkOracle BinaryRational BinaryArithmetic
open scoped NNRat

private def check (A : Adjacency 2) (w : RationalEdgeThresholds.Weights 2)
    (length : Nat) (expected : Finset (Fin 2 × Fin 2)) : IO Nat := do
  let source := MeasuredRescaleWire.encode A w
  match RationalHorizonEdgeWire.prepare source with
  | some ⟨2, H⟩ =>
    unless H.cuts.length == length do
      throw (IO.userError s!"family length {H.cuts.length}, expected {length}")
  | _ => throw (IO.userError "original frame did not prepare the family")
  let width := FairBitWords.width length
  let suffix : Bits := [true,false,true,false]
  let tape := List.replicate width false ++ suffix
  match RationalHorizonEdgeWire.draw source 1 tape with
  | some ⟨2, some ((some cut,_),(rest,used))⟩ =>
    unless decide (cut = expected) && rest == suffix && used == width do
      throw (IO.userError "draw changed the demanded cut or unread tape")
  | _ => throw (IO.userError "original frame draw failed")
  pure width

def main : IO Unit := do
  let oneArc : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let oneWeight : RationalEdgeThresholds.Weights 2 := #v[#v[zero,one],#v[zero,zero]]
  let twoArcs : Adjacency 2 := #v[#v[false,true],#v[true,false]]
  let twoWeights : RationalEdgeThresholds.Weights 2 := #v[#v[zero,one],#v[one,zero]]
  let countOne := RationalOriginalEdgeFamily.horizon oneArc oneWeight 1 1
  let tuneOne := RationalWeakFamily.edgeRounds 2 1
  let countTwo := RationalOriginalEdgeFamily.horizon twoArcs twoWeights 1 2
  let tuneTwo := RationalWeakFamily.edgeRounds 2 2
  unless countOne < tuneOne && tuneTwo < countTwo do
    throw (IO.userError "fixtures do not exercise opposite horizon choices")
  let usedOne ← check oneArc oneWeight countOne {(0,1)}
  let usedTwo ← check twoArcs twoWeights tuneTwo {(0,1),(1,0)}
  let emptyWeights : RationalEdgeThresholds.Weights 2 := #v[#v[zero,zero],#v[zero,zero]]
  let usedEmpty ← check oneArc emptyWeights 1 ∅
  unless (RationalHorizonEdgeWire.draw [] 1 []).isNone do
    throw (IO.userError "malformed source was accepted")
  IO.println s!"PASS arc-count horizon {countOne} over {tuneOne} ({usedOne} bits), tuned horizon {tuneTwo} over {countTwo} ({usedTwo} bits), below-unit singleton ({usedEmpty} bit) and malformed refusal"
