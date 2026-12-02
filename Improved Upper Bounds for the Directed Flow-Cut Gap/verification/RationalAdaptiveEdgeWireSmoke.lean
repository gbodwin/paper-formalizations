import DirectedFlowCutGap.RationalAdaptiveEdgeWire

open DirectedFlowCutGap BinaryFractionalWalkOracle BinaryRational BinaryArithmetic
open scoped NNRat

def main : IO Unit := do
  let A : Adjacency 2 := #v[#v[false, true], #v[false, false]]
  let w : RationalEdgeThresholds.Weights 2 := #v[#v[zero, one], #v[zero, zero]]
  let catalogue : RationalAdaptiveEdgeWire.Catalogue := fun _ => Vector.ofFn fun _ => some ⟨1, true⟩
  let source := MeasuredRescaleWire.encode A w
  let width := FairBitWords.width (RationalWeakFamily.edgeRounds 2 1)
  let suffix : Bits := [true, false, true, false]
  let tape := List.replicate width false ++ suffix
  match RationalAdaptiveEdgeWire.draw catalogue source 1 tape with
  | some ⟨2, some ((some cut, _), (rest, used))⟩ =>
    let expected : Finset (Fin 2 × Fin 2) := {(0, 1)}
    unless decide (cut = expected) && rest == suffix && used == width do
      throw (IO.userError "the adaptive original-frame draw changed the cut or unread suffix")
  | _ => throw (IO.userError "the adaptive precision did not yield an original-frame cut")
  let inaccessible : RationalAdaptiveEdgeWire.Catalogue := fun n =>
    dbg_trace "unexpected adaptive catalogue access"
    catalogue n
  let light := (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat (3/4))).1
  let small : RationalEdgeThresholds.Weights 2 := #v[#v[zero, light], #v[zero, zero]]
  let below := MeasuredRescaleWire.encode A small
  match RationalAdaptiveEdgeWire.draw inaccessible below 1 (false :: suffix) with
  | some ⟨2, some ((some cut, _), (rest, used))⟩ =>
    unless decide (cut = ∅) && rest == suffix && used == 1 do
      throw (IO.userError "the below-unit path cut an arc or consumed bits")
  | _ => throw (IO.userError "the below-unit path failed")
  match RationalAdaptiveEdgeWire.draw inaccessible below 1 (true :: suffix) with
  | some ⟨2, some ((none, _), (rest, used))⟩ =>
    unless rest == suffix && used == 1 do
      throw (IO.userError "bounded rejection changed the unread suffix")
  | _ => throw (IO.userError "the rejected singleton draw did not report bounded failure")
  unless (RationalAdaptiveEdgeWire.draw inaccessible [true] 1 tape).isNone do
    throw (IO.userError "the adaptive original-frame draw accepted a malformed argument")
  IO.println "PASS adaptive original-frame draw, exact suffix, catalogue skipped below unit and on malformed input"
