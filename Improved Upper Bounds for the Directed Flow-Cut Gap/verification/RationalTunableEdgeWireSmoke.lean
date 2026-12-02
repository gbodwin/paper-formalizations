import DirectedFlowCutGap.RationalTunableEdgeWire

open DirectedFlowCutGap BinaryFractionalWalkOracle BinaryRational BinaryArithmetic
open scoped NNRat

def main : IO Unit := do
  let A : Adjacency 2 := #v[#v[false, true], #v[false, false]]
  let w : RationalEdgeThresholds.Weights 2 := #v[#v[zero, one], #v[zero, zero]]
  let catalogue : RationalTunableEdgeWire.Catalogue := fun _ => Vector.ofFn fun _ => some ⟨1, true⟩
  let source := MeasuredRescaleWire.encode A w
  let width := FairBitWords.width (RationalWeakFamily.edgeRounds 6 1)
  let suffix : Bits := [true, false, true, false]
  let tape := List.replicate width false ++ suffix
  match RationalTunableEdgeWire.draw catalogue 3 source 1 tape with
  | some ⟨2, some ((some cut, _), (rest, used))⟩ =>
    let expected : Finset (Fin 2 × Fin 2) := {(0, 1)}
    unless decide (cut = expected) && rest == suffix && used == width do
      throw (IO.userError "the tunable original-frame draw changed the cut or unread suffix")
  | _ => throw (IO.userError "the supplied stable table did not yield an original-frame cut")
  let inaccessible : RationalTunableEdgeWire.Catalogue := fun n =>
    dbg_trace "unexpected tunable catalogue access"
    catalogue n
  unless (RationalTunableEdgeWire.draw inaccessible 0 source 1 tape).isNone &&
      (RationalTunableEdgeWire.draw catalogue 3 [true] 1 tape).isNone do
    throw (IO.userError "the tunable original-frame draw accepted an invalid argument")
  IO.println "PASS original-frame draw and unread tape, zero precision skipped catalogue, malformed input rejected"
