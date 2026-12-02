import DirectedFlowCutGap.MeasuredTunableEdgeWire

open DirectedFlowCutGap BinaryFractionalWalkOracle BinaryRational BinaryArithmetic
open scoped NNRat

def main : IO Unit := do
  let A : Adjacency 2 := #v[#v[false, true], #v[false, false]]
  let w : RationalEdgeThresholds.Weights 2 := #v[#v[zero, one], #v[zero, zero]]
  let catalogue : MeasuredTunableEdgeWire.Catalogue :=
    fun n => MeasuredEdgeBudgetLookup.pack (Vector.ofFn (n := n - 1) fun _ => some ⟨1, true⟩)
  let source := MeasuredRescaleWire.encode A w
  let width := FairBitWords.width (RationalWeakFamily.edgeRounds 6 1)
  let suffix : Bits := [true, false, true, false]
  let tape := List.replicate width false ++ suffix
  match MeasuredTunableEdgeWire.draw catalogue 3 source 1 tape with
  | (some ⟨2, some ((some cut, _), (rest, used))⟩, fee) =>
    let expected : Finset (Fin 2 × Fin 2) := {(0, 1)}
    unless decide (cut = expected) && rest == suffix && used == width &&
        0 < fee && fee ≤ 2 * (1 + (BinaryRawRational.budget 8 + 3)) do
      throw (IO.userError "the packed table changed the draw or exceeded the comparison ledger")
  | _ => throw (IO.userError "the packed table did not yield an original-frame cut")
  let bad := MeasuredTunableEdgeWire.draw catalogue 3 [true] 1 tape
  unless bad.1.isNone && bad.2 == 0 do
    throw (IO.userError "the packed table ran a query for a malformed frame")
  let low := (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat (3/4))).1
  let wlow : RationalEdgeThresholds.Weights 2 := #v[#v[zero, low], #v[zero, zero]]
  let inaccessible : MeasuredTunableEdgeWire.Catalogue := fun n =>
    dbg_trace "unexpected packed tunable catalogue access"
    catalogue n
  let small := MeasuredTunableEdgeWire.draw inaccessible 3 (MeasuredRescaleWire.encode A wlow) 1 tape
  match small with
  | (some ⟨2, some ((some cut, _), _)⟩, 0) =>
    unless decide (cut = ∅) do throw (IO.userError "the below-unit entry returned a nonempty cut")
  | _ => throw (IO.userError "the below-unit entry failed or made a budget query")
  IO.println "PASS two charged queries and unread tape, skipped catalogue below unit, no queries on malformed input"
