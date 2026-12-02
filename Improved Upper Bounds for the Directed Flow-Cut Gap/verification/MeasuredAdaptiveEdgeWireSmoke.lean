import DirectedFlowCutGap.MeasuredAdaptiveEdgeWire

open DirectedFlowCutGap BinaryFractionalWalkOracle BinaryRational BinaryArithmetic
open scoped NNRat

def main : IO Unit := do
  let A : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let w : RationalEdgeThresholds.Weights 2 := #v[#v[zero,one],#v[zero,zero]]
  let catalogue : MeasuredAdaptiveEdgeWire.Catalogue :=
    fun n => MeasuredEdgeBudgetLookup.pack (Vector.ofFn (n := n-1) fun _ => some ⟨1,true⟩)
  let source := MeasuredRescaleWire.encode A w
  let width := FairBitWords.width (RationalWeakFamily.edgeRounds 2 1)
  let suffix : Bits := [true,false,true,false]
  let tape := List.replicate width false ++ suffix
  let full := MeasuredAdaptiveEdgeWire.draw catalogue source 1 tape
  match full.1 with
  | some ⟨2,some ((some cut,_),(rest,used))⟩ =>
    let expected : Finset (Fin 2 × Fin 2) := {(0,1)}
    unless decide (cut = expected) && rest == suffix && used == width && 0 < full.2 &&
        full.2 ≤ MeasuredRescaleWire.unpackBudget 2 source.length +
          MeasuredAdaptiveEdgeWire.controlBudget 2 source.length 4 do
      throw (IO.userError "the charged adaptive draw changed the original cut, suffix, or control bound")
  | _ => throw (IO.userError "the charged adaptive draw failed on the original one-arc frame")
  let inaccessible : MeasuredAdaptiveEdgeWire.Catalogue := fun n =>
    dbg_trace "unexpected measured adaptive catalogue access"
    catalogue n
  let smallWeight := (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat (3/4))).1
  let small : RationalEdgeThresholds.Weights 2 := #v[#v[zero,smallWeight],#v[zero,zero]]
  match (MeasuredAdaptiveEdgeWire.draw inaccessible (MeasuredRescaleWire.encode A small) 1 (false::suffix)).1 with
  | some ⟨2,some ((some cut,_),(rest,used))⟩ =>
    unless decide (cut = ∅) && rest == suffix && used == 1 do
      throw (IO.userError "the charged singleton branch changed the empty cut or suffix")
  | _ => throw (IO.userError "the charged singleton branch did not return a cut")
  let invalid := MeasuredAdaptiveEdgeWire.draw inaccessible [true] 1 tape
  unless invalid.1.isNone && invalid.2 == (MeasuredRescaleWire.unpackPaid [true]).2 do
    throw (IO.userError "the invalid frame performed control work beyond parsing")
  IO.println s!"PASS charged adaptive original input, exact suffix, lazy catalogue and parser-only refusal, charge {full.2}"
