import DirectedFlowCutGap.RationalHorizonEdgeWire

open DirectedFlowCutGap BinaryFractionalWalkOracle BinaryRational BinaryArithmetic
open scoped NNRat

def main : IO Unit := do
  let adjacency : Adjacency 5 := Vector.ofFn fun i =>
    Vector.ofFn fun j => decide (i = 0 ∧ j = 1)
  let nearUnit : Fraction := ⟨(17 : Nat).bits, (16 : Nat).bits, by decide⟩
  let weights : RationalEdgeThresholds.Weights 5 := Vector.ofFn fun i =>
    Vector.ofFn fun j => if i = 0 ∧ j = 1 then nearUnit else zero
  let total := RationalEdgeDecomposition.originalTotal adjacency weights
  let arcHorizon := RationalOriginalEdgeFamily.horizon adjacency weights 2 1
  let minTuned := RationalWeakFamily.edgeRounds 5 total
  unless total == 17 / 16 && arcHorizon ≤ minTuned do
    throw (IO.userError "fixture missed the exact near-unit arc branch")
  let lazyTable : Unit → Vector (Option RationalStrictBudget.Threshold) 4 := fun _ =>
    dbg_trace "unexpected near-unit profile generation"
    Vector.replicate 4 none
  let history ← match RationalAdaptiveHorizonChoice.chooseFastUsing lazyTable adjacency weights with
    | some history => pure history
    | none => throw (IO.userError "near-unit family refused")
  unless history.cuts.length == arcHorizon do
    throw (IO.userError s!"near-unit family length {history.cuts.length}, expected {arcHorizon}")
  let source := MeasuredRescaleWire.encode adjacency weights
  let width := FairBitWords.width arcHorizon
  let suffix : Bits := [true, false, true, false]
  let tape := List.replicate width false ++ suffix
  match RationalHorizonEdgeWire.draw source 1 tape with
  | some ⟨5, some ((some cut, _), (rest, used))⟩ =>
    unless decide (cut = {(0, 1)}) && rest == suffix && used == width do
      throw (IO.userError "near-unit draw changed the cut or unread tape")
  | _ => throw (IO.userError "near-unit original frame draw refused")
  IO.println s!"PASS five-vertex 17/16 original frame, factor two, horizon {arcHorizon} at most {minTuned}, {width} consumed bits and exact unread tape"
