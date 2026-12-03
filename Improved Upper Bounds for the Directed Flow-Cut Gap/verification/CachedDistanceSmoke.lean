import DirectedFlowCutGap.CachedDistanceTable

open DirectedFlowCutGap
open BinaryRational

private def arc (u v : Fin 4) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 0) ||
    (u == 1 && v == 2) || (u == 0 && v == 2)

private def graph : BinaryFractionalWalkOracle.Adjacency 4 :=
  Vector.ofFn fun u => Vector.ofFn fun v => arc u v

private def half : Fraction := ⟨[true], [false,true], by decide⟩

private def weights : RationalEdgeThresholds.Weights 4 :=
  Vector.ofFn fun u => Vector.ofFn fun v =>
    if u == 0 && v == 2 then one else if v == 2 then half else zero

def main : IO Unit := do
  let raw := CachedDistanceTable.binaryTable graph weights
  let measured := CachedDistanceTable.measuredTable graph weights
  let table := measured.1
  for u in List.finRange 4 do
    for v in List.finRange 4 do
      unless (table.get v).get u == RationalSparsestEdgeDistances.distance graph weights (u,v) do
        throw (IO.userError "distance-only cache disagreed with the witness-producing routine")
  unless (table.get 2).get 0 == some (decode half).value &&
      (table.get 1).get 0 == some 0 && ((table.get 3).get 0).isNone &&
      raw.2 ≤ 4*CachedDistanceTable.columnWork 4 2+5 do
    throw (IO.userError "cache lost a zero cycle, a cheaper path, or an absent path")
  IO.println s!"PASS all sixteen cached distances match exact witnesses, including a zero cycle and an absent path; binary walk recorded work {raw.2}, normalized table recorded work {measured.2}"
