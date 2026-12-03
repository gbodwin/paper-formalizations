import DirectedFlowCutGap.DistancePotentialCover

open DirectedFlowCutGap
open BinaryRational (Fraction zero)

private def arc (u v : Fin 3) : Bool := (u == 0 && v == 1) || (u == 1 && v == 2)
private def graph : BinaryFractionalWalkOracle.Adjacency 3 :=
  Vector.ofFn fun u => Vector.ofFn fun v => arc u v
private def half : Fraction := ⟨[true],[false,true],by decide⟩
private def weights : RationalEdgeThresholds.Weights 3 :=
  Vector.ofFn fun u => Vector.ofFn fun v => if arc u v then half else zero

private def masks {n : Nat} (cut : Finset (Fin n × Fin n)) : List Bool :=
  (List.finRange n).flatMap fun u => (List.finRange n).map fun v => decide ((u,v) ∈ cut)

def main : IO Unit := do
  let source := MeasuredRescaleWire.encode graph weights
  let computed := MeasuredDistanceCoordinates.prepare source
  let some ⟨n,(_,period,entries)⟩ := computed.1 | throw (IO.userError "original graph was rejected")
  if h : n = 3 then
    let getEntry := fun (u v : Fin 3) => (entries.get (u.cast h.symm)).get (v.cast h.symm)
    unless period == 4 && getEntry 0 1 == (false,2) && getEntry 0 2 == (true,4) &&
        getEntry 2 0 == (false,4) && getEntry 2 2 == (false,0) &&
        computed.2 ≤ MeasuredDistanceCoordinates.prepareBudget source.length do
      throw (IO.userError "the literal reader lost its exact threshold distinction or exceeded its charge")
    IO.println s!"PASS literal graph period {period} with exact reachable threshold flags and clipped coordinates; recorded preparation work {computed.2}"
  else
    throw (IO.userError "reader changed the original dimension")
  unless (MeasuredDistanceCoordinates.prepare (source ++ [false])).1.isNone do
    throw (IO.userError "the literal reader accepted trailing bits")
  IO.println "PASS the measured coordinate reader rejected trailing graph bits"
  let grouped := DistancePotentialCover.Grouped.familyOnSource source
  let some ⟨size,new⟩ := grouped.1 | throw (IO.userError "measured family declined valid input")
  let reference := DistancePotentialCover.Grouped.family graph weights
  unless size == 3 && new.map masks == reference.map masks && grouped.2 == computed.2 &&
      (DistancePotentialCover.Grouped.familyOnSource (source ++ [false])).1.isNone do
    throw (IO.userError "measured grouping changed the family or parser outcome")
  IO.println s!"PASS original wire preserves the ordered {new.length} grouped cuts and the preparation receipt"
