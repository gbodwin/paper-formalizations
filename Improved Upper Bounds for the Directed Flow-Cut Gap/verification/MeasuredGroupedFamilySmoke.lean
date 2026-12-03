import DirectedFlowCutGap.MeasuredGroupedFamilyWire

open DirectedFlowCutGap
open BinaryRational (Fraction zero)

private def mask {n : Nat} (cut : Finset (Fin n × Fin n)) : List Bool :=
  (List.finRange n).flatMap fun u => (List.finRange n).map fun v => decide ((u,v) ∈ cut)

private def actual (u v : Fin 4) : Bool := u != v

private def dense : BinaryFractionalWalkOracle.Adjacency 4 :=
  Vector.ofFn fun u => Vector.ofFn fun v => actual u v

private def half : Fraction := ⟨[true],[false,true],by decide⟩
private def unitLength : Fraction := ⟨[true],[true],by decide⟩
private def wide : Fraction :=
  ⟨(2^70+1 : Nat).bits,(2^71 : Nat).bits,by rw [BinaryArithmetic.value_bits]; decide⟩

private def weights : RationalEdgeThresholds.Weights 4 :=
  Vector.ofFn fun u => Vector.ofFn fun v =>
    if !actual u v then zero
    else if (v == 3 && (u == 0 || u == 1)) || (u == 2 && v == 0) then unitLength
    else if u == 0 && v == 1 then wide
    else half

def main : IO Unit := do
  let source := MeasuredRescaleWire.encode dense weights
  let paid := MeasuredGroupedFamilyWire.familyOnSourcePaid source
  let reference := DistancePotentialCover.Grouped.family dense weights
  let some ⟨size,cuts⟩ := paid.1 | throw (IO.userError "literal dense graph was rejected")
  let some ⟨_,(_,period,_)⟩ := (MeasuredDistanceCoordinates.prepare source).1
    | throw (IO.userError "literal dense graph had no common period")
  unless size == 4 && period.size > 70 && cuts.length > 1 &&
      cuts.map Finset.card == [6,6,7,7] && cuts.map mask == reference.map mask &&
      paid.2 ≤ MeasuredGroupedFamilyWire.budget source.length do
    throw (IO.userError "measured scheduling changed the original ordered dense family or exceeded its fee")
  IO.println s!"PASS dense literal graph with {period.size}-bit period, {cuts.length} ordered cuts, recorded work {paid.2}"
  let bad := MeasuredGroupedFamilyWire.familyOnSourcePaid (source ++ [false])
  unless bad.1.isNone && bad.2 ≤ MeasuredGroupedFamilyWire.budget (source.length+1) do
    throw (IO.userError "trailing graph bits should be rejected within the budget")
  IO.println "PASS exact malformed refusal with a recorded work bound"
  let emptyGraph : BinaryFractionalWalkOracle.Adjacency 0 := #v[]
  let emptyWeights : RationalEdgeThresholds.Weights 0 := #v[]
  let emptySource := MeasuredRescaleWire.encode emptyGraph emptyWeights
  let empty := MeasuredGroupedFamilyWire.familyOnSourcePaid emptySource
  let some ⟨vertices,emptyCuts⟩ := empty.1 | throw (IO.userError "zero-vertex graph was rejected")
  unless vertices == 0 && emptyCuts.map Finset.card == [0,0] &&
      empty.2 ≤ MeasuredGroupedFamilyWire.budget emptySource.length do
    throw (IO.userError "zero groups did not produce the two empty cuts")
  IO.println "PASS zero-vertex literal graph returns exactly two empty cuts"
