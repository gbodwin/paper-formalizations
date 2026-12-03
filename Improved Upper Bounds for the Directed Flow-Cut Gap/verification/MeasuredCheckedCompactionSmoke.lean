import DirectedFlowCutGap.MeasuredCheckedCompaction
import DirectedFlowCutGap.MeasuredOrientedFamilyWire

open DirectedFlowCutGap
open BinaryRational (Fraction one zero)

private def dense : BinaryFractionalWalkOracle.Adjacency 5 :=
  Vector.ofFn fun u => Vector.ofFn fun v => u != v

private def denseWeights : RationalEdgeThresholds.Weights 5 :=
  Vector.ofFn fun u => Vector.ofFn fun v => if u == 0 && v == 1 then zero else one

private def triangleArc (u v : Fin 3) : Bool :=
  (u == 0 && v == 1) || (u == 1 && v == 2) || (u == 2 && v == 0)

private def triangle : BinaryFractionalWalkOracle.Adjacency 3 :=
  Vector.ofFn fun u => Vector.ofFn fun v => triangleArc u v

private def half : Fraction := ⟨(2^79 : Nat).bits,(2^80 : Nat).bits,by
  rw [BinaryArithmetic.value_bits]
  decide⟩

private def triangleWeights : RationalEdgeThresholds.Weights 3 :=
  Vector.ofFn fun u => Vector.ofFn fun v => if triangleArc u v then half else zero

private def test (source : List Bool) (accept decline expected : Nat) : IO Nat := do
  let some ⟨n,A,w,rows⟩ := (MeasuredOrientedFamilyWire.familyWithGraphOnSource source).1
    | throw (IO.userError "graph parse failed")
  let realized := MeasuredCheckedCompaction.run A w rows accept.bits
  let rejected := MeasuredCheckedCompaction.run A w rows decline.bits
  let width := source.length+rows.length+accept.size+decline.size+1
  let budget := MeasuredCheckedCompaction.budget n rows.length width
  unless realized.1.map List.length == some expected && rejected.1.isNone &&
      realized.2 ≤ budget && rejected.2 ≤ budget do
    throw (IO.userError "measured compact list or allowance disagrees")
  pure realized.2

def main : IO Unit := do
  let wide := MeasuredRescaleWire.encode triangle triangleWeights
  let trianglePaid ← test wide 2 1 2
  IO.println s!"PASS measured half-length triangle compacts to two checked slots at {trianglePaid} recorded units"
  let denseBits := MeasuredRescaleWire.encode dense denseWeights
  let densePaid ← test denseBits 1 0 2
  IO.println s!"PASS measured dense graph preserves allowance one with two slots at {densePaid} recorded units"
  let keys : List (List (Fin 3)) :=
    [[0],[1],[0],[0],[2],[0],[1],[0],[0],[1],[0],[0]]
  let checked := MeasuredSignatureQuotaFamily.run keys
  unless checked.1 == [[0],[0],[0],[0],[1]] &&
      checked.2 ≤ MeasuredSignatureQuotaFamily.budget 3 keys.length 1 do
    throw (IO.userError "measured uneven signature quotas disagree")
  IO.println s!"PASS measured quotas 4, 1, 0 preserve a five-slot family at {checked.2} recorded units"
