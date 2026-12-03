import DirectedFlowCutGap.MeasuredGroupedAllowanceWire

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

def main : IO Unit := do
  let denseBits := MeasuredRescaleWire.encode dense denseWeights
  let yes := MeasuredGroupedAllowanceWire.check denseBits (1 : Nat).bits
  let no := MeasuredGroupedAllowanceWire.check denseBits (0 : Nat).bits
  unless yes.1 == some true && no.1 == some false &&
      yes.2 ≤ MeasuredGroupedAllowanceWire.budget denseBits.length 1 do
    throw (IO.userError "dense literal marginals do not have minimum allowance one")
  IO.println s!"PASS literal dense actual margin accepts one, rejects zero, and records {yes.2} work"
  let triangleBits := MeasuredRescaleWire.encode triangle triangleWeights
  let enough := MeasuredGroupedAllowanceWire.check triangleBits (2 : Nat).bits
  let low := MeasuredGroupedAllowanceWire.check triangleBits (1 : Nat).bits
  unless enough.1 == some true && low.1 == some false &&
      enough.2 ≤ MeasuredGroupedAllowanceWire.budget triangleBits.length 2 &&
      (MeasuredGroupedAllowanceWire.check [] (2 : Nat).bits).1.isNone do
    throw (IO.userError "wide triangle or malformed input did not match the exact margin")
  IO.println s!"PASS unreduced 81-bit triangle margin accepts two, rejects one and records {enough.2} work; malformed refused"
