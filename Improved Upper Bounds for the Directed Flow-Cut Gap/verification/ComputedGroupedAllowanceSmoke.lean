import DirectedFlowCutGap.ComputedGroupedAllowanceWire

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
  let computed := ComputedGroupedAllowanceWire.compute denseBits
  unless (computed.1.map BinaryArithmetic.value) == some 1 &&
      computed.2 ≤ ComputedGroupedAllowanceWire.budget denseBits.length do
    throw (IO.userError "dense graph did not compute exact grouped allowance one")
  IO.println s!"PASS one graph read computes allowance one on the dense fixture at {computed.2} recorded units"
  let triangleBits := MeasuredRescaleWire.encode triangle triangleWeights
  let wide := ComputedGroupedAllowanceWire.compute triangleBits
  let empty : BinaryFractionalWalkOracle.Adjacency 0 := #v[]
  let emptyWeights : RationalEdgeThresholds.Weights 0 := #v[]
  let emptyResult := ComputedGroupedAllowanceWire.compute (MeasuredRescaleWire.encode empty emptyWeights)
  unless (wide.1.map BinaryArithmetic.value) == some 2 &&
      wide.2 ≤ ComputedGroupedAllowanceWire.budget triangleBits.length &&
      (emptyResult.1.map BinaryArithmetic.value) == some 0 &&
      (ComputedGroupedAllowanceWire.compute []).1.isNone do
    throw (IO.userError "wide triangle, zero-vertex or malformed result disagreed")
  IO.println s!"PASS wide triangle computes allowance two at {wide.2} recorded units. Empty computes zero and malformed input is refused"
