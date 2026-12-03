import DirectedFlowCutGap.MeasuredActualTunedBudget

open DirectedFlowCutGap BinaryFractionalWalkOracle BinaryRational BinaryArithmetic
open scoped NNRat

private def dense : Adjacency 3 := Vector.ofFn fun u => Vector.ofFn fun v => u != v
private def sixth : Fraction := ⟨[true],[false,true,true],by decide⟩
private def tiny : RationalEdgeThresholds.Weights 3 := Vector.ofFn fun _ => Vector.ofFn fun _ => sixth

private def half : Fraction := ⟨(2^79 : Nat).bits,(2^80 : Nat).bits,by
  rw [BinaryArithmetic.value_bits]
  decide⟩
private def twoStep : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[false,false,false]]
private def weights : RationalEdgeThresholds.Weights 3 := Vector.ofFn fun _ => Vector.ofFn fun _ => half

private def check (source : Bits) (k : Nat) (expected : Option ℚ≥0) : IO Nat := do
  let computed := MeasuredActualTunedBudget.onSource source k
  unless (computed.1.map RawNonnegativeRational.Code.value) == expected &&
      computed.2 ≤ MeasuredActualTunedBudget.sourceBudget source.length k.size do
    throw (IO.userError "measured transformed total or source fee mismatched")
  pure computed.2

def main : IO Unit := do
  let denseWork ← check (MeasuredRescaleWire.encode dense tiny) 1 (some 0)
  IO.println s!"PASS dense unit budget drops all cutoff-equal arcs at {denseWork} recorded work"
  let wideWork ← check (MeasuredRescaleWire.encode twoStep weights) 1 (some 2)
  IO.println s!"PASS retained unreduced 80-bit fractions sum and scale to two at {wideWork} recorded work"
  let zeroWork ← check (MeasuredRescaleWire.encode twoStep weights) 0 (some 0)
  let malformedWork ← check [true] 1 none
  IO.println s!"PASS zero precision and malformed framing agree at {zeroWork} and {malformedWork} recorded work"
