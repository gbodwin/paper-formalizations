import DirectedFlowCutGap.AddressedQuadraticGuardWire

open DirectedFlowCutGap
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction)
open RationalEdgeThresholds (Weights)

private def graph : Adjacency 3 :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val + 1 = t.val)

private def half : Fraction := ⟨[true],[false,true],by decide⟩

private def weights : Weights 3 := Vector.replicate 3 (Vector.replicate 3 half)

def main : IO Unit := do
  let source := MeasuredRescaleWire.encode graph weights
  let factor : Bits := [true]
  let multiplier : Bits := [false,true]
  let refused := AddressedQuadraticGuardWire.run source factor multiplier
  let invalid := AddressedQuadraticGuardWire.run [] factor multiplier
  unless decide (refused.1 = some false ∧ invalid.1 = none) do
    throw (IO.userError "the guard confused a refused graph with a malformed frame")
  unless decide (refused.2 ≤ AddressedQuadraticGuardWire.budget source factor multiplier ∧
      invalid.2 ≤ AddressedQuadraticGuardWire.budget [] factor multiplier) do
    throw (IO.userError "the literal parser and guard charges exceeded the verified budget")
  IO.println "PASS the charged literal graph guard distinguishes malformed frames and refused graphs"
