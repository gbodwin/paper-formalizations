import DirectedFlowCutGap.AddressedQuadraticGuardWire

open DirectedFlowCutGap
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction)
open RationalEdgeThresholds (Weights)

private def path (n : ℕ) : Adjacency n :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val + 1 = t.val)

private def shortWeights : Weights 3 :=
  Vector.replicate 3 (Vector.replicate 3 ⟨[true],[false,true],by decide⟩)

private def unitPathWeights : Weights 42 :=
  Vector.ofFn fun s => Vector.ofFn fun t =>
    if s.val + 1 = t.val then ⟨[true],[true,false,false,true,false,true],by decide⟩
    else BinaryRational.zero

def main : IO Unit := do
  let factor : Bits := [true]
  let shortSource := MeasuredRescaleWire.encode (path 3) shortWeights
  let invalid := AddressedQuadraticGuardWire.runReflexive [] factor [false,true]
  let refused := AddressedQuadraticGuardWire.runReflexive shortSource factor [false,true]
  unless decide (invalid.1 = none ∧ refused.1 = some false) do
    throw (IO.userError "the reflexive guard must distinguish an invalid frame from a refused graph")
  unless decide (invalid.2 ≤ AddressedQuadraticGuardWire.reflexiveBudget [] factor [false,true] ∧
      refused.2 ≤ AddressedQuadraticGuardWire.reflexiveBudget shortSource factor [false,true]) do
    throw (IO.userError "the reflexive guard must bound parsing and refusal charges")
  IO.println "PASS the charged reflexive wire preserves malformed and refused outcomes"
  let source := MeasuredRescaleWire.encode (path 42) unitPathWeights
  let multiplier := (DirectNaturalView.encode 82).1
  let accepted := AddressedQuadraticGuardWire.runReflexive source factor multiplier
  unless decide (accepted.1 = some true ∧
      accepted.2 ≤ AddressedQuadraticGuardWire.reflexiveBudget source factor multiplier) do
    throw (IO.userError "the charged reflexive wire must accept the literal 41-arc path within budget")
  IO.println "PASS the charged reflexive wire accepts the literal 41-arc unit-budget path at factor one"
