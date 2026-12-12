import DirectedFlowCutGap.RationalCheckedCorridorOracleWire

open DirectedFlowCutGap
open BinaryArithmetic (Bits)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalCheckedCorridorOracleWire (Oracle run recordedBudget)

private def chain : Adjacency 3 :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val + 1 = t.val)

private def lengths : Weights 3 :=
  Vector.replicate 3 (Vector.replicate 3 ⟨[true],[false,true],by decide⟩)

private def proposal : Oracle := fun _ _ _ _ _ => (∅,999)

def main : IO Unit := do
  let factor : Bits := [true]
  let multiplier : Bits := [false,true]
  let source := MeasuredRescaleWire.encode chain lengths
  for frame in [[], source] do
    let checked := run frame factor multiplier proposal
    let guard := AddressedQuadraticGuardWire.runReflexive frame factor multiplier
    unless decide (checked.1 = none ∧ checked.2 = guard.2+3 ∧
        checked.2 ≤ recordedBudget frame factor multiplier 999) do
      throw (IO.userError "a refused literal guard must return before reaching any oracle")
  IO.println "PASS the checked literal corridor terminates on malformed and refused frames before pricing"
