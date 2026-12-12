import DirectedFlowCutGap.RationalCheckedCorridorOracle

open scoped NNRat
open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalExactEdgeOracle (Edge)
open RationalCheckedCorridorOracle (cuts validate)

private def chain : Adjacency 2 :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val + 1 = t.val)

private def lengths : Weights 2 := Vector.replicate 2 (Vector.replicate 2 BinaryRational.one)

private def edge : Finset (Edge 2) := {(0,1)}

def main : IO Unit := do
  unless validate chain lengths 1 (fun _ => 1) edge && !(validate chain lengths 0 (fun _ => 1) edge) do
    throw (IO.userError "the validator must check both the cut and its price")
  let ok := cuts chain lengths 1 2 (fun _ => (∅,3))
  let some family := ok.1 | throw (IO.userError "the empty residual proposal must pass")
  unless decide (family = RationalQuadraticCorridorFamily.cuts chain lengths 1 2 ∧
      ok.2 = 3*family.length) do
    throw (IO.userError "validated prices must preserve the paid cuts and fees")
  let rejected := cuts chain lengths 1 2 (fun _ => (edge,3))
  unless decide (rejected.1 = none ∧ rejected.2 = 3) do
    throw (IO.userError "an invalid proposal must refuse immediately and retain its fee")
  IO.println "PASS checked corridor prices validate cost, preserve accepted lists and retain the refused fee"
