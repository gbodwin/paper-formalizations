import DirectedFlowCutGap.AddressedDemandCorridorProduct

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)

private def chain : Adjacency 4 :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val + 1 = t.val)

private def reach : Adjacency 4 :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val ≤ t.val)

private def separated : Adjacency 4 :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val + 1 = t.val ∧ s.val ≠ 1)

private def acrossGap : Adjacency 4 :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val ≤ t.val ∧ (t.val ≤ 1 ∨ 2 ≤ s.val))

private def demands : Adjacency 4 :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val = 0 ∧ t.val = 2)

private def expected : Adjacency 4 :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val + 1 = t.val ∧ t.val ≤ 2)

def main : IO Unit := do
  let retained := AddressedDemandCorridorProduct.build chain reach demands
  let refused := AddressedDemandCorridorProduct.build separated acrossGap demands
  unless decide (retained.1 = expected) &&
      decide (refused.1 = Vector.replicate 4 (Vector.replicate 4 false)) do
    throw (IO.userError "the Boolean corridor must retain just the actual arcs connecting the demand")
  let limit := AddressedDemandCorridorProduct.budget 4
  unless decide (retained.2 ≤ limit) && decide (refused.2 ≤ limit) do
    throw (IO.userError "the Boolean corridor exceeded its storage and scan budget")
  IO.println "PASS two charged Boolean products preserve the corridor arc and reachability conditions"
