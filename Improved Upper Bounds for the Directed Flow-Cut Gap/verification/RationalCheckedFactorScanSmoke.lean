import DirectedFlowCutGap.RationalCheckedFactorScan

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalCheckedCorridorOracleWire (Oracle)
open RationalCheckedFactorScan (run exhaustive feeBudget)

private def chain : Adjacency 2 :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val + 1 = t.val)

private def lengths : Weights 2 := Vector.replicate 2 (Vector.replicate 2 BinaryRational.one)

private def delayed : Oracle := fun _ _ _ b _ => if b = 5 then (Finset.univ,7) else (∅,3)

def main : IO Unit := do
  let early := run chain lengths 1 exhaustive
  let some (a,L) := early.1 | throw (IO.userError "the exact scan refused both trials")
  unless decide (a = 1 ∧ L = RationalQuadraticCorridorFamily.cuts chain lengths 1 1 ∧
      0 < L.length ∧ early.2 = L.length) do
    throw (IO.userError "the first valid trial must stop and retain the paid arc")
  let late := run chain lengths 1 delayed
  let some (b,M) := late.1 | throw (IO.userError "the second trial should pass")
  unless decide (b = 2 ∧ M = RationalQuadraticCorridorFamily.cuts chain lengths 2 1 ∧
      late.2 = 7 + 3*M.length ∧ late.2 ≤ feeBudget chain lengths 1 7) do
    throw (IO.userError "the refused first proposal must be charged once")
  let refused := run chain lengths 1 (fun _ _ _ _ _ => (Finset.univ,7))
  unless decide (refused = (none,14)) do
    throw (IO.userError "every attempted factor must retain its first refusal")
  IO.println "PASS the checked factor scan stops at the first valid family and retains refused fees"
