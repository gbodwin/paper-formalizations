import DirectedFlowCutGap.RationalGreedyReplacementSubgraph

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights demands)
open RationalExactEdgeOracle (arcSet)
open RationalGreedyReplacementSubgraph (family select)

private def dense : Adjacency 8 := Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val < t.val)
private def chain : Adjacency 8 := Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val+1 = t.val)
private def weights : Weights 8 := Vector.ofFn fun s => Vector.ofFn fun t =>
  ⟨(t.val-s.val).bits,(2 : Nat).bits,by decide⟩
private def twoLayers : Adjacency 8 := Vector.ofFn fun s => Vector.ofFn fun t =>
  decide (s.val < 4 ∧ 4 ≤ t.val)
private def units : Weights 8 := Vector.ofFn fun _ => Vector.ofFn fun _ => BinaryRational.one

def main : IO Unit := do
  let found := select dense weights
  unless decide ((arcSet dense).card = 28 ∧ found = chain ∧ (arcSet found).card = 7 ∧
      demands found weights = demands dense weights) do
    throw (IO.userError "equal-length bypasses should leave exactly the positive chain and the original demands")
  IO.println "PASS the automatic selector reduces a 28-arc positive dense graph to its seven-arc chain"
  unless decide (family dense weights = some [arcSet dense]) do
    throw (IO.userError "the automatic checked family should lift every touched shortcut")
  IO.println "PASS the automatically chosen chain gives one checked lifted family cut"
  unless decide (select twoLayers units = twoLayers ∧ (arcSet twoLayers).card = 16) do
    throw (IO.userError "the two-layer graph has no replacement routes for its arcs")
  IO.println "PASS the 16 indispensable two-layer arcs are retained"
