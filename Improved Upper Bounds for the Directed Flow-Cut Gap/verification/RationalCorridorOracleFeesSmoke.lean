import DirectedFlowCutGap.RationalCorridorOracleFees

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalQuadraticCorridorFamily (paidArcs)

private def chain : Adjacency 2 :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val + 1 = t.val)

private def lengths : Weights 2 := Vector.replicate 2 (Vector.replicate 2 BinaryRational.one)

def main : IO Unit := do
  let result := RationalCorridorOracleFees.cuts chain lengths 1 2 (fun _ => (∅,3))
  let paid := paidArcs chain lengths 1
  unless !result.1.isEmpty && result.1.all (fun X => decide (X = paid)) do
    throw (IO.userError "the supplied oracle must restore the same paid arc in every cut")
  unless decide (result.1 = RationalQuadraticCorridorFamily.cuts chain lengths 1 2 ∧
      result.2 = 3*result.1.length) do
    throw (IO.userError "the oracle ledger must retain one fee per emitted cut")
  IO.println "PASS the supplied priced oracle preserves paid cuts and records one fee per slot"
