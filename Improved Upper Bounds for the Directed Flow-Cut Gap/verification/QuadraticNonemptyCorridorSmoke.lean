import DirectedFlowCutGap.RationalQuadraticCorridorGuard

open scoped BigOperators NNRat
open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (weightQ originalTotal)
open RationalTunableEdgeFamily (processed)
open RationalQuadraticCorridorGuard

private def chain : Adjacency 42 :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide (s.val + 1 = t.val)

private def edgeWeight : BinaryRational.Fraction :=
  ⟨[true],[true,false,false,true,false,true],by decide⟩

private def weights : Weights 42 :=
  Vector.replicate 42 (Vector.replicate 42 edgeWeight)

def main : IO Unit := do
  let W := originalTotal chain weights
  let kept := keptArcs chain weights 1
  unless decide (W = 1) && kept.card == 41 do
    throw (IO.userError "the original unit-weight path should keep all 41 arcs")
  let q := weightQ (processed 100 weights)
  unless decide (W < ∑ e ∈ kept, q e) && quadraticTest kept q W 1 do
    throw (IO.userError "the nonempty graph corridor should pass with positive excess")
  unless !(quadraticTest kept (weightQ (processed 1 weights)) W 1) do
    throw (IO.userError "the same corridor should refuse the excess at multiplier one")
  IO.println "PASS nonempty unit-weight corridor checks acceptance and refusal with positive excess"
