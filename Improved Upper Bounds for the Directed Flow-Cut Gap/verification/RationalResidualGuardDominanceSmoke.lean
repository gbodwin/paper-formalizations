import DirectedFlowCutGap.RationalResidualGuardDominance

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction)
open RationalEdgeThresholds (Weights)
open RationalGuardedLargeBudgetEdgeFamily (certifiedLower useLargeBudget)
open RationalResidualGuardedEdgeFamily (singleton useResidualBudget)
open RationalResidualGuardDominance (positiveResidual)

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def loopless : Adjacency 3 := Vector.ofFn fun s => Vector.ofFn fun t => s != t

private def looplessWeights : Weights 3 :=
  #v[#v[word 0,word (6/25),word (4/5)],
     #v[word (4/5),word 0,word (6/25)],
     #v[word (6/25),word (4/5),word 0]]

private def looped : Adjacency 2 := Vector.replicate 2 (Vector.replicate 2 true)

private def loopedWeights : Weights 2 :=
  let light := word (49/100)
  #v[#v[light,word 1],#v[light,light]]

def main : IO Unit := do
  let light := positiveResidual loopless looplessWeights (certifiedLower loopless looplessWeights)
  let hasLoop := decide (∃ v : Fin 3, (v, v) ∈ light)
  unless light.card == 3 && !hasLoop && (singleton loopless looplessWeights).isNone &&
      useLargeBudget loopless looplessWeights && useResidualBudget loopless looplessWeights do
    throw (IO.userError "residual guard failed to cover the loopless large-budget example")
  IO.println "PASS loopless large-budget acceptance has three positive residual arcs and takes the residual branch"
  let light := positiveResidual looped loopedWeights (certifiedLower looped loopedWeights)
  let hasLoop := decide (∃ v : Fin 2, (v, v) ∈ light)
  unless light.card == 3 && hasLoop && (singleton looped loopedWeights).isNone &&
      useLargeBudget looped loopedWeights && !useResidualBudget looped loopedWeights do
    throw (IO.userError "the example failed to reach the large-budget branch with a positive residual loop")
  IO.println "PASS large-budget acceptance after residual refusal has a positive residual loop"
