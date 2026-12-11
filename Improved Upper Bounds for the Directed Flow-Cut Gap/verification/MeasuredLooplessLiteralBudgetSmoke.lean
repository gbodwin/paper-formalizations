import DirectedFlowCutGap.MeasuredLooplessLiteralBudget

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def graph : Adjacency 3 :=
  #v[#v[true,true,false],#v[false,false,true],#v[false,false,false]]

private def weights (last : ℚ≥0) : Weights 3 :=
  #v[#v[word (3/10),word (3/5),zero],#v[zero,zero,word last],#v[zero,zero,zero]]

private def excessGraph : Adjacency 3 :=
  #v[#v[true,true,false],#v[false,false,true],#v[true,false,false]]

private def excessWeights : Weights 3 :=
  #v[#v[word (1/4),word (11/20),zero],#v[zero,zero,word (9/20)],#v[word (1/5),zero,zero]]

def main : IO Unit := do
  let tape := [true,false,true]
  let accepted := MeasuredRescaleWire.encode graph (weights (2/5))
  let refused := MeasuredRescaleWire.encode excessGraph excessWeights
  let draw := MeasuredFallbackLooplessResidual.drawWithParsingFee
  let cap := MeasuredLooplessLiteralBudget.sourceBudget
  let found := draw accepted tape
  let declined := draw refused tape
  match found.1 with
  | some ⟨n,X,rest⟩ =>
    unless n == 3 && X.card == 1 && rest == tape && found.2 ≤ cap accepted.length &&
        declined.1.isNone && declined.2 > 0 && declined.2 ≤ cap refused.length do
      throw (IO.userError "the source-length budget failed to cover an admitted or declined scan")
    IO.println s!"PASS accepted and refused decoded sources preserve outputs and fit the source-length budget at {found.2}/{declined.2} units"
  | none => throw (IO.userError "the valid source failed to select the paid singleton")
  let malformed := draw [] tape
  unless malformed.1.isNone && malformed.2 == (MeasuredRescaleWire.unpackPaid []).2 &&
      malformed.2 ≤ cap 0 do
    throw (IO.userError "malformed input did not retain exactly its parser fee")
  IO.println s!"PASS malformed input keeps only its {malformed.2} parser units within the same source-length envelope"
