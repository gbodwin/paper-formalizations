import DirectedFlowCutGap.MeasuredFallbackLooplessResidual
import DirectedFlowCutGap.RationalLooplessResidualSampler

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights demands)

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def graph : Adjacency 3 :=
  #v[#v[true,true,false],#v[false,false,true],#v[false,false,false]]

private def weights : Weights 3 :=
  #v[#v[word (3/10),word (3/5),zero],#v[zero,zero,word (2/5)],#v[zero,zero,zero]]

private def excessGraph : Adjacency 3 :=
  #v[#v[true,true,false],#v[false,false,true],#v[true,false,false]]

private def excessWeights : Weights 3 :=
  #v[#v[word (1/4),word (11/20),zero],#v[zero,zero,word (9/20)],#v[word (1/5),zero,zero]]

def main : IO Unit := do
  let prior := RationalResidualGuardedEdgeFamily.singleton graph weights
  let extended := RationalLooplessResidualSingleton.choose graph weights
  let expected : Finset (Fin 3 × Fin 3) := {(0,1)}
  unless prior.isNone && extended == some expected &&
      RationalExactEdgeOracle.checkDemandCut graph (demands graph weights) expected do
    throw (IO.userError "the paid off-diagonal arc did not cut the original demand")
  IO.println "PASS the extended singleton finds the one paid arc after old singleton refusal"
  let source := MeasuredRescaleWire.encode graph weights
  let tape := [true,false,true,false]
  match RationalLooplessResidualSingleton.drawSource source tape with
  | some ⟨n,X,rest⟩ =>
    unless n == 3 && X.card == 1 && rest == tape do
      throw (IO.userError "the literal singleton changed the input tape")
    IO.println "PASS the accepted original source returns one cut and retains the entire tape"
  | none => throw (IO.userError "the literal singleton declined the example")
  unless (RationalLooplessResidualSingleton.choose excessGraph excessWeights).isNone &&
      RationalLooplessResidualSampler.useLooplessResidual excessGraph excessWeights &&
      (RationalLooplessResidualSingleton.drawSource [] tape).isNone do
    throw (IO.userError "the singleton erased the larger compact family case or admitted malformed input")
  IO.println "PASS residual mass at least one keeps the compact family case and malformed input is refused"
  let guard := MeasuredFallbackLooplessResidual.run graph weights
  let larger := MeasuredFallbackLooplessResidual.run excessGraph excessWeights
  unless guard.lower == 1 && guard.small && guard.fits && larger.fits && !larger.small &&
      MeasuredCommonArcs.maskSupport guard.flags == expected &&
      (BinaryRational.decode guard.mass).value == (4/5 : ℚ≥0) &&
      (BinaryRational.decode larger.mass).value == (13/10 : ℚ≥0) do
    throw (IO.userError "the measured comparison changed either certified branch")
  IO.println s!"PASS stored binary residual checks keep both decisions with {guard.work}/{larger.work} recorded units"
  let result := MeasuredFallbackLooplessResidual.drawSource source tape
  match result.1 with
  | some ⟨n,X,rest⟩ =>
    unless n == 3 && X.card == 1 && rest == tape && result.2 == guard.work &&
        (MeasuredFallbackLooplessResidual.drawSource [] tape).2 == 0 do
      throw (IO.userError "the measured literal result changed its cut, tape or fee")
    IO.println "PASS the measured literal cut keeps the entire tape and malformed input has zero certificate fee"
  | none => throw (IO.userError "the measured singleton declined the valid source")
  let parsed := MeasuredFallbackLooplessResidual.drawWithParsingFee source tape
  let parser := (MeasuredRescaleWire.unpackPaid source).2
  match parsed.1 with
  | some ⟨n,X,rest⟩ =>
    unless parser > 0 && parsed.2 == parser + guard.work && n == 3 && X.card == 1 && rest == tape &&
        (MeasuredFallbackLooplessResidual.drawWithParsingFee [] tape).2 == (MeasuredRescaleWire.unpackPaid []).2 do
      throw (IO.userError "the recorded parser changed the cut, tape or certificate fee")
    IO.println s!"PASS the accepted literal run records {parser} parser units and the same certificate cost"
  | none => throw (IO.userError "the measured parser declined the valid source")
