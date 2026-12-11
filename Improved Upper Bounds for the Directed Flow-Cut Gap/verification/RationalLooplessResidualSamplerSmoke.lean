import DirectedFlowCutGap.RationalLooplessResidualSampler

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero one)
open RationalEdgeThresholds (Weights demands)

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def graph : Adjacency 3 :=
  #v[#v[true,true,false],#v[false,false,true],#v[false,false,false]]

private def weights : Weights 3 :=
  #v[#v[word (3/10),word (3/5),zero],#v[zero,zero,word (2/5)],#v[zero,zero,zero]]

private def unitGraph : Adjacency 2 := #v[#v[false,true],#v[false,false]]
private def unitWeights : Weights 2 := #v[#v[zero,one],#v[zero,zero]]

def main : IO Unit := do
  let family := RationalLooplessResidualSampler.cuts graph weights
  unless RationalLooplessResidualSampler.useLooplessResidual graph weights &&
      !RationalResidualGuardedEdgeFamily.useResidualBudget graph weights &&
      !RationalGuardedLargeBudgetEdgeFamily.useLargeBudget graph weights &&
      family.length == 31 && family.all (RationalExactEdgeOracle.checkDemandCut graph (demands graph weights)) do
    throw (IO.userError "the extended guard did not supply the compact original-demand family")
  IO.println "PASS the new certificate chooses 31 original-valid cuts after the earlier budget guards decline"
  unless !RationalLooplessResidualSampler.useLooplessResidual unitGraph unitWeights &&
      RationalLooplessResidualSampler.cuts unitGraph unitWeights ==
        RationalOriginalEdgeSampler.cuts unitGraph unitWeights do
    throw (IO.userError "the certified route changed the earlier unit selection")
  IO.println "PASS the earlier unit route keeps its exact ordered family"
  let used := FairBitWords.width family.length
  let suffix := [true,false,true]
  let tape := List.replicate used false ++ suffix
  match RationalLooplessResidualSampler.draw (MeasuredRescaleWire.encode graph weights) 1 tape with
  | some ⟨n,some ((some cut,_),(rest,spent))⟩ =>
    unless n == 3 && cut.card > 0 && rest == suffix && used == spent do
      throw (IO.userError "the literal source draw failed the frame or suffix check")
    IO.println s!"PASS the admitted literal draw uses {spent} bits and preserves the exact unread suffix"
  | _ => throw (IO.userError "the admitted literal draw produced no cut")
  unless (RationalLooplessResidualSampler.draw [] 1 tape).isNone do
    throw (IO.userError "the malformed source was admitted")
  IO.println "PASS the malformed source is refused"
