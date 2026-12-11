import DirectedFlowCutGap.RationalCertifiedResidualUniform

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights demands)
open RationalCertifiedShortUniformSearch (constraints)
open RationalCertifiedResidualUniform (certifiedPaid residualBound search)
open RationalExactEdgeOracle (checkDemandCut)
open RationalShortUniformSearch (loss)

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def mixed : Adjacency 3 :=
  #v[#v[false,true,false],#v[false,false,true],#v[false,false,false]]

private def mixedWeights : Weights 3 :=
  #v[#v[zero,word 1,zero],#v[zero,zero,word (1/4)],#v[zero,zero,zero]]

private def chain : Adjacency 4 :=
  #v[#v[false,true,false,false],#v[false,false,true,false],#v[false,false,false,true],#v[false,false,false,false]]

private def chainWeights : Weights 4 :=
  #v[#v[zero,word (1/3),zero,zero],#v[zero,zero,word (1/3),zero],
    #v[zero,zero,zero,word (1/3)],#v[zero,zero,zero,zero]]

def main : IO Unit := do
  let original := demands mixed mixedWeights
  let paid := certifiedPaid mixed mixedWeights
  unless original.length == 5 && constraints mixed mixedWeights == {(1,2)} &&
      paid == {(0,1)} && residualBound mixed mixedWeights == ∅ &&
      search mixed mixedWeights == some [paid] && checkDemandCut mixed original paid do
    throw (IO.userError "the paid cut must meet both reachable original demands and omit the irrelevant unpaid arc")
  IO.println "PASS the paid arc cuts both reachable original demands and leaves an unpaid arc outside the zero-coordinate corridor"
  let original := demands chain chainWeights
  let pending := residualBound chain chainWeights
  match search chain chainWeights with
  | some cuts =>
    unless original.length == 7 && pending == {(0,1),(1,2),(2,3)} &&
        cuts.length == 3 && loss chain chainWeights cuts == 1 &&
        cuts.all (checkDemandCut chain original) do
      throw (IO.userError s!"the remaining corridor needs the exact three-slot optimum, got {cuts.length} slots and ratio {(loss chain chainWeights cuts : ℚ)}")
    IO.println "PASS three surviving constrained arcs retain the three-cut family with exact ratio one"
  | none => throw (IO.userError "the residual search returned no family")
