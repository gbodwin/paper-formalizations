import DirectedFlowCutGap.RationalCertifiedShortUniformSearch

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def dense : Adjacency 5 := Vector.ofFn fun s => Vector.ofFn fun t => s != t

private def denseWeights : Weights 5 :=
  Vector.ofFn fun s => Vector.ofFn fun t => if s = t then zero else word 1

private def chain : Adjacency 3 :=
  #v[#v[false,true,false],#v[false,false,true],#v[false,false,false]]

private def chainWeights : Weights 3 :=
  #v[#v[zero,word (1/4),zero],#v[zero,zero,word (3/4)],#v[zero,zero,zero]]

def main : IO Unit := do
  let full := RationalShortUniformSearch.eligible dense denseWeights
  let original := RationalEdgeThresholds.demands dense denseWeights
  unless RationalCertifiedShortUniformSearch.constraints dense denseWeights == ∅ &&
      RationalCertifiedShortUniformSearch.search dense denseWeights == some [full] &&
      full.card == 20 && original.length == 20 && RationalExactEdgeOracle.checkDemandCut dense original full do
    throw (IO.userError "the dense all-paid graph must take the certified singleton route")
  IO.println "PASS the dense all-paid graph returns one full cut meeting its 20 original demands"
  let pending := RationalCertifiedShortUniformSearch.constraints chain chainWeights
  let demands := RationalEdgeThresholds.demands chain chainWeights
  match RationalCertifiedShortUniformSearch.search chain chainWeights with
  | some cuts =>
    unless pending == {(0,1)} && cuts == [{(1,2)}] &&
        RationalShortUniformSearch.loss chain chainWeights cuts == 4/3 &&
        cuts.all (RationalExactEdgeOracle.checkDemandCut chain demands) do
      throw (IO.userError "the constrained fallback must retain the exact optimum in its smaller horizon")
    IO.println "PASS one constrained arc caps the search at two slots and returns the exact singleton optimum"
  | none => throw (IO.userError "the constrained chain search returned no family")
