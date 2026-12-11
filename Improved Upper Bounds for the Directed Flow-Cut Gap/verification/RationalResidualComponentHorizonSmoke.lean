import DirectedFlowCutGap.RationalResidualComponentHorizon

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights demands)
open RationalCertifiedResidualUniform (residualBound)
open RationalResidualComponentHorizon (labels componentSize search)
open RationalExactEdgeOracle (checkDemandCut)
open RationalShortUniformSearch (loss)

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def separated : Adjacency 12 := Vector.ofFn fun s => Vector.ofFn fun t =>
  decide (s.val + 1 = t.val ∧ s.val ≠ 5)

private def separatedWeights : Weights 12 := Vector.ofFn fun s => Vector.ofFn fun t =>
  if separated[s.val][t.val] then word (1/5) else zero

private def chain : Adjacency 4 :=
  #v[#v[false,true,false,false],#v[false,false,true,false],#v[false,false,false,true],#v[false,false,false,false]]

private def chainWeights : Weights 4 :=
  #v[#v[zero,word (1/3),zero,zero],#v[zero,zero,word (1/3),zero],
    #v[zero,zero,zero,word (1/3)],#v[zero,zero,zero,zero]]

def main : IO Unit := do
  let pending := residualBound separated separatedWeights
  let cap := componentSize separated separatedWeights
  let classes := labels separated separatedWeights
  unless pending.card == 10 && cap == 5 && classes[0] == classes[5] &&
      classes[6] == classes[11] && classes[0] != classes[6] do
    throw (IO.userError s!"the two components should reduce ten residual coordinates to five per component, got {pending.card} and {cap}")
  IO.println "PASS automatic weak components reduce ten residual coordinates to a five-coordinate maximum and six slots"
  match search chain chainWeights with
  | some cuts =>
    unless componentSize chain chainWeights == 3 && cuts.length == 3 &&
        loss chain chainWeights cuts == 1 && cuts.all (checkDemandCut chain (demands chain chainWeights)) do
      throw (IO.userError "the component horizon must preserve the exact ratio-one chain family")
    IO.println "PASS the original-demand component search retains the three-cut ratio-one family"
  | none => throw (IO.userError "the component search returned no family")
