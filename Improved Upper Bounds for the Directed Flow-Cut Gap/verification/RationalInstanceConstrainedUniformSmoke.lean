import DirectedFlowCutGap.RationalInstanceConstrainedUniform

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero one)
open RationalEdgeThresholds (Weights)
open RationalInstanceConstrainedUniform (constraints search searchAt)

def main : IO Unit := do
  let unit : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let unitWeights : Weights 2 := #v[#v[zero,one],#v[zero,zero]]
  unless search unit unitWeights == some [{(0,1)}] && (constraints unit unitWeights 1).card == 0 do
    throw (IO.userError "all-paid instance did not use its sole eligible cut")
  IO.println "PASS exact factor search gives a singleton uniform family on the paid unit edge"
  let path : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[false,false,false]]
  let quarter : Fraction := ⟨[true],[false,false,true],by decide⟩
  let lengths : Weights 3 := #v[#v[zero,quarter,zero],#v[zero,zero,one],#v[zero,zero,zero]]
  let some family := searchAt path lengths 1
    | throw (IO.userError "no uniform family for the mixed-weight path")
  unless (constraints path lengths 1).card == 1 && family.length > 0 && family.length ≤ 2 &&
      family.all (fun C => RationalExactEdgeOracle.checkDemandCut path (RationalEdgeThresholds.demands path lengths) C) &&
      2 * family.countP (fun C => decide ((0,1) ∈ C)) ≤ family.length do
    throw (IO.userError "constrained path horizon or marginal cap failed")
  IO.println "PASS one constraining arc gives a checked short uniform family on the mixed-weight path"
