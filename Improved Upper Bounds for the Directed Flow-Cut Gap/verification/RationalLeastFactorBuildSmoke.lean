import DirectedFlowCutGap.RationalLeastFactorBuild

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero one)
open RationalEdgeThresholds (Weights)

def main : IO Unit := do
  let path : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[false,false,false]]
  let half : Fraction := ⟨[true],[false,true],by decide⟩
  let pathWeights : Weights 3 := #v[#v[zero,half,zero],#v[zero,zero,half],#v[zero,zero,zero]]
  let some upper := RationalUpperFactorBuild.build path pathWeights 1
    | throw (IO.userError "no upper witness for the half-weight path")
  unless upper.size == 2 && upper.check path pathWeights 1 &&
      (RationalUpperFactorBuild.build path pathWeights 0).isNone do
    throw (IO.userError "upper witness construction failed")
  IO.println "PASS half-weight path gets a checked two-cut upper witness and rejects factor zero"
  let unit : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let unitWeights : Weights 2 := #v[#v[zero,one],#v[zero,zero]]
  let some certificate := RationalLeastFactorBuild.build unit unitWeights
    | throw (IO.userError "no complete certificate for the unit edge")
  unless certificate.factor == 1 && certificate.upper.size == 1 &&
      certificate.lower.isSome && certificate.check unit unitWeights do
    throw (IO.userError "least-factor witness construction failed")
  IO.println "PASS unit edge gets a checked least-factor-one certificate with a lower refutation"
  let empty : Adjacency 1 := #v[#v[false]]
  let emptyWeights : Weights 1 := #v[#v[zero]]
  let some zeroCert := RationalLeastFactorBuild.build empty emptyWeights
    | throw (IO.userError "no zero-factor certificate for the empty graph")
  unless zeroCert.factor == 0 && zeroCert.lower.isNone && zeroCert.check empty emptyWeights do
    throw (IO.userError "zero factor guard failed")
  IO.println "PASS empty graph gets a checked factor-zero certificate"
