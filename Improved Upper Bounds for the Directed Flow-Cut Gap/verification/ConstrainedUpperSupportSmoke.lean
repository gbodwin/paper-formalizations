import DirectedFlowCutGap.RationalUpperFactorBuild

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero one)
open RationalEdgeThresholds (Weights)

def main : IO Unit := do
  let dense : Adjacency 3 := #v[#v[false,true,true],#v[true,false,true],#v[true,true,false]]
  let units : Weights 3 := #v[#v[zero,one,one],#v[one,zero,one],#v[one,one,zero]]
  let some cert := RationalUpperFactorBuild.build dense units 1
    | throw (IO.userError "dense unit-weight witness missing")
  unless (RationalExactEdgeOracle.arcSet dense).card == 6 &&
      (ConstrainedRationalSupport.constrainingArcs dense units 1).card == 0 && cert.size == 1 &&
      cert.check dense units 1 &&
      (List.ofFn cert.cut).all (fun C => decide (C = RationalExactEdgeOracle.arcSet dense)) do
    throw (IO.userError "dense unit-weight support did not collapse to the single full cut")
  IO.println "PASS complete three-vertex unit graph has six arcs, no constraining cap and one checked support cut"
  let path : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[false,false,false]]
  let half : Fraction := ⟨[true],[false,true],by decide⟩
  let lengths : Weights 3 := #v[#v[zero,half,zero],#v[zero,zero,half],#v[zero,zero,zero]]
  let some two := RationalUpperFactorBuild.build path lengths 1
    | throw (IO.userError "half-weight support missing")
  unless (ConstrainedRationalSupport.constrainingArcs path lengths 1).card == 2 &&
      two.size == 2 && two.check path lengths 1 do
    throw (IO.userError "half-weight path lost its constraining coordinates")
  IO.println "PASS half-weight path keeps both constraining arcs and its checked two-cut support"
