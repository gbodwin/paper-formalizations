import DirectedFlowCutGap.EdgeFactorRefutation

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero one)
open RationalEdgeThresholds (Weights)
open CompactExactCutLaw (Edge)

def main : IO Unit := do
  let cycle : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[true,false,false]]
  let half : Fraction := ⟨[true],[false,true],by decide⟩
  let w : Weights 3 := #v[#v[zero,half,zero],#v[zero,zero,half],#v[half,zero,zero]]
  let prices (_ : Edge 3) : ℚ := 1
  let some tree := EdgeFactorRefutation.build cycle w 1 prices
    | throw (IO.userError "no generated triangle refutation")
  unless EdgeFactorRefutation.check cycle w 1 prices tree && tree.depth ≤ 3 &&
      (EdgeFactorRefutation.build cycle w 2 prices).isNone do
    throw (IO.userError "generated triangle refutation failed its checks")
  IO.println "PASS the supplied prices generate a checked triangle refutation and reject factor two"
  let path : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let newWeights : Weights 2 := #v[#v[zero,one],#v[zero,zero]]
  let some (p,decision) := EdgeFactorRefutation.buildFromFactor path newWeights 0
    | throw (IO.userError "no computed unit-edge counterprice")
  unless EdgeFactorRefutation.check path newWeights 0 p decision &&
      (EdgeFactorRefutation.buildFromFactor path newWeights 1).isNone do
    throw (IO.userError "complete factor refutation route failed")
  IO.println "PASS the full counterprice route refutes zero and returns none for factor one"
