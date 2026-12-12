import DirectedFlowCutGap.RationalUpperFactorBuild

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)

def main : IO Unit := do
  let cycle : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[true,false,false]]
  let half : Fraction := ⟨[true],[false,true],by decide⟩
  let w : Weights 3 := #v[#v[zero,half,zero],#v[zero,zero,half],#v[zero,zero,zero]]
  let some witness := RationalUpperFactorBuild.build cycle w 1
    | throw (IO.userError "no positive-support witness")
  unless witness.size == 2 && witness.check cycle w 1 &&
      (List.ofFn witness.cut).all (fun C => decide (C.card = 1 ∧ (2,0) ∉ C)) do
    throw (IO.userError "positive-support search did not keep the original demands or retained the zero arc")
  IO.println "PASS the original directed cycle gets two singleton witness cuts using only its positive arcs"
