import DirectedFlowCutGap.RationalWeightedTriangleFactor

open DirectedFlowCutGap
open RationalEdgeThresholds (Weights)
open RationalWeightedTriangleFactor (evaluate triangle)

private def half : BinaryRational.Fraction := ⟨[true],[false,true],by decide⟩
private def threeFifths : BinaryRational.Fraction := ⟨[true,true],[true,false,true],by decide⟩
private def fourFifths : BinaryRational.Fraction := ⟨[false,false,true],[true,false,true],by decide⟩
private def threeQuarters : BinaryRational.Fraction := ⟨[true,true],[false,false,true],by decide⟩
private def third : BinaryRational.Fraction := ⟨[true],[true,true],by decide⟩
private def weights (a b c : BinaryRational.Fraction) : Weights 3 :=
  let z := BinaryRational.zero
  #v[#v[z,a,z],#v[z,z,b],#v[c,z,z]]

def main : IO Unit := do
  let below := weights half threeFifths fourFifths
  unless decide (evaluate below = some 2 ∧ RationalInstanceEdgeFactor.least triangle below = 2) do
    throw (IO.userError "total weight 19/10 should require factor two")
  IO.println "PASS the unequal weighted directed triangle at total 19/10 has exact factor two"
  let boundary := weights half threeQuarters threeQuarters
  unless decide (evaluate boundary = some 1 ∧ RationalInstanceEdgeFactor.least triangle boundary = 1) do
    throw (IO.userError "total weight two should admit factor one")
  IO.println "PASS exact total two has factor one in both exact evaluators"
  unless decide (evaluate (weights threeQuarters threeQuarters threeQuarters) = some 1 ∧
      evaluate (weights third threeQuarters threeQuarters) = none ∧
      evaluate (weights BinaryRational.one threeQuarters threeQuarters) = none) do
    throw (IO.userError "check the upper branch and both interval boundaries")
  IO.println "PASS total above two has factor one, and below-half or unit weights decline the certificate"
