import DirectedFlowCutGap.RationalUpperFactorCertificate

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)

def main : IO Unit := do
  let path : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[false,false,false]]
  let half : Fraction := ⟨[true],(2 : Nat).bits,by decide⟩
  let lengths : Weights 3 := #v[#v[zero,half,zero],#v[zero,zero,half],#v[zero,zero,zero]]
  let cuts (i : Fin 2) : Finset (Fin 3 × Fin 3) := if i.val = 0 then {(0,1)} else {(1,2)}
  let law (_ : Fin 2) : ℚ := 1/2
  unless RationalUpperFactorCertificate.check path lengths 1 cuts law do
    throw (IO.userError "the compact rational factor-one witness for the path was rejected")
  IO.println "PASS the general upper-factor checker accepts the two-cut rational witness on a directed path"
  unless !(RationalUpperFactorCertificate.check path lengths 0 cuts law) &&
      !(RationalUpperFactorCertificate.check path lengths 1 cuts (fun i => if i.val = 0 then 1 else 0)) &&
      !(RationalUpperFactorCertificate.check path lengths 1 (fun _ => ∅) law) do
    throw (IO.userError "the general upper-factor checker accepted an invalid witness")
  IO.println "PASS the general upper-factor checker rejects an invalid cut, factor cap, and mass assignment"
