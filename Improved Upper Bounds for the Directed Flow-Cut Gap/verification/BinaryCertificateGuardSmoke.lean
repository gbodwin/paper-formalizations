import DirectedFlowCutGap.BinaryCertificateGuard

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)

def main : IO Unit := do
  let path : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[false,false,false]]
  let half : Fraction := ⟨[true],[false,true],by decide⟩
  let redundantHalf : Fraction := ⟨[false,true],[false,false,true],by decide⟩
  let third : Fraction := ⟨[true],[true,true],by decide⟩
  let twoThirds : Fraction := ⟨[false,true],[true,true],by decide⟩
  let w : Weights 3 := #v[#v[zero,half,zero],#v[zero,zero,half],#v[zero,zero,zero]]
  let cuts (i : Fin 2) : Finset (Fin 3 × Fin 3) := if i.val = 0 then {(0,1)} else {(1,2)}
  let masses (i : Fin 2) : Fraction := if i.val = 0 then half else redundantHalf
  let skew (i : Fin 2) : Fraction := if i.val = 0 then third else twoThirds
  let check := BinaryCertificateGuard.check path w
  let accepted := check 1 cuts masses
  unless accepted.1 && accepted.2 > 0 && !(check 0 cuts masses).1 &&
      !(check 1 cuts skew).1 && (check 2 cuts skew).1 &&
      !(check 1 cuts (fun _ => third)).1 &&
      !(check 1 (fun _ => ∅) masses).1 do
    throw (IO.userError "binary upper-certificate guard differs from certified arithmetic")
  IO.println "PASS binary normalization and marginal caps accept the path certificate and reject invalid inputs"
