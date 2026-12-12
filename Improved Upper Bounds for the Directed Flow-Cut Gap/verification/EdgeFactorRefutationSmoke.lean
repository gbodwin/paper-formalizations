import DirectedFlowCutGap.EdgeFactorRefutation

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)
open CompactExactCutLaw (Edge)
open EdgeFactorRefutation (Proof)

def main : IO Unit := do
  let cycle : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[true,false,false]]
  let half : Fraction := ⟨[true],[false,true],by decide⟩
  let w : Weights 3 := #v[#v[zero,half,zero],#v[zero,zero,half],#v[half,zero,zero]]
  let a : Edge 3 := (0,1)
  let b : Edge 3 := (1,2)
  let c : Edge 3 := (2,0)
  let prices (_ : Edge 3) : ℚ := 1
  let cuts (i : Fin 3) : Finset (Edge 3) :=
    if i.val = 0 then {a,b} else if i.val = 1 then {b,c} else {a,c}
  let masses (_ : Fin 3) : ℚ := 1/3
  let clearThird : Proof 3 := .split c .expensive .impossible
  let tree : Proof 3 :=
    .split a (.split b .expensive clearThird) (.split b clearThird .impossible)
  unless EdgeFactorRefutation.checkLeast cycle w 2 cuts masses prices tree do
    throw (IO.userError "triangle least factor-two certificate failed")
  unless !(EdgeFactorRefutation.check cycle w 2 prices tree) &&
      !(EdgeFactorRefutation.check cycle w 1 (fun _ => -1) tree) &&
      !(EdgeFactorRefutation.check cycle w 1 prices (.split a .expensive .impossible)) do
    throw (IO.userError "incorrect lower-bound witness accepted")
  IO.println "PASS the rational half-weight directed triangle has checked least factor two"
  IO.println "PASS refutation rejects a valid factor, negative prices and an invalid branch"
