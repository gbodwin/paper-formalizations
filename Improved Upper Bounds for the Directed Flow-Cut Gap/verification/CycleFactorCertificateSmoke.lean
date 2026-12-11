import DirectedFlowCutGap.CycleFactorCertificate

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)

def main : IO Unit := do
  let graph : Adjacency 2 := #v[#v[false,true],#v[true,false]]
  let path : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let unit : Fraction := ⟨[true],[true],by decide⟩
  let w : Weights 2 := #v[#v[zero,unit],#v[zero,zero]]
  let x (i : Fin (CycleCardinalityLP.dimension 2)) : ℚ :=
    if i.val = 2 ∨ i.val = 7 then 1 else 0
  let multipliers (i : ℕ) : ℚ := if i ∈ [0,9,17,25,26] then 1 else 0
  unless (CycleFactorCertificate.evaluate graph w 1 x (some fun i => multipliers i.val)) == some 1 do
    throw (IO.userError "the exact factor-one certificate was rejected")
  IO.println "PASS the cycle factor checker accepts the factor-one primal and predecessor dual certificate"
  unless (CycleFactorCertificate.evaluate graph w 2 x (some fun i => multipliers i.val)).isNone &&
      (CycleFactorCertificate.evaluate graph w 1 (fun _ => 0) (some fun i => multipliers i.val)).isNone &&
      (CycleFactorCertificate.evaluate path w 1 x (some fun i => multipliers i.val)).isNone do
    throw (IO.userError "an invalid primal or predecessor certificate was accepted")
  IO.println "PASS the cycle factor checker rejects incorrect primal and predecessor certificates and a directed path"
