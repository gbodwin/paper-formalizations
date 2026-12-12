import DirectedFlowCutGap.MeasuredFactorRefutation

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (one zero)
open RationalEdgeThresholds (Weights)
open EdgeFactorRefutation (Proof)

def main : IO Unit := do
  let A : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let w : Weights 2 := #v[#v[zero,one],#v[zero,zero]]
  let emptyWeights : Weights 2 := #v[#v[zero,zero],#v[zero,zero]]
  let cut (_ : Fin 1) : Finset (Fin 2 × Fin 2) := {(0,1)}
  let masses (_ : Fin 1) := one
  let prices (e : Fin 2 × Fin 2) := if e = (0,1) then one else zero
  let tree : Proof 2 := .split (0,1) .expensive .impossible
  let malformed : Proof 2 := .split (1,0) .expensive .impossible
  let accepted := MeasuredFactorRefutation.checkLeast A w 1 cut masses prices tree
  let refused := MeasuredFactorRefutation.checkLeast A w 1 cut masses prices malformed
  let unaffordable := MeasuredFactorRefutation.check A w 0 (fun _ => zero) tree
  let zeroCase := MeasuredFactorRefutation.checkLeast A emptyWeights 0 (fun _ => ∅) masses prices malformed
  let upperOnly := MeasuredUpperCertificateGuard.check A emptyWeights 0 (fun _ : Fin 1 => ∅) masses
  unless accepted.1 && accepted.2 > 0 && !refused.1 && refused.2 < accepted.2 &&
      !unaffordable.1 && zeroCase.1 && zeroCase.2 == upperOnly.2+4 do
    throw (IO.userError "the measured least-factor verifier disagreed on a predecessor branch")
  IO.println "PASS stored-price least-factor checker accepts both valid branches and refuses an off-graph split and a false price bound"
  IO.println "PASS zero-factor checking uses only the upper witness even with a malformed predecessor tree"
