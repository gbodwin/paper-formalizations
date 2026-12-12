import DirectedFlowCutGap.RationalLeastFactorLiteralDraw

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero one)
open RationalEdgeThresholds (Weights)

def main : IO Unit := do
  let path : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[false,false,false]]
  let half : Fraction := ⟨[true],[false,true],by decide⟩
  let w : Weights 3 := #v[#v[zero,half,zero],#v[zero,zero,half],#v[zero,zero,zero]]
  let cuts (i : Fin 2) : Finset (Fin 3 × Fin 3) := if i.val = 0 then {(0,1)} else {(1,2)}
  let masses (_ : Fin 2) := half
  let check := MeasuredUpperCertificateGuard.check path w
  let accepted := check 1 cuts masses
  let arithmetic := BinaryCertificateGuard.check path w 1 cuts masses
  let wWithAbsentWeight : Weights 3 := #v[#v[zero,half,half],#v[zero,zero,half],#v[zero,zero,zero]]
  let absentCuts := fun i => insert (0,2) (cuts i)
  let D := RationalEdgeThresholds.demands path wWithAbsentWeight
  let allCaps := (RetainedTapeInput.allPairs 3).all
    (fun e => (BinaryCertificateGuard.marginal wWithAbsentWeight 2 absentCuts masses e).1)
  let allDemands := (List.finRange 2).all
    (fun i => (MeasuredDirectDemandClosure.packedChecks path D (DirectDemandWire.mask (absentCuts i))).1)
  let absent := MeasuredUpperCertificateGuard.check path wWithAbsentWeight 2 absentCuts masses
  unless accepted.1 && accepted.2 > arithmetic.2 && !(check 1 (fun _ => ∅) masses).1 &&
      allCaps && allDemands && (BinaryCertificateGuard.normalize masses).1 && !absent.1 do
    throw (IO.userError "upper-certificate diagram failed demand or incidence verification")
  IO.println "PASS measured certificate rejects an absent arc even when mass normalization, marginal caps and residual demands all pass"
  let A : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let unit : Weights 2 := #v[#v[zero,one],#v[zero,zero]]
  let edge : Finset (Fin 2 × Fin 2) := {(0,1)}
  let selected := RationalLeastFactorLiteralDraw.executeClosureRecorded A unit [true] [false,true]
  let rejected := RationalLeastFactorLiteralDraw.executeClosureRecorded A unit [true] [true,false]
  let scalar := RationalLeastFactorLiteralDraw.executeRecorded A unit [true] [false,true]
  unless selected.cut == some edge && selected.rest == [true] && selected.used == 1 &&
      selected.steps > scalar.steps && rejected.cut.isNone && rejected.rest == [false] &&
      rejected.used == 1 && rejected.steps > 0 do
    throw (IO.userError "the charged literal draw disagreed on selection, rejection or readback")
  IO.println "PASS original-input draw adds structural charges and preserves selection, rejection and tape suffix"
