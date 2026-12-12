import DirectedFlowCutGap.LeastFactorCertificateWire

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero)
open RationalEdgeThresholds (Weights)
open LeastFactorCertificateWire

def main : IO Unit := do
  let A : Adjacency 3 := #v[#v[false,true,false],#v[false,false,true],#v[false,false,false]]
  let half : Fraction := ⟨[true],[false,true],by decide⟩
  let w : Weights 3 := #v[#v[zero,half,zero],#v[zero,zero,half],#v[zero,zero,zero]]
  let original := MeasuredRescaleWire.encode A w
  let tail := [false,true,true]
  let some wire := generateSource original | throw (IO.userError "no generated certificate")
  let some (p,empty) := parse (n := 3) wire | throw (IO.userError "generated certificate did not parse")
  unless empty.isEmpty && p.upper.length == 2 && p.upper.length ≤ wire.length do
    throw (IO.userError "expected two support records in the generated certificate")
  let check (source : List Bool) (level : Nat) (expected : Bool) : IO Unit := do
    let (outcome,framing) := runTreeRecorded original (source++tail)
    let some (factor,(result,fee),rest) := outcome | throw (IO.userError "packet framing failed")
    let span := (source++tail).length
    let envelope := framingSourceBudget 3 original.length span +
      checkSourceBudget 3 p.upper.length (original.length+span+1) span
    unless factor == level && result == expected && rest == tail && framing > 0 && fee > 0 &&
        framing+fee ≤ envelope do
      throw (IO.userError "wire outcome or combined fee exceeded its source-size specification")
  check wire 1 true
  check (encode { p with factor := 0 }) 0 false
  IO.println "PASS source-bit budget covers framing and checking for generated two-support acceptance and semantic refusal"
