import DirectedFlowCutGap.FactorTwoPriceCertificate

open DirectedFlowCutGap
open BinaryRational (Fraction zero)

private def cycle : Vector (Vector Bool 3) 3 := Vector.ofFn fun u => Vector.ofFn fun v =>
  v == u+1

private def half : Fraction := ⟨[true],[false,true],by decide⟩
private def lengths : RationalEdgeThresholds.Weights 3 := Vector.ofFn fun _ => Vector.ofFn fun _ => half

private def fourCycle : Vector (Vector Bool 4) 4 := Vector.ofFn fun u => Vector.ofFn fun v => v == u+1
private def quarter : Fraction := ⟨[true],[false,false,true],by decide⟩
private def fourLengths : RationalEdgeThresholds.Weights 4 :=
  Vector.ofFn fun u => Vector.ofFn fun v => if u == 0 && v == 1 then half else quarter

def main : IO Unit := do
  unless FactorTwoPriceCertificate.automatic cycle lengths &&
      FactorTwoPriceCertificate.exactFactorTwo cycle lengths == some 2 &&
      FactorTwoPriceCertificate.least cycle lengths == 2 &&
      RationalInstanceEdgeFactor.leastSupported cycle lengths == 2 do
    throw (IO.userError "the three-cycle's exact factor was not certified as two")
  IO.println "PASS automatic unit prices and clipped distances certify exact factor two on the half-length three-cycle"
  let zeros : RationalEdgeThresholds.Weights 3 := Vector.ofFn fun _ => Vector.ofFn fun _ => zero
  unless (FactorTwoPriceCertificate.exactFactorTwo cycle zeros).isNone do
    throw (IO.userError "a zero-length graph received a factor-two certificate")
  IO.println "PASS the factor-two shortcut declined the zero-length graph"
  unless !(FactorTwoPriceCertificate.twoCuts fourCycle fourLengths (fun _ => 1)) &&
      FactorTwoPriceCertificate.automatic fourCycle fourLengths do
    throw (IO.userError "the automatic search missed the certificate with one double price")
  IO.println "PASS one double-priced arc certifies the factor-two lower bound on the four-cycle"
