import DirectedFlowCutGap.FactorTwoPriceCertificate

open DirectedFlowCutGap
open BinaryRational (Fraction zero)
open FactorTwoPriceCertificate (exactWithBudget rulesOutBudget)

private def cycle : Vector (Vector Bool 3) 3 := Vector.ofFn fun u => Vector.ofFn fun v =>
  v == u+1

private def half : Fraction := ⟨[true],[false,true],by decide⟩

private def lengths : RationalEdgeThresholds.Weights 3 := Vector.ofFn fun _ => Vector.ofFn fun _ => half

private def doubled : FactorTwoPriceCertificate.Edge 3 → Nat := fun _ => 2

def main : IO Unit := do
  unless rulesOutBudget cycle lengths doubled 3 && exactWithBudget cycle lengths doubled 2 3 == some 2 do
    throw (IO.userError "the bounded integer price certificate missed the exact factor")
  IO.println "PASS the half-length cycle certifies exact factor two with integer cut price at least four"
  unless !(rulesOutBudget cycle lengths doubled 4) && !(rulesOutBudget cycle lengths doubled 1000000000) do
    throw (IO.userError "the cutoff check ignored a valid cut at the proposed lower price")
  IO.println "PASS the checker finds an affordable two-arc cut at cap four and at a very large cap"
  let emptyWeights : RationalEdgeThresholds.Weights 3 := Vector.ofFn fun _ => Vector.ofFn fun _ => zero
  unless (exactWithBudget cycle lengths doubled 3 3).isNone &&
      !(rulesOutBudget cycle lengths (fun _ => 0) 0) &&
      (exactWithBudget cycle emptyWeights doubled 1 0).isNone do
    throw (IO.userError "an unsupported integer factor was certified")
  IO.println "PASS insufficient fractional separation, free cuts, and feasible empty cuts are declined"
  let ring : Vector (Vector Bool 8) 8 := Vector.ofFn fun u => Vector.ofFn fun v => v == u+1
  let unit : RationalEdgeThresholds.Weights 8 := Vector.ofFn fun _ => Vector.ofFn fun _ => BinaryRational.one
  unless rulesOutBudget ring unit (fun _ => 2) 0 do
    throw (IO.userError "the cap-zero check did not rule out the empty extension")
  IO.println "PASS the sparse eight-vertex check handles cap zero with only the empty extension"
