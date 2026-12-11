import DirectedFlowCutGap.MeasuredFallbackSequentialDraw

open DirectedFlowCutGap
open scoped NNRat
open BinaryRational (Fraction zero one)
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def unitGraph : Adjacency 2 := #v[#v[false,true],#v[false,false]]
private def unitWeights : Weights 2 := #v[#v[zero,one],#v[zero,zero]]

private def residualGraph : Adjacency 3 := #v[#v[true,true,true],#v[false,false,true],#v[true,false,false]]

private def residualWeights : Weights 3 :=
  let fifth := word (1/5)
  #v[#v[zero,word (3/5),fifth],#v[zero,zero,fifth],#v[fifth,zero,zero]]

def main : IO Unit := do
  let before := MeasuredFallbackPackedBanks.build residualGraph residualWeights
  let after := MeasuredFallbackSequentialMass.build residualGraph residualWeights
  unless after.mass.num == before.mass.num && after.mass.den == before.mass.den &&
      after.arithmeticWork == before.arithmeticWork && after.addressWork == 183 &&
      after.addressWork < before.addressWork do
    throw (IO.userError "the sequential scan changed the stored mass or failed to reduce the fee")
  IO.println s!"PASS the exact 3-by-3 mass preserves arithmetic fees and reduces bank/read work from {before.addressWork} to {after.addressWork}"

  let before := MeasuredFallbackPackedBankDraw.cuts unitGraph unitWeights
  let after := MeasuredFallbackSequentialDraw.cuts unitGraph unitWeights
  unless before.1 == after.1 && after.1.length == 4 && after.2 < before.2 do
    throw (IO.userError "the short route changed its ordered cuts or failed to reduce the fee")
  IO.println s!"PASS short fallback preserves four cuts and saves {before.2-after.2} recorded units"

  let before := MeasuredFallbackPackedBankDraw.cuts residualGraph residualWeights
  let after := MeasuredFallbackSequentialDraw.cuts residualGraph residualWeights
  unless before.1 == after.1 && after.1.length == 31 && after.2 < before.2 do
    throw (IO.userError "the residual route changed its ordered cuts or failed to reduce the fee")
  IO.println s!"PASS residual fallback preserves all 31 cuts and saves {before.2-after.2} recorded units"

  let after := MeasuredFallbackSequentialDraw.drawSource [] [true]
  unless after.1.1.isNone && after.2 == 0 do
    throw (IO.userError "malformed literal source reached sequential scanning")
  IO.println "PASS malformed source reaches no sequential scan"
