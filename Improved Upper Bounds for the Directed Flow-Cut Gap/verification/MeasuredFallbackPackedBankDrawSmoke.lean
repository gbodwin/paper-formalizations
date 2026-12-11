import DirectedFlowCutGap.MeasuredFallbackPackedBankDraw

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
  let before := MeasuredFallbackAddressedMass.build residualGraph residualWeights
  let after := MeasuredFallbackPackedBanks.build residualGraph residualWeights
  unless after.mass.num == before.mass.num && after.mass.den == before.mass.den &&
      after.arithmeticWork == before.arithmeticWork && after.addressWork == before.addressWork+110 do
    throw (IO.userError "packing altered the stored mass or charged the wrong layout fee")
  IO.println "PASS two three-by-three banks add 110 layout units and preserve stored mass and arithmetic fees"
  let before := MeasuredFallbackBitAddressedDraw.cuts unitGraph unitWeights
  let after := MeasuredFallbackPackedBankDraw.cuts unitGraph unitWeights
  unless before.1 == after.1 && after.2 == before.2+58 do
    throw (IO.userError "the short route charged more than one layout or changed its cuts")
  IO.println s!"PASS short fallback preserves {after.1.length} ordered cuts and adds one bank-pair fee of 58"
  let before := MeasuredFallbackBitAddressedDraw.cuts residualGraph residualWeights
  let after := MeasuredFallbackPackedBankDraw.cuts residualGraph residualWeights
  unless before.1 == after.1 && after.1.length == 31 && after.2 == before.2+330 do
    throw (IO.userError "the reached residual route charged the wrong layout fees or changed its cuts")
  IO.println "PASS residual fallback preserves 31 ordered cuts and adds three bank-pair fees of 330 total"
  let malformed := MeasuredFallbackPackedBankDraw.drawSource [] [true]
  unless malformed.1.1.isNone && malformed.2 == 0 do
    throw (IO.userError "malformed source reached record-bank construction")
  IO.println "PASS malformed literal source reaches no bank construction"
