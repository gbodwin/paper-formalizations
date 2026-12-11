import DirectedFlowCutGap.MeasuredFallbackAddressedStateConstruction
import DirectedFlowCutGap.MeasuredFallbackRawFactorConstruction

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction one zero)
open RationalEdgeThresholds (Weights)
open scoped NNRat

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def cycle : Adjacency 3 := Vector.ofFn fun s => Vector.ofFn fun t => decide ((s.val+1)%3 = t.val)

private def halfLengths : Weights 3 :=
  let half := word (1/2)
  Vector.ofFn fun s => Vector.ofFn fun t => if cycle[s.val][t.val] then half else zero

private def graph : Adjacency 3 := #v[#v[true,true,true],#v[false,false,true],#v[true,false,false]]

private def lengths : Weights 3 :=
  let fifth := word (1/5)
  #v[#v[zero,word (3/5),fifth],#v[zero,zero,fifth],#v[fifth,zero,zero]]

def main : IO Unit := do
  let prior := MeasuredFallbackAddressedStateConstruction.evaluate cycle halfLengths
  let actual := MeasuredRawFactorSearch.run cycle halfLengths
  unless actual.factor == 2 && actual.calls == 2 && prior.factor == actual.factor &&
      prior.calls == actual.calls && actual.trialWork > 0 && actual.setup < prior.setup do
    throw (IO.userError s!"odd-cycle factor, trial count or setup mismatch ({actual.setup}, {prior.setup})")
  IO.println s!"PASS raw odd-cycle trials keep factor {actual.factor} and {actual.calls} calls, setup {actual.setup} versus {prior.setup}, trial work {actual.trialWork} versus {prior.trialWork}"

  let old := MeasuredFallbackAddressedStateConstruction.processed graph lengths
  let raw := MeasuredFallbackRawFactorConstruction.processed graph lengths
  unless raw.cuts == old.cuts && raw.cuts.length == 31 && raw.trialWork > 0 &&
      raw.historyWork == old.historyWork && raw.factorSetup < old.factorSetup do
    throw (IO.userError s!"processed history or setup mismatch ({raw.factorSetup}, {old.factorSetup})")
  IO.println s!"PASS raw trial words retain {raw.cuts.length} ordered processed cuts, setup {raw.factorSetup} versus {old.factorSetup}"

  let chain : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let unitWeights : Weights 2 := #v[#v[zero,one],#v[zero,zero]]
  let source := MeasuredRescaleWire.encode chain unitWeights
  let tape := List.replicate (AddressedResidualDefaultTapeBudget.tapeBudget source.length) false ++ [true,false]
  let reached := MeasuredFallbackRawFactorConstruction.drawSource source tape
  let some ⟨2,result⟩ := reached.1.1 | throw (IO.userError "the original literal source was rejected")
  let some frame := result.frame | throw (IO.userError "the original literal frame was absent")
  let some ⟨2,some expected⟩ := GuardedAlignedDefaultDraw.drawBits source tape |
    throw (IO.userError "the reference literal frame was absent")
  let malformed := MeasuredFallbackRawFactorConstruction.drawSource [] tape
  unless frame.bits == expected.bits && frame.remaining == expected.remaining &&
      frame.defaulted == expected.defaulted && reached.2 == 0 && malformed.1.1.isNone && malformed.2 == 0 do
    throw (IO.userError "literal frame, unread tape or bypass ledger mismatch")
  IO.println "PASS literal short and malformed routes retain their result and bypass the raw bisection"
