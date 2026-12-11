import DirectedFlowCutGap.MachineGraphFactorFallback

open DirectedFlowCutGap
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction one zero)
open RationalEdgeThresholds (Weights)
open scoped NNRat

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

def main : IO Unit := do
  let triangle : Adjacency 3 := Vector.ofFn fun s => Vector.ofFn fun t => t == s+1
  let half := word (1/2)
  let weights : Weights 3 := Vector.ofFn fun s => Vector.ofFn fun t =>
    if triangle[s.val][t.val] then half else zero
  let original := MachineGraphFactorFallback.ordinary triangle weights
  let prior := MeasuredFallbackIndexedConstruction.ordinary triangle weights
  unless original.cuts == prior.cuts && original.cuts.length == 43 && original.trialWork > 0 &&
      original.historyWork == prior.historyWork do
    throw (IO.userError s!"ordinary fallback fixture mismatch (cuts {original.cuts.length}/{prior.cuts.length}, matching {original.cuts == prior.cuts}, trial {original.trialWork}, history {original.historyWork}/{prior.historyWork})")
  IO.println s!"PASS the addressed ordinary fallback retains {original.cuts.length} ordered cuts, trial charge {original.trialWork}"

  let graph : Adjacency 3 := #v[#v[true,true,true],#v[false,false,true],#v[true,false,false]]
  let fifth := word (1/5)
  let lengths : Weights 3 := #v[#v[zero,word (3/5),fifth],#v[zero,zero,fifth],#v[fifth,zero,zero]]
  let transformed := MachineGraphFactorFallback.processed graph lengths
  let earlier := MeasuredFallbackIndexedConstruction.processed graph lengths
  unless transformed.cuts == earlier.cuts && transformed.cuts.length == 31 && transformed.trialWork > 0 &&
      transformed.historyWork == earlier.historyWork do
    throw (IO.userError s!"processed fallback fixture mismatch (cuts {transformed.cuts.length}/{earlier.cuts.length}, matching {transformed.cuts == earlier.cuts}, trial {transformed.trialWork}, history {transformed.historyWork}/{earlier.historyWork})")
  IO.println s!"PASS the addressed processed fallback retains {transformed.cuts.length} ordered cuts, trial charge {transformed.trialWork}"

  let chain : Adjacency 2 := #v[#v[false,true],#v[false,false]]
  let unitWeights : Weights 2 := #v[#v[zero,one],#v[zero,zero]]
  let source := MeasuredRescaleWire.encode chain unitWeights
  let tape := List.replicate (AddressedResidualDefaultTapeBudget.tapeBudget source.length) false ++ [true,false]
  let reached := MachineGraphFactorFallback.drawSource source tape
  let some ⟨2,result⟩ := reached.1.1 | throw (IO.userError "the literal source was rejected")
  let some frame := result.frame | throw (IO.userError "the literal cut frame was absent")
  let some ⟨2,some expected⟩ := GuardedAlignedDefaultDraw.drawBits source tape |
    throw (IO.userError "the reference literal frame was absent")
  let malformed := MachineGraphFactorFallback.drawSource [] tape
  unless frame.bits == expected.bits && frame.remaining == expected.remaining && frame.defaulted == expected.defaulted &&
      reached.2 == 0 && malformed.1.1.isNone && malformed.2 == 0 do
    throw (IO.userError "the literal frame, unread suffix or bypass ledger changed")
  IO.println "PASS the literal cut frame and unread suffix match the reference, and malformed input skips the fallback"
