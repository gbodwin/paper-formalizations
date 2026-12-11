import DirectedFlowCutGap.SmallComponentSequentialDraw

open DirectedFlowCutGap
open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open BinaryRational (Fraction zero one)
open RationalEdgeThresholds (Weights)

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

private def unitArc : Adjacency 2 := #v[#v[false,true],#v[false,false]]
private def unitWeights : Weights 2 := #v[#v[zero,one],#v[zero,zero]]

private def chain : Adjacency 4 :=
  Vector.ofFn fun s => Vector.ofFn fun t => s.val+1 == t.val

private def chainWeights : Weights 4 :=
  Vector.ofFn fun s => Vector.ofFn fun t => if s.val+1 == t.val then word (1/3) else zero

def main : IO Unit := do
  let advanced := SmallComponentSequentialDraw.ordinary unitArc unitWeights
  let previous := MeasuredFallbackBisectionConstruction.ordinary unitArc unitWeights
  unless advanced.cuts == previous.cuts && 0 < advanced.cuts.length &&
      advanced.historyWork == previous.historyWork && advanced.trialWork == 0 do
    throw (IO.userError "the approved ordinary sequence changed the cut history or ran feasibility trials")
  IO.eprintln s!"PASS checked ordinary branch preserves {advanced.cuts.length} cuts and {advanced.historyWork} indexed history units at zero trial work"
  let earlySource := MeasuredRescaleWire.encode unitArc unitWeights
  let tape := List.replicate 48 false ++ [true,false]
  let early := SmallComponentSequentialDraw.paidFirst earlySource tape
  let earlier := MeasuredPaidClosureSequentialDraw.draw earlySource tape
  match early.1, earlier.1 with
  | some ⟨n,some found⟩, some ⟨old,some expected⟩ =>
    unless n == 2 && old == n && found.bits == expected.bits && found.remaining == expected.remaining &&
        found.defaulted == expected.defaulted && found.writerWork == expected.writerWork && early.2 == earlier.2 do
      throw (IO.userError "the paid-first frame or exact fee changed")
  | _,_ => throw (IO.userError "paid-first did not decode the unit arc")
  IO.eprintln "PASS paid-first approval preserves the full frame and reached fee"
  let source := MeasuredRescaleWire.encode chain chainWeights
  let observed := SmallComponentSequentialDraw.paidFirst source tape
  let reference := MeasuredPaidClosureSequentialDraw.draw source tape
  unless (MeasuredPaidSingletonClosure.draw source tape).1.isNone do
    throw (IO.userError "the unpaid chain should reach the sequential branch")
  match observed.1, reference.1 with
  | some ⟨n,some found⟩, some ⟨old,some expected⟩ =>
    unless n == 4 && old == n && found.bits == expected.bits && found.remaining == expected.remaining &&
        found.defaulted == expected.defaulted && found.writerWork == expected.writerWork do
      throw (IO.userError "the fallback frame or unread suffix changed")
  | _,_ => throw (IO.userError "the sequential branch failed to produce a frame")
  let bad := SmallComponentSequentialDraw.paidFirst [] tape
  unless bad.1.isNone && bad.2 == (MeasuredPaidClosureSequentialDraw.draw [] tape).2 do
    throw (IO.userError "malformed input reached extra work")
  IO.eprintln "PASS sequential refusal keeps the original frame and unread suffix, and malformed work matches"
