import DirectedFlowCutGap.RationalCycleIntegerPacking

open DirectedFlowCutGap
open BinaryRational (Fraction)
open RationalCycleIntegerPacking (pack)
open scoped NNRat

private def word (q : ℚ≥0) : Fraction :=
  (BinaryRawRational.encode (RawNonnegativeRational.Code.ofNNRat q)).1

def main : IO Unit := do
  let input : Vector Fraction 4 := #v[word (1/3),word (1/2),word (4/5),word (1/7)]
  let some ready := pack input |
    throw (IO.userError "the nontrivial rational cycle was omitted")
  let numerators := (List.finRange 4).map ready.numerator
  unless ready.denominator == 373 && numerators == [140,210,336,60] do
    throw (IO.userError s!"unexpected packed denominator or numerators {ready.denominator}, {numerators}")
  let family := WeightedCycleThresholdCut.shortFamily ready.numerator ready.denominator
  unless family == RationalWeightedCycleFamily.family (RationalCycleIntegerPacking.weights input) do
    throw (IO.userError "compact cleared lengths changed the reference fixture's ordered family")
  IO.println s!"PASS the unequal rational cycle uses denominator {ready.denominator} and preserves its {family.length} ordered cuts"

  let small : Vector Fraction 3 := #v[word (1/5),word (1/5),word (1/5)]
  unless (pack small).isNone do
    throw (IO.userError "a below-unit input unnecessarily formed a packed cycle")
  IO.println "PASS the compact pack identifies total weight below one"
