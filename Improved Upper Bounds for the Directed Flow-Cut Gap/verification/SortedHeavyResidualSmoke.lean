import DirectedFlowCutGap.SortedHeavyResidual

open DirectedFlowCutGap BinaryFractionalWalkOracle BinaryRational
open scoped NNRat

def main : IO Unit := do
  let length : Fraction := ⟨(3 : Nat).bits, (32 : Nat).bits, by decide⟩
  let A : Adjacency 13 := Vector.ofFn fun i => Vector.ofFn fun j => decide (j.val = i.val + 1)
  let w : RationalEdgeThresholds.Weights 13 := Vector.replicate 13 (Vector.replicate 13 length)
  let paid := SortedHeavyResidual.paidArcs A w
  unless RationalEdgeDecomposition.originalTotal A w == 9/8 &&
      (HeavyResidualSurplusQuota.heavy A w).card == 0 &&
      paid.card == 12 && !(LocalSpanDraw.checkSorted A w (AutomaticMeteredLabels.labels A)) &&
      SortedHeavyResidual.accepted A w do
    throw (IO.userError "expected all twelve medium-weight path arcs to be paid only by the new guard")
  let suffix := [true,false,true,false]
  let tape := List.replicate 5 false ++ suffix
  let source := MeasuredRescaleWire.encode A w
  let parsed := AutomaticSortedGuarantees.atOrder 13 (SortedHeavyResidual.original source 2 tape)
  let some (some ((some cut, _), (rest, used))) := parsed |
    throw (IO.userError "the paid residual did not produce a cut")
  unless cut == paid && rest == suffix && used == 5 do
    throw (IO.userError "the sample omitted a paid arc or failed to preserve the unread tape")
  IO.println s!"PASS sorted residual accepts original-refused weight 9/8, {cut.card} paid arcs, {used} bits, suffix 1010"
