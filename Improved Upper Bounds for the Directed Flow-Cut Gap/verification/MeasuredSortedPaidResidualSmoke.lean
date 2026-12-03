import DirectedFlowCutGap.MeasuredSortedPaidResidual

open DirectedFlowCutGap BinaryFractionalWalkOracle BinaryRational
open scoped NNRat

def main : IO Unit := do
  let tiny : BinaryLargestQuota.Entry 12 :=
    ⟨⟨(61 : Nat).bits, (1024 : Nat).bits, by decide⟩, by constructor <;> decide⟩
  let bridge : BinaryLargestQuota.Entry 12 :=
    ⟨⟨(3 : Nat).bits, (32 : Nat).bits, by decide⟩, by constructor <;> decide⟩
  let A : Adjacency 22 := Vector.ofFn fun i => Vector.ofFn fun j =>
    decide (j.val = i.val + 1 ∧ j.val ≤ 18)
  let entries : Vector (Vector (BinaryLargestQuota.Entry 12) 22) 22 := Vector.ofFn fun i =>
    Vector.replicate 22 (if i.val = 17 then bridge else tiny)
  let w : RationalEdgeThresholds.Weights 22 := entries.map (fun row => row.map Subtype.val)
  let fit : ∀ e : RationalExactEdgeOracle.Edge 22, StoredBounded w[e.1.val][e.2.val] 12 := by
    intro e
    simpa only [w, Vector.getElem_map] using entries[e.1.val][e.2.val].prop
  let suffix := [true,false,true,false]
  let tape := List.replicate 6 false ++ suffix
  let ordinary := AutomaticSortedLabels.typedDraw A w 2 tape (by decide) fit
  unless ordinary.1.isNone do
    throw (IO.userError "the fixture is required to refuse the earlier measured guard")
  let source := MeasuredRescaleWire.encode A w
  let computed := MeasuredSortedPaidResidual.draw source 2 tape
  let some (some ((some cut, _), (rest, used))) := AutomaticSortedGuarantees.atOrder 22 computed.1 |
    throw (IO.userError "the selected paid residual did not produce a cut")
  let onPath := cut.filter fun e => e.1.val < 17 ∧ e.2.val = e.1.val + 1
  unless SortedHeavyResidual.paidArcs A w == {(17,18)} &&
      (17,18) ∈ cut && decide (0 < onPath.card) && rest == suffix && used == 6 do
    throw (IO.userError "the sample omitted its residual path cut, paid connector, or unread suffix")
  unless 0 < computed.2 do
    throw (IO.userError "the metered residual computation returned no charge")
  IO.println s!"PASS measured nonempty residual pays one bridge and cuts surviving path, {cut.card} arcs, {used} bits, suffix 1010, charge {computed.2}"
  let broken := MeasuredSortedPaidResidual.draw [true] 2 tape
  unless broken.1.isNone && 0 < broken.2 do
    throw (IO.userError "the malformed frame should be refused with its parsing charge")
  IO.println s!"PASS malformed frame refused with charge {broken.2}"
  let exhausted := MeasuredSortedPaidResidual.draw source 2 [true]
  let some none := AutomaticSortedGuarantees.atOrder 22 exhausted.1 |
    throw (IO.userError "the accepted graph must distinguish exhausted tape from a malformed frame")
  unless 0 < exhausted.2 && exhausted.2 < computed.2 do
    throw (IO.userError "the exhausted run must charge its reached work and skip the output lift")
  IO.println s!"PASS accepted frame distinguishes exhausted tape and skips lift, charge {exhausted.2}"
