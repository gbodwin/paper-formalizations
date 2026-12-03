import DirectedFlowCutGap.MeasuredSortedPaidResidual

open DirectedFlowCutGap BinaryFractionalWalkOracle BinaryRational
open scoped NNRat

private def fallbackTest : IO Unit := do
  let first : BinaryLargestQuota.Entry 7 :=
    ⟨⟨(1 : Nat).bits ++ [false,false], (2 : Nat).bits, by decide⟩, by constructor <;> decide⟩
  let second : BinaryLargestQuota.Entry 7 :=
    ⟨⟨(1 : Nat).bits, (5 : Nat).bits ++ [false,false], by decide⟩, by constructor <;> decide⟩
  let low : BinaryLargestQuota.Entry 7 :=
    ⟨⟨(3 : Nat).bits, (20 : Nat).bits ++ [false], by decide⟩, by constructor <;> decide⟩
  let A : Adjacency 22 := Vector.ofFn fun i => Vector.ofFn fun j =>
    decide ((j.val = i.val+1 ∧ j.val < 5) ∨ (i.val = 3 ∧ j.val = 2) ∨ (i.val = 4 ∧ j.val = 3))
  let fields : Vector (Vector (BinaryLargestQuota.Entry 7) 22) 22 := Vector.ofFn fun i =>
    Vector.ofFn fun j => if i.val = 0 then first else if i.val = 1 || j < i then second else low
  let w : RationalEdgeThresholds.Weights 22 := fields.map (fun row => row.map Subtype.val)
  let fit : ∀ e : RationalExactEdgeOracle.Edge 22, StoredBounded w[e.1.val][e.2.val] 7 := by
    intro e
    simpa only [w, Vector.getElem_map] using fields[e.1.val][e.2.val].prop
  let suffix := [true,false,true,false]
  let tape := List.replicate 6 false ++ suffix
  let old := AutomaticSortedLabels.typedDraw A w 1 tape (by decide) fit
  let checked := AutomaticSortedLabels.typedDrawChecked A w 1 tape fit
  let some (some ((some cut, _), (rest, used))) := checked.1 |
    throw (IO.userError "the checked sorted fallback did not produce a cut")
  unless (AutomaticMeteredLabels.typedDraw A w 1 tape).1.isNone &&
      checked.1 == old.1 && old.2 < checked.2 &&
      cut.card == 1 && (0,1) ∈ cut && rest == suffix && used == 6 do
    throw (IO.userError "the checked sorted fallback changed the previous selected cut")
  IO.println s!"PASS checked automatic sorted fallback preserves exact cut and suffix, recorded charges {old.2} and {checked.2}"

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
  let previous := MeasuredSortedPaidResidual.draw source 2 tape
  let computed := MeasuredSortedPaidResidual.drawChecked source 2 tape
  let observed := AutomaticSortedGuarantees.atOrder 22 computed.1
  let baseline := AutomaticSortedGuarantees.atOrder 22 previous.1
  unless observed == baseline && previous.2 == 45907256 && previous.2 < computed.2 do
    throw (IO.userError "the additional checked cutoff reads did not preserve the measured draw")
  let some (some ((some cut, _), (rest, used))) := AutomaticSortedGuarantees.atOrder 22 computed.1 |
    throw (IO.userError "the selected paid residual did not produce a cut")
  let onPath := cut.filter fun e => e.1.val < 17 ∧ e.2.val = e.1.val + 1
  unless SortedHeavyResidual.paidArcs A w == {(17,18)} &&
      (17,18) ∈ cut && decide (0 < onPath.card) && rest == suffix && used == 6 do
    throw (IO.userError "the sample omitted its residual path cut, paid connector, or unread suffix")
  unless 0 < computed.2 do
    throw (IO.userError "the metered residual computation returned no charge")
  IO.println s!"PASS checked nonempty residual pays one bridge and cuts surviving path, {cut.card} arcs, {used} bits, suffix 1010, charge {computed.2}"
  let broken := MeasuredSortedPaidResidual.drawChecked [true] 2 tape
  unless broken.1.isNone && 0 < broken.2 do
    throw (IO.userError "the malformed frame should be refused with its parsing charge")
  IO.println s!"PASS malformed frame refused with charge {broken.2}"
  let exhausted := MeasuredSortedPaidResidual.drawChecked source 2 [true]
  let some none := AutomaticSortedGuarantees.atOrder 22 exhausted.1 |
    throw (IO.userError "the accepted graph must distinguish exhausted tape from a malformed frame")
  unless 0 < exhausted.2 && exhausted.2 < computed.2 do
    throw (IO.userError "the exhausted run must charge its reached work and skip the output lift")
  IO.println s!"PASS accepted frame distinguishes exhausted tape and skips lift, charge {exhausted.2}"
  fallbackTest
