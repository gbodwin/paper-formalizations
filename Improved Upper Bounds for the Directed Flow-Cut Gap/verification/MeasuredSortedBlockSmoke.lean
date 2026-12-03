import DirectedFlowCutGap.MeasuredSortedBlock

open DirectedFlowCutGap BinaryFractionalWalkOracle BinaryRational BinaryArithmetic
open scoped NNRat

private def row {m : Nat} (values : Vector (BinaryLargestQuota.Entry 7) m) :
    Vector Fraction m :=
  values.map Subtype.val

def main : IO Unit := do
  let first : BinaryLargestQuota.Entry 7 :=
    ⟨⟨(1 : Nat).bits ++ [false,false], (2 : Nat).bits, by decide⟩, by constructor <;> decide⟩
  let second : BinaryLargestQuota.Entry 7 :=
    ⟨⟨(1 : Nat).bits, (5 : Nat).bits ++ [false,false], by decide⟩, by constructor <;> decide⟩
  let low : BinaryLargestQuota.Entry 7 :=
    ⟨⟨(3 : Nat).bits, (20 : Nat).bits ++ [false], by decide⟩, by constructor <;> decide⟩
  let A : Adjacency 22 := Vector.ofFn fun i => Vector.ofFn fun j =>
    decide ((j.val = i.val+1 ∧ j.val < 5) ∨ (i.val = 3 ∧ j.val = 2) ∨ (i.val = 4 ∧ j.val = 3))
  let entries : Vector (Vector (BinaryLargestQuota.Entry 7) 22) 22 :=
    Vector.ofFn fun i => Vector.ofFn fun j => if i.val = 0 then first else if i.val = 1 || j < i then second else low
  let w : RationalEdgeThresholds.Weights 22 := entries.map row
  let fit : ∀ e : RationalExactEdgeOracle.Edge 22, StoredBounded w[e.1.val][e.2.val] 7 := by
    intro e
    simpa only [w, row, Vector.getElem_map] using entries[e.1.val][e.2.val].prop
  let localGuard := MeasuredSortedQuota.run A w 5 (by decide) fit
  let ambient := MeasuredSortedQuota.run A w 21 (by decide) fit
  unless RationalEdgeDecomposition.originalTotal A w == 7/5 && localGuard.1 && !ambient.1 &&
      0 < localGuard.2 && localGuard.2 < ambient.2 do
    throw (IO.userError "expected the sorted binary guard to accept only the local span")
  IO.println s!"PASS sorted binary graph guard local span passes at {localGuard.2}; ambient refuses at {ambient.2}"

  let labels : Fin 22 → Fin 2 := fun i => if i.val < 5 then 0 else 1
  let prepared := MeasuredSortedBlock.prepare A w labels 0 (by decide) fit
  let some cuts := prepared.1 |
    throw (IO.userError "the sorted local preparation refused its certified block")
  unless cuts.length == 2*22 && cuts.all (fun cut => decide ((0,1) ∈ cut)) do
    throw (IO.userError s!"unexpected measured quota dimensions, length {cuts.length}, demanded {(cuts.filter fun cut => decide ((0,1) ∈ cut)).length}")
  IO.println s!"PASS measured sorted block builds {cuts.length} demanded cuts, charge {prepared.2}"
