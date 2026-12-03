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
  let localGuard := MeasuredSortedQuota.runCheckedBalanced A w 5 fit
  let ambient := MeasuredSortedQuota.runCheckedBalanced A w 21 fit
  unless RationalEdgeDecomposition.originalTotal A w == 7/5 && localGuard.1 && !ambient.1 &&
      0 < localGuard.2 && localGuard.2 < ambient.2 do
    throw (IO.userError "expected the sorted binary guard to accept only the local span")
  IO.println s!"PASS checked binary graph guard local span passes at {localGuard.2}; ambient refuses at {ambient.2}"

  let labels : Fin 22 → Fin 2 := fun i => if i.val < 5 then 0 else 1
  let baseline := MeasuredSortedBlock.prepareBalanced A w labels 0 (by decide) fit
  let prepared := MeasuredSortedBlock.prepareCheckedBalanced A w labels 0 fit
  unless prepared.1 == baseline.1 do
    throw (IO.userError "checked preparation changed its ordered cuts")
  let some cuts := prepared.1 |
    throw (IO.userError "the sorted local preparation refused its certified block")
  unless cuts.length == 2*22 && cuts.all (fun cut => decide ((0,1) ∈ cut)) do
    throw (IO.userError "the checked preparation did not produce 44 cuts containing the demanded arc")
  IO.println s!"PASS checked sorted block builds {cuts.length} demanded cuts, charge {prepared.2}"

  let sparse : Adjacency 2 := Vector.ofFn fun u => Vector.ofFn fun v => u == v
  let reserved : Adjacency 2 := Vector.ofFn fun u => Vector.ofFn fun _ => u == 1
  let zero : BinaryLargestQuota.Entry 7 := ⟨BinaryRational.zero, by constructor <;> decide⟩
  let padded : Vector (Vector (BinaryLargestQuota.Entry 7) 2) 2 :=
    #v[#v[zero, first], #v[low, second]]
  let raw : RationalEdgeThresholds.Weights 2 := padded.map row
  let bounded : ∀ e : RationalExactEdgeOracle.Edge 2, StoredBounded raw[e.1.val][e.2.val] 7 := by
    intro e
    simpa only [raw, row, Vector.getElem_map] using padded[e.1.val][e.2.val].prop
  let remaining := CheckedQuotaArcReads.run sparse reserved raw bounded
  let mass := CheckedQuotaMass.run sparse raw bounded
  let fields := remaining.1.map fun f => (f.val.num, f.val.den)
  unless fields == [(zero.val.num, zero.val.den)] && (decode mass.1).value == 1/5 &&
      0 < remaining.2 && 0 < mass.2 do
    throw (IO.userError "expected to retain an actual zero and ignore both absent positive fields")
  IO.println s!"PASS checked arc collection retains the actual zero, total 1/5, charges {remaining.2} and {mass.2}"
