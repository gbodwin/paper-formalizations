import DirectedFlowCutGap.RefinedSurplusBlocks

open DirectedFlowCutGap BinaryArithmetic BinaryRational BinaryFractionalWalkOracle
open scoped NNRat

def main : IO Unit := do
  let label := fun i : Fin 22 => i.val / 11
  let index := fun i : Fin 22 => i.val % 11
  let A : Adjacency 22 := Vector.ofFn fun i =>
    Vector.ofFn fun j =>
      decide (label i = label j ∧ (index j = index i + 1 ∨ index j ≤ index i))
  let equal : Fraction := ⟨(9 : Nat).bits, (20 : Nat).bits, by decide⟩
  let unequal₀ : Fraction := ⟨(12 : Nat).bits, (25 : Nat).bits, by decide⟩
  let unequal₁ : Fraction := ⟨(21 : Nat).bits, (50 : Nat).bits, by decide⟩
  let light : Fraction := ⟨[true], (80 : Nat).bits, by decide⟩
  let other : Fraction := ⟨[true], (330 : Nat).bits, by decide⟩
  let w : RationalEdgeThresholds.Weights 22 := Vector.ofFn fun i =>
    Vector.ofFn fun j =>
      if index i < index j then
        if index i < 2 then
          if label i = 0 then equal else if index i = 0 then unequal₀ else unequal₁
        else light
      else other
  let block := fun k => (RationalExactEdgeOracle.arcSet A).filter fun e => label e.1 = k
  let left := RefinedSurplusBlocks.restrict A (block 0)
  let right := RefinedSurplusBlocks.restrict A (block 1)
  unless RationalEdgeDecomposition.originalTotal A w == 12/5 &&
      RationalPositiveArcEdgeFamily.count A w == 152 &&
      decide (SurplusExcessWire.Accepted left w) && decide (SurplusExcessWire.Accepted right w) &&
      RationalEdgeThresholds.far A w (0,10) &&
      RationalEdgeThresholds.far A w (11,21) do
    throw (IO.userError "two-block fixture missed its original demands or refined local guards")
  let L := NormalizedSurplusQuota.cuts left w
  let R := NormalizedSurplusQuota.cuts right w
  let assembled := List.zipWith (· ∪ ·)
    (UniformFamilyPad.repeatTo L 44) (UniformFamilyPad.repeatTo R 44)
  unless L.length == 44 && R.length == 43 && assembled.length == 44 &&
      assembled.all (fun cut => cut.card == 2 &&
        (decide ((0,1) ∈ cut) || decide ((1,2) ∈ cut)) &&
        (decide ((11,12) ∈ cut) || decide ((12,13) ∈ cut))) do
    throw (IO.userError "alignment lost the original demanded cut in one block")
  IO.println "PASS two 76-arc blocks at original weight 12/5 joined 44 and 43 quotas into 44 cuts"
