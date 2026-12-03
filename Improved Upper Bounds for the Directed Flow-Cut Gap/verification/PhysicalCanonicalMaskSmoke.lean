import DirectedFlowCutGap.PhysicalCanonicalMask

open DirectedFlowCutGap

private def rows : GroupedCutRows 3 :=
  ⟨[(0,1),(2,0)],by decide⟩

private def empty : GroupedCutRows 3 := ⟨[],by decide⟩

def main : IO Unit := do
  let key := PhysicalCanonicalMask.signature rows
  let original := MeasuredDistinctCutSupport.key rows.edges
  unless key.1 == [1,6] && key.1 == original && key.2 ≤ PhysicalCanonicalMask.signatureBudget 3 do
    throw (IO.userError "physical mask signature disagrees with its ordered cut")
  IO.println s!"PASS physical row-major reads return [1,6] at {key.2} recorded work"
  let collected := PhysicalCanonicalMask.collect [rows,empty,rows]
  unless collected.1 == [original,[],original] && collected.2 ≤ PhysicalCanonicalMask.collectBudget 3 3 do
    throw (IO.userError "physical signature collector changed order, duplicates or empty masks")
  IO.println s!"PASS physical signature collector preserves repeated and empty rows at {collected.2} work"
  let zero : GroupedCutRows 0 := ⟨[],by simp⟩
  let none := PhysicalCanonicalMask.signature zero
  unless none.1.isEmpty && none.2 ≤ PhysicalCanonicalMask.signatureBudget 0 do
    throw (IO.userError "zero-vertex physical mask did not have an empty signature")
  IO.println s!"PASS zero-vertex physical mask is empty at {none.2} work"
  let masks := PhysicalCanonicalMask.prepareMasks [rows,empty,rows]
  let hit := PhysicalCanonicalMask.count masks.1 (1 : Fin (3*3))
  let miss := PhysicalCanonicalMask.count masks.1 (4 : Fin (3*3))
  unless BinaryArithmetic.value hit.1 == 2 && BinaryArithmetic.value miss.1 == 0 &&
      masks.2 ≤ PhysicalCanonicalMask.prepareMasksBudget 3 3 &&
      hit.2 ≤ PhysicalCanonicalMask.countBudget 3 3 && miss.2 ≤ PhysicalCanonicalMask.countBudget 3 3 do
    throw (IO.userError "physical marginal counts or their charged budgets disagree")
  IO.println s!"PASS reused physical masks count two hits and zero hits at {hit.2} and {miss.2} work"
