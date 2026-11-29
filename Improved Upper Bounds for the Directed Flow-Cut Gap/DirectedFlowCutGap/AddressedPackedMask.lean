import DirectedFlowCutGap.AddressedCachedTableRead
import DirectedFlowCutGap.MaskBoundaryAssembly
import DirectedFlowCutGap.PhysicalIntegerRounding

/-! The terminal packed mask is read directly from the final addressed heap.
Reading a valid output visits exactly its finite Boolean spine. -/
namespace DirectedFlowCutGap.AddressedPackedMask

open BinaryArithmetic ImmutableReferenceSimulation BooleanTableRead
open AddressedCachedController (Machine Represents ExtentWithin)
open AddressedCachedTableRead (word word_metered queryCells queryWork)
open RetainedGridState (Flags)
open PhysicalCoverAccess (Read)

private def flag (heap : NaturalHeap) (root : ℕ) : Option Bool :=
  match heap[root]? with
  | some (.flag b) => some b
  | _ => none

private theorem readList_word {heap : NaturalHeap} (fuel root : ℕ) {bits : Bits}
    (ran : PhysicalCoverReader.readList heap (flag heap) fuel root = some bits) :
    BoolList heap root bits := by
  induction fuel generalizing root bits with
  | zero => simp only [PhysicalCoverReader.readList,reduceCtorEq] at ran
  | succ fuel ih =>
    cases seen : heap[root]? with
    | none => simp only [PhysicalCoverReader.readList,seen,reduceCtorEq] at ran
    | some cell =>
      cases cell with
      | flag b => simp only [PhysicalCoverReader.readList,seen,reduceCtorEq] at ran
      | nil =>
        have empty : [] = bits := by simpa only [PhysicalCoverReader.readList,seen,Option.some.injEq] using ran
        exact empty ▸ BoolList.nil seen
      | pair first tail =>
        simp only [PhysicalCoverReader.readList,seen] at ran
        change (flag heap first).bind (fun b => (PhysicalCoverReader.readList heap (flag heap) fuel tail).bind
          fun rest => some (b::rest)) = some bits at ran
        cases head : heap[first]? with
        | none => simp only [flag,head,Option.bind_none,reduceCtorEq] at ran
        | some item =>
          cases item with
          | nil => simp only [flag,head,Option.bind_none,reduceCtorEq] at ran
          | pair a b => simp only [flag,head,Option.bind_none,reduceCtorEq] at ran
          | flag b =>
            simp only [flag,head,Option.bind_some] at ran
            cases more : PhysicalCoverReader.readList heap (flag heap) fuel tail with
            | none => simp only [more,Option.bind_none,reduceCtorEq] at ran
            | some suffix =>
              have content : b::suffix = bits := by simpa only [more,Option.bind_some,Option.some.injEq] using ran
              exact content ▸ BoolList.cons seen head (ih tail more)

def read {C : ℕ} (n : ℕ) (m : Machine C) : Read (Flags n × Bits) :=
  match word m.base (n+1) m.physical m.registers.d with
  | none => (none,8)
  | some output =>
    let mask := MaskBoundaryAssembly.run n output.data
    (some (mask.1,output.state.source),output.operations+mask.2+8)

def budget (n P E B : ℕ) : ℕ :=
  2*(n+1)*queryWork (P+2*(n+1)*queryCells E B) E B+16*(2*n+1)^2+8

theorem read_spec {C n H B E P : ℕ} {m : Machine C} {logical : BitState C} {bits : Bits}
    (represented : Represents m logical) (bounded : logical.Bounded H B)
    (extent : ExtentWithin m E) (physical : m.physical.records ≤ P)
    (stored : PhysicalCoverReader.readWord (eraseState logical).heap (eraseState logical).registers.d = some bits)
    (count : bits.length = n) :
    (read n m).1 = some (PhysicalIntegerRounding.fromWord n bits,logical.source) ∧
      (read n m).2 ≤ budget n P E B := by
  have pointer : value m.registers.d = (eraseState logical).registers.d := by rw [represented.registers]; rfl
  have width : m.registers.d.length ≤ B := by rw [represented.registers]; exact bounded.2.2.2.1.2.2.2
  have shape : BoolList (eraseHeap logical.heap) (eraseState logical).registers.d bits :=
    readList_word _ _ stored
  have cap := Nat.add_le_add_right physical (2*(n+1)*queryCells E B)
  obtain ⟨got,ran,eq,kept,_,_,paid⟩ := word_metered shape m.base (n+1) (by rw [count]; exact Nat.lt_succ_self _)
    m.physical m.registers.d pointer represented.store bounded.2.2.1 extent.base width cap
  have suffix := kept.tape.trans represented.tape
  simp only [read,ran,eq,suffix,MaskBoundaryAssembly.result_at]
  exact ⟨rfl,Nat.add_le_add_right (Nat.add_le_add paid (MaskBoundaryAssembly.paid n bits)) 8⟩

end DirectedFlowCutGap.AddressedPackedMask
