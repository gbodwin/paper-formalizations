import DirectedFlowCutGap.StoredWordFamily
import DirectedFlowCutGap.AddressedCachedTableRead
import DirectedFlowCutGap.AddressedPackedStateImport

/-! Read the selected payload from the addressed heap, retaining the tape.
The read cap can be the total number of stored digits, independent of the index. -/
namespace DirectedFlowCutGap.StoredFamilyOutput
open BinaryArithmetic ImmutableReferenceSimulation BooleanTableRead
open AddressedCachedController (Machine Represents ExtentWithin)
open AddressedCachedTableRead (word word_metered queryCells queryWork)

def read (cap : ℕ) (m : Machine 64) : Option (Bits × Bits) × ℕ :=
  match word m.base (cap+1) m.physical m.registers.d with
  | none => (none,8)
  | some found => (some (found.data,found.state.source),found.operations+8)

def budget (cap P E B : ℕ) : ℕ :=
  2*(cap+1)*queryWork (P+2*(cap+1)*queryCells E B) E B+8

theorem read_spec {H B E P cap : ℕ} {m : Machine 64} {s : BitState 64} {x : Bits}
    (rep : Represents m s) (bounded : s.Bounded H B) (extent : ExtentWithin m E)
    (size : m.physical.records ≤ P)
    (bits : BoolList (eraseState s).heap (eraseState s).registers.d x) (len : x.length ≤ cap) :
    (read cap m).1 = some (x,s.source) ∧ (read cap m).2 ≤ budget cap P E B := by
  have ptr : value m.registers.d = (eraseState s).registers.d := by rw [rep.registers]; rfl
  have width : m.registers.d.length ≤ B := by rw [rep.registers]; exact bounded.2.2.2.1.2.2.2
  have store : BoolList (eraseHeap s.heap) (eraseState s).registers.d x := bits
  obtain ⟨got,ran,eq,kept,_,_,paid⟩ := word_metered store m.base (cap+1) (Nat.lt_succ_of_le len)
    m.physical m.registers.d ptr rep.store bounded.2.2.1 extent.base width
    (Nat.add_le_add_right size (2*(cap+1)*queryCells E B))
  simp only [read,ran,eq,kept.tape,rep.tape]
  exact ⟨trivial,Nat.add_le_add_right paid 8⟩

theorem word_length {xs : List Bits} {i : ℕ} {x : Bits} (within : xs[i]? = some x) :
    x.length ≤ (xs.map List.length).sum := by
  induction xs generalizing i with
  | nil => simp at within
  | cons y xs ih =>
    rw [List.map_cons,List.sum_cons]
    cases i with
    | zero =>
      have eq : y = x := Option.some.inj within
      rw [eq]
      exact Nat.le_add_right _ _
    | succ i => exact (ih (i:=i) within).trans (Nat.le_add_left _ _)

theorem retained {s out : BitState 64} {r limit : ℕ} {x : Bits}
    (answer : StoredFamilyMachine.ResultAt s out r limit)
    (input : BoolList (eraseState s).heap r x) :
    BoolList (eraseState out).heap (eraseState out).registers.d x := by
  obtain ⟨eq,_,_,_,_,ext,h,_⟩ := answer
  rw [eq,h]
  exact PackedBooleanConstructor.boolList_extend input ext

end DirectedFlowCutGap.StoredFamilyOutput
