import DirectedFlowCutGap.AddressedCompactResourcePolynomial
import DirectedFlowCutGap.PhysicalCoverAccess

/-! Query the reached compact heap through its retained root and extent.
Each immutable query has its own temporary physical records. -/
namespace DirectedFlowCutGap.AddressedCompactTerminalAccess

open BinaryArithmetic ImmutableReferenceSimulation
open AddressedCachedController (Machine)
open AddressedCompactController (Represents)
open PhysicalCoverAccess (Read)
open AddressedCompactResourcePolynomial (lookupWork)

def cell {C : ℕ} (frame : Machine C) (address : Bits) : Read (Cell Bits) :=
  match AddressedCompactCellRead.read frame.physical frame.base frame.next address with
  | none => (none,4)
  | some found => (found.cell,found.operations+4)

theorem cell_value {C : ℕ} {frame : Machine C} {logical : BitState C}
    (related : Represents frame logical) (address : Bits) :
    (cell frame address).1=(PhysicalCoverAccess.access logical.heap address).1 := by
  obtain ⟨typed,legacy,cache,ready,same,packed,stored⟩ := related.store
  have size : value frame.next=cache.cells.size := by
    rw [related.next,related.dense,stored,Array.length_toList]
  obtain ⟨got,_,ran,found,_,_,_,_,_,_,_⟩ :=
    AddressedCompactCellRead.read_spec frame.physical typed legacy cache (value frame.base)
      frame.base frame.next address ready same packed rfl size
  simp only [cell,ran,found,PhysicalCoverAccess.access,lookup_value,stored,Array.getElem?_toList]

theorem cell_metered {C P A B : ℕ} {frame : Machine C} {logical : BitState C}
    (related : Represents frame logical) (physical : frame.physical.records ≤ P)
    (base : frame.base.length ≤ A) (length : frame.next.length ≤ B)
    {address : Bits} (fits : address.length ≤ B) :
    (cell frame address).2 ≤ lookupWork P A B+4 := by
  obtain ⟨typed,legacy,cache,ready,same,packed,stored⟩ := related.store
  have size : value frame.next=cache.cells.size := by
    rw [related.next,related.dense,stored,Array.length_toList]
  obtain ⟨got,_,ran,_,_,_,_,_,_,_,paid⟩ :=
    AddressedCompactCellRead.read_spec frame.physical typed legacy cache (value frame.base)
      frame.base frame.next address ready same packed rfl size
  have records : frame.physical.heap.length ≤ P := by
    unfold State.records at physical
    omega
  have cap : AddressedCompactCellRead.budget frame.physical.heap.length frame.base frame.next address ≤
      AddressedCompactController.readerWork P A B := by
    dsimp only [AddressedCompactCellRead.budget,AddressedCompactController.readerWork,
      AddressedCompactController.readKeyWidth,AddressedCompactCellRead.keyWidth,
      AddressedCompactReadback.queryBudget,AddressedCachedHeapReadback.readBudget,
      ImmutableReferenceTerminal.completeBound,ImmutableReferenceSimulation.stepBound,
      ImmutableReferenceSimulation.runBound]
    have sum : address.length+frame.next.length ≤ 2*B := by omega
    gcongr
  simp only [cell,ran,AddressedCompactResourcePolynomial.lookupWork_nat]
  exact Nat.add_le_add_right (paid.trans cap) 4

end DirectedFlowCutGap.AddressedCompactTerminalAccess
