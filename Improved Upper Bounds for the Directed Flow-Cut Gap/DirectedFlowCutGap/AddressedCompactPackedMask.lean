import DirectedFlowCutGap.AddressedCompactTerminalAccess
import DirectedFlowCutGap.BinaryCoverReadback
import DirectedFlowCutGap.MaskBoundaryAssembly

/-! Read the terminal hard-round mask from actual compact cell lookups. -/
namespace DirectedFlowCutGap.AddressedCompactPackedMask

open BinaryArithmetic ImmutableReferenceSimulation
open AddressedCachedController (Machine)
open AddressedCompactController (Represents)
open AddressedCompactTerminalAccess (cell cell_metered cell_value)
open AddressedCompactResourcePolynomial (lookupWork)
open PhysicalCoverAccess (Read readWordWith)
open RetainedGridState (Flags)

def read {C : ℕ} (n : ℕ) (m : Machine C) : Read (Flags n × Bits) :=
  let cells := DirectNaturalView.decode m.next
  let word := readWordWith (cell m) cells.1 m.registers.d
  match word.1 with
  | none => (none,word.2+cells.2+8)
  | some bits =>
    let mask := MaskBoundaryAssembly.run n bits
    (some (mask.1,m.physical.source),word.2+cells.2+mask.2+8)

def budget {R : Type*} [Semiring R] (n H B fee : R) : R :=
  H*(fee+fee)+16*(B+1)^2+16*(2*n+1)^2+8

set_option maxHeartbeats 700000 in
theorem read_spec {C n H P A B : ℕ} {m : Machine C} {logical : BitState C} {bits : Bits}
    (related : Represents m logical) (bounded : logical.Bounded H B)
    (physical : m.physical.records ≤ P) (base : m.base.length ≤ A)
    (stored : PhysicalCoverReader.readWord (eraseState logical).heap (eraseState logical).registers.d=some bits) :
    (read n m).1=some (PhysicalIntegerRounding.fromWord n bits,logical.source) ∧
      (read n m).2 ≤ budget n H B (lookupWork P A B+4) := by
  let size := DirectNaturalView.decode m.next
  let word := readWordWith (cell m) size.1 m.registers.d
  have numeric : size.1=logical.heap.length := by
    simp only [size,DirectNaturalView.decode_eq,BinaryNaturalView.decode_value,related.next,related.dense]
  have actual : word.1=some bits := by
    unfold word
    rw [numeric,related.registers,BinaryCoverReadback.readWordWithLookup_value _ _ _ (cell_value related)]
    exact (PhysicalCoverAccess.readWord_value logical.heap logical.registers.d).trans stored
  have width : m.next.length ≤ B := by rw [related.next]; exact bounded.2.1
  have copied : size.2 ≤ 16*(B+1)^2 := by
    unfold size
    rw [DirectNaturalView.decode_eq]
    exact (BinaryNaturalView.decode_paid m.next).trans (by gcongr)
  have fields {addr a b : Bits} (seen : (cell m addr).1=some (.pair a b)) : a.length ≤ B ∧ b.length ≤ B :=
    lookup_bounded bounded.2.2.1 ((cell_value related addr).symm.trans seen)
  have root : m.registers.d.length ≤ B := by rw [related.registers]; exact bounded.2.2.2.1.2.2.2
  have heapSize : size.1 ≤ H := by
    rw [numeric]
    have records := bounded.1
    unfold State.records at records
    omega
  have measured : word.2 ≤ size.1*((lookupWork P A B+4)+(lookupWork P A B+4)) :=
    BinaryCoverReadback.readWordWithLookup_paid root
      (fun {addr} fits => cell_metered related physical base width (address:=addr) fits) fields
  have charged := measured.trans (Nat.mul_le_mul_right _ heapSize)
  have assembled := MaskBoundaryAssembly.paid n bits
  refine ⟨?_,?_⟩
  · simp only [read,← show word=readWordWith (cell m) (DirectNaturalView.decode m.next).1 m.registers.d from rfl,
      actual,MaskBoundaryAssembly.result_at,related.tape]
    rfl
  · change (match word.1 with
      | none => ((none : Option (Flags n × Bits)),word.2+size.2+8)
      | some bits => (some ((MaskBoundaryAssembly.run n bits).1,m.physical.source),
          word.2+size.2+(MaskBoundaryAssembly.run n bits).2+8)).2 ≤ _
    rw [actual]
    change word.2+size.2+(MaskBoundaryAssembly.run n bits).2+8 ≤ _
    unfold budget
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add charged copied) assembled) 8

open Polynomial in
theorem budget_eval (n H B fee : Polynomial ℕ) (x : ℕ) :
    (budget n H B fee).eval x=budget (n.eval x) (H.eval x) (B.eval x) (fee.eval x) := by
  simp only [budget,eval_add,eval_mul,eval_pow,eval_ofNat,eval_one]

end DirectedFlowCutGap.AddressedCompactPackedMask
