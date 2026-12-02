import DirectedFlowCutGap.MeasuredCanonicalSlot
import DirectedFlowCutGap.StreamedCanonicalInstructionRom

/-! Reserve a verified charge for the reached tests, offset and label
relocation in each fixed compiler slot before the checked loader runs. -/
namespace DirectedFlowCutGap.PaidCanonicalSlotsRom

open scoped BigOperators
open BinaryArithmetic (Bits)
open DispatchCore (Instruction Run)
open PhysicalCoverAccess (Read)

private def instruction (address : Fin 13384) : Instruction 13384 :=
  NaturalDispatchRefinement.encode (MeasuredCanonicalSlot.compile address).1

private theorem instruction_value : instruction = PhysicalCanonicalChecked.program := by
  funext address
  exact congrArg NaturalDispatchRefinement.encode (MeasuredCanonicalSlot.compile_value address)

private def reserve (written : Bits × Nat) (fee : Nat) : Bits × Nat :=
  (written.1, written.2 + fee)

private theorem reserve_paid (written : Bits × Nat) {bound : Nat} (fee : Nat)
    (fits : written.2 ≤ bound) : (reserve written fee).2 ≤ bound + fee :=
  Nat.add_le_add_right fits fee

def source : Bits × Nat :=
  reserve (MeasuredIndexedInstructionRom.write instruction []) (13384 * MeasuredCanonicalSlot.budget)

def budget : Nat :=
  MeasuredIndexedInstructionRom.budget 13384 + 13384 * MeasuredCanonicalSlot.budget

private theorem all_fees {n : Nat} (fee : Fin n → Nat) (cap : Nat)
    (upper : ∀ address, fee address ≤ cap) : (∑ address : Fin n, fee address) ≤ n*cap := by
  calc
    _ ≤ ∑ _address : Fin n, cap := Finset.sum_le_sum fun address _ => upper address
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]

theorem compiled_slot_charges :
    (∑ pc : Fin 13384, (MeasuredCanonicalSlot.compile pc).2) ≤ 13384 * MeasuredCanonicalSlot.budget :=
  all_fees _ _ MeasuredCanonicalSlot.compile_paid

private theorem table_value {slots : Nat} (program : Fin slots → Instruction slots)
    (table : Vector (Instruction slots) slots) (agrees : ∀ address, program address = table.get address) :
    (MeasuredIndexedInstructionRom.write program []).1 = InstructionRom.write table [] := by
  have same : Vector.ofFn program = table := by
    apply Vector.ext
    intro i within
    rw [Vector.getElem_ofFn]
    exact agrees ⟨i, within⟩
  exact (MeasuredIndexedInstructionRom.write_value program []).trans
    (congrArg (fun code => InstructionRom.write code []) same)

attribute [local irreducible] instruction PhysicalCanonicalChecked.checkedInstructions PhysicalCanonicalChecked.program
  MeasuredIndexedInstructionRom.write in
theorem source_value : source.1 = CanonicalInstructionRom.source := by
  unfold source reserve CanonicalInstructionRom.source
  dsimp only
  apply table_value
  intro address
  exact (congrFun instruction_value address).trans
    (congrFun PhysicalCanonicalChecked.checkedInstructions_value address).symm

attribute [local irreducible] instruction MeasuredCanonicalSlot.budget MeasuredIndexedInstructionRom.write
  MeasuredIndexedInstructionRom.budget in
theorem source_paid : source.2 ≤ budget :=
  reserve_paid _ _ (MeasuredIndexedInstructionRom.write_paid instruction [])

def run (threshold fuel : Nat) (input : Bits) : Read (Run 13384) :=
  let generated := source
  let loaded := InstructionRom.read 13384 generated.1
  let dispatched := Read.bind loaded fun (table, _) =>
    let reached := CachedCopiedDispatch.run table threshold fuel (PhysicalSourceDispatch.parseLabel 48) input
    (some reached.1, reached.2)
  (dispatched.1, generated.2 + dispatched.2)

attribute [local irreducible] source CanonicalInstructionRom.source in
theorem run_value (threshold fuel : Nat) (input : Bits) :
    let before := CanonicalInstructionRom.run threshold fuel input
    run threshold fuel input = (before.1, source.2 + before.2) := by
  simp only [run, source_value, CanonicalInstructionRom.run, CanonicalInstructionRom.load]

attribute [local irreducible] source budget CanonicalInstructionRom.run in
theorem run_polynomial {threshold : Nat} (positive : 0 < threshold) :
    ∃ p : Polynomial Nat, ∀ fuel input, (run threshold fuel input).2 ≤ p.eval fuel := by
  obtain ⟨p, paid⟩ := CanonicalInstructionRom.run_polynomial positive
  refine ⟨Polynomial.C budget + p, fun fuel input => ?_⟩
  rw [run_value, Polynomial.eval_add, Polynomial.eval_C]
  exact Nat.add_le_add source_paid (paid fuel input)

end DirectedFlowCutGap.PaidCanonicalSlotsRom
