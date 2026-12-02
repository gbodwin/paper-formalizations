import DirectedFlowCutGap.InstructionRom
import DirectedFlowCutGap.CachedCopiedDispatch
import DirectedFlowCutGap.PhysicalCanonicalChecked

/-! Feed the serialized immutable instruction bank to the real checked
dispatcher. Loading the bank has its own bound in the recorded charge. -/
namespace DirectedFlowCutGap.CanonicalInstructionRom

open BinaryArithmetic (Bits)
open DispatchCore
open PhysicalCoverAccess (Read)

def source : Bits := InstructionRom.write PhysicalCanonicalChecked.checkedInstructions []

def load : Read (Vector (Instruction 13384) 13384 × Bits) := InstructionRom.read 13384 source

theorem load_spec : load.1 = some (PhysicalCanonicalChecked.checkedInstructions, []) ∧
    load.2 ≤ InstructionRom.readBudget 13384 :=
  InstructionRom.read_spec PhysicalCanonicalChecked.checkedInstructions []

def run (threshold fuel : Nat) (input : Bits) : Read (Run 13384) :=
  Read.bind load fun (table, _) =>
    let reached := CachedCopiedDispatch.run table threshold fuel (PhysicalSourceDispatch.parseLabel 48) input
    (some reached.1, reached.2)

private theorem bind_loaded {A B : Type} (loaded : Read A) (value : A)
    (continuation : A → Read B) (available : loaded.1 = some value) :
    Read.bind loaded continuation =
      ((continuation value).1, loaded.2 + (continuation value).2) := by
  unfold Read.bind
  rw [available]

theorem run_spec (threshold fuel : Nat) (input : Bits) :
    let prior := CachedCopiedDispatch.run PhysicalCanonicalChecked.checkedInstructions threshold fuel
      (PhysicalSourceDispatch.parseLabel 48) input
    run threshold fuel input = (some prior.1, load.2 + prior.2) :=
  bind_loaded load (PhysicalCanonicalChecked.checkedInstructions, [])
    (fun (table, _) =>
      let reached := CachedCopiedDispatch.run table threshold fuel (PhysicalSourceDispatch.parseLabel 48) input
      (some reached.1, reached.2)) load_spec.1

theorem run_polynomial {threshold : Nat} (positive : 0 < threshold) :
    ∃ p : Polynomial Nat, ∀ fuel input, (run threshold fuel input).2 ≤ p.eval fuel := by
  obtain ⟨p, priorPaid⟩ := CopiedMemoryDispatch.run_polynomial PhysicalCanonicalChecked.checkedInstructions positive
  refine ⟨Polynomial.C (InstructionRom.readBudget 13384) + p, fun fuel input => ?_⟩
  rw [run_spec, Polynomial.eval_add, Polynomial.eval_C, CachedCopiedDispatch.run_eq]
  exact Nat.add_le_add load_spec.2 (priorPaid fuel (PhysicalSourceDispatch.parseLabel 48) input)

end DirectedFlowCutGap.CanonicalInstructionRom
