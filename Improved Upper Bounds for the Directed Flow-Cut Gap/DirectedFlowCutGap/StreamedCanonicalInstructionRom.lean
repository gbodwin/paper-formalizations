import DirectedFlowCutGap.MeasuredIndexedInstructionRom
import DirectedFlowCutGap.CanonicalInstructionRom

/-! Generate the canonical instruction bytes from the compiler slots,
then feed them to the checked loader and dispatcher. -/
namespace DirectedFlowCutGap.StreamedCanonicalInstructionRom

open BinaryArithmetic (Bits)
open DispatchCore (Instruction Run)
open PhysicalCoverAccess (Read)

private def compileSlot (address : Fin 13384) : Instruction 13384 :=
  NaturalDispatchRefinement.encode (PhysicalSourceDispatch.program address)

def source : Bits × Nat := MeasuredIndexedInstructionRom.write compileSlot []

theorem source_eq : source.1 = CanonicalInstructionRom.source :=
  MeasuredIndexedInstructionRom.write_value compileSlot []

theorem source_paid : source.2 ≤ MeasuredIndexedInstructionRom.budget 13384 :=
  MeasuredIndexedInstructionRom.write_paid compileSlot []

def run (threshold fuel : Nat) (input : Bits) : Read (Run 13384) :=
  let generated := source
  let loaded := InstructionRom.read 13384 generated.1
  let dispatched := Read.bind loaded fun (table, _) =>
    let reached := CachedCopiedDispatch.run table threshold fuel (PhysicalSourceDispatch.parseLabel 48) input
    (some reached.1, reached.2)
  (dispatched.1, generated.2 + dispatched.2)

theorem run_eq (threshold fuel : Nat) (input : Bits) :
    let prior := CanonicalInstructionRom.run threshold fuel input
    run threshold fuel input = (prior.1, source.2 + prior.2) := by
  simp only [run, source_eq, CanonicalInstructionRom.run, CanonicalInstructionRom.load]

theorem run_polynomial {threshold : Nat} (positive : 0 < threshold) :
    ∃ p : Polynomial Nat, ∀ fuel input, (run threshold fuel input).2 ≤ p.eval fuel := by
  obtain ⟨p, priorPaid⟩ := CanonicalInstructionRom.run_polynomial positive
  refine ⟨Polynomial.C (MeasuredIndexedInstructionRom.budget 13384) + p, fun fuel input => ?_⟩
  rw [run_eq, Polynomial.eval_add, Polynomial.eval_C]
  exact Nat.add_le_add source_paid (priorPaid fuel input)

end DirectedFlowCutGap.StreamedCanonicalInstructionRom
