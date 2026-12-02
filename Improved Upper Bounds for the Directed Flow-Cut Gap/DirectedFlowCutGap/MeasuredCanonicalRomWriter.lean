import DirectedFlowCutGap.MeasuredInstructionRomWriter
import DirectedFlowCutGap.CanonicalInstructionRom

/-! Run the canonical checked dispatcher after paying for both
serialization and loading of its typed instruction table. -/
namespace DirectedFlowCutGap.MeasuredCanonicalRomWriter

open BinaryArithmetic (Bits)
open DispatchCore (Run)
open PhysicalCoverAccess (Read)

def encoded : Bits × Nat := MeasuredInstructionRomWriter.write PhysicalCanonicalChecked.checkedInstructions []

def run (threshold fuel : Nat) (input : Bits) : Read (Run 13384) :=
  let built := encoded
  let loaded := InstructionRom.read 13384 built.1
  let dispatched := Read.bind loaded fun (table, _) =>
    let reached := CachedCopiedDispatch.run table threshold fuel (PhysicalSourceDispatch.parseLabel 48) input
    (some reached.1, reached.2)
  (dispatched.1, built.2 + dispatched.2)

theorem run_eq (threshold fuel : Nat) (input : Bits) :
    let original := CanonicalInstructionRom.run threshold fuel input
    run threshold fuel input = (original.1, encoded.2 + original.2) := by
  have bits : encoded.1 = CanonicalInstructionRom.source :=
    MeasuredInstructionRomWriter.write_value PhysicalCanonicalChecked.checkedInstructions []
  simp only [run, bits, CanonicalInstructionRom.run, CanonicalInstructionRom.load]

theorem run_polynomial {threshold : Nat} (positive : 0 < threshold) :
    ∃ p : Polynomial Nat, ∀ fuel input, (run threshold fuel input).2 ≤ p.eval fuel := by
  obtain ⟨p, steps⟩ := CanonicalInstructionRom.run_polynomial positive
  refine ⟨Polynomial.C (MeasuredInstructionRomWriter.budget 13384) + p, fun fuel input => ?_⟩
  rw [run_eq, Polynomial.eval_add, Polynomial.eval_C]
  exact Nat.add_le_add (MeasuredInstructionRomWriter.write_paid _ _) (steps fuel input)

end DirectedFlowCutGap.MeasuredCanonicalRomWriter
