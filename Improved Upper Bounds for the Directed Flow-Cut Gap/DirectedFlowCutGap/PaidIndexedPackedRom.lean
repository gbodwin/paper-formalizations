import DirectedFlowCutGap.IndexedCopiedDispatch
import DirectedFlowCutGap.PackedCanonicalOriginalOutput

/-! Tabulate exact instruction-fetch fees once for the fixed ROM. This
reuses the reached packed instructions with the reference ledger. -/
namespace DirectedFlowCutGap.PaidIndexedPackedRom

open BinaryArithmetic (Bits)
open PhysicalCoverAccess (Read)
open DispatchCore (Run)

def run (threshold fuel : Nat) (input : Bits) : Read (Run 13384) :=
  let generated := FullPackedRom.source
  let loaded := InstructionRom.read 13384 generated.1
  let dispatched := Read.bind loaded fun (table, _) =>
    let reached := IndexedCopiedDispatch.run table threshold fuel
      (PhysicalSourceDispatch.parseLabel 48) input
    (some reached.1, reached.2)
  (dispatched.1, generated.2 + dispatched.2)

private theorem dispatch_eq (threshold fuel : Nat) (input : Bits)
    (table : Vector (DispatchCore.Instruction 13384) 13384) :
    IndexedCopiedDispatch.run table threshold fuel (PhysicalSourceDispatch.parseLabel 48) input =
      CachedCopiedDispatch.run table threshold fuel (PhysicalSourceDispatch.parseLabel 48) input :=
  IndexedCopiedDispatch.run_eq table threshold fuel (PhysicalSourceDispatch.parseLabel 48) input

theorem run_eq (threshold fuel : Nat) (input : Bits) :
    run threshold fuel input = FullPackedRom.run threshold fuel input := by
  simp only [run, FullPackedRom.run, dispatch_eq]

theorem driverSpec : CheckedCanonicalValidated.RomDriverSpec run 1820943 := by
  intro threshold fuel input
  rw [run_eq]
  exact FullPackedRom.run_value threshold fuel input

def vertex : Nat → Bits → Bits → Read Bits :=
  SerializedOriginalOutput.vertexWithVerifiedRom run 1820943 driverSpec

def edge : Nat → Bits → Bits → Read Bits :=
  SerializedOriginalOutput.edgeWithVerifiedRom run 1820943 driverSpec

private theorem driver_congr
    (emit : (driver : CheckedCanonicalValidated.RomDriver) → (fee : Nat) →
      CheckedCanonicalValidated.RomDriverSpec driver fee → Nat → Bits → Bits → Read Bits)
    {before after : CheckedCanonicalValidated.RomDriver} {fee : Nat}
    (same : before = after) (p : CheckedCanonicalValidated.RomDriverSpec before fee)
    (q : CheckedCanonicalValidated.RomDriverSpec after fee) :
    emit before fee p = emit after fee q := by
  subst after
  rfl

private theorem drivers : run = FullPackedRom.run :=
  funext fun threshold => funext fun fuel => funext (run_eq threshold fuel)

theorem vertex_eq : vertex = PackedCanonicalOriginalOutput.vertex :=
  driver_congr SerializedOriginalOutput.vertexWithVerifiedRom drivers _ _

theorem edge_eq : edge = PackedCanonicalOriginalOutput.edge :=
  driver_congr SerializedOriginalOutput.edgeWithVerifiedRom drivers _ _

theorem vertex_paid : ∃ p : Polynomial Nat, ∀ confidence source tape,
    (vertex confidence source tape).2 ≤ p.eval (source.length + confidence) := by
  simpa only [vertex_eq] using PackedCanonicalOriginalOutput.vertex_paid

theorem edge_paid : ∃ p : Polynomial Nat, ∀ confidence source tape,
    (edge confidence source tape).2 ≤ p.eval (source.length + confidence) := by
  simpa only [edge_eq] using PackedCanonicalOriginalOutput.edge_paid

end DirectedFlowCutGap.PaidIndexedPackedRom
