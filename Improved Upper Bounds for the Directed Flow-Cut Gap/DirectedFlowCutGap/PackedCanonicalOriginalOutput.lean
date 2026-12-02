import DirectedFlowCutGap.FullPackedRom
import DirectedFlowCutGap.SerializedOriginalOutput

/-! Use the checked literal instruction stream in both original solvers. -/
namespace DirectedFlowCutGap.PackedCanonicalOriginalOutput

open BinaryArithmetic (Bits)
open PhysicalCoverAccess (Read)

private theorem driverSpec : CheckedCanonicalValidated.RomDriverSpec FullPackedRom.run 1820943 :=
  FullPackedRom.run_value

def vertex : Nat → Bits → Bits → Read Bits :=
  SerializedOriginalOutput.vertexWithVerifiedRom FullPackedRom.run 1820943 driverSpec

def edge : Nat → Bits → Bits → Read Bits :=
  SerializedOriginalOutput.edgeWithVerifiedRom FullPackedRom.run 1820943 driverSpec

theorem vertex_bits (confidence : Nat) (source tape : Bits) :
    (vertex confidence source tape).1 = (SerializedOriginalOutput.vertex confidence source tape).1 :=
  SerializedOriginalOutput.vertexWithVerifiedRom_bits FullPackedRom.run 1820943 driverSpec confidence source tape

theorem edge_bits (confidence : Nat) (source tape : Bits) :
    (edge confidence source tape).1 = (SerializedOriginalOutput.edge confidence source tape).1 :=
  SerializedOriginalOutput.edgeWithVerifiedRom_bits FullPackedRom.run 1820943 driverSpec confidence source tape

theorem vertex_paid : ∃ p : Polynomial Nat, ∀ confidence source tape,
    (vertex confidence source tape).2 ≤ p.eval (source.length + confidence) :=
  SerializedOriginalOutput.vertexWithVerifiedRom_paid FullPackedRom.run 1820943 driverSpec

theorem edge_paid : ∃ p : Polynomial Nat, ∀ confidence source tape,
    (edge confidence source tape).2 ≤ p.eval (source.length + confidence) :=
  SerializedOriginalOutput.edgeWithVerifiedRom_paid FullPackedRom.run 1820943 driverSpec

end DirectedFlowCutGap.PackedCanonicalOriginalOutput
