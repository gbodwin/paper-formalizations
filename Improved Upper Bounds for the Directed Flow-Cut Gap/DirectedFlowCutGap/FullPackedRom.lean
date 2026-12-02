import DirectedFlowCutGap.PackedRomPart00
import DirectedFlowCutGap.PackedRomPart01
import DirectedFlowCutGap.PackedRomPart02
import DirectedFlowCutGap.PackedRomPart03
import DirectedFlowCutGap.PackedRomPart04
import DirectedFlowCutGap.PackedRomPart05
import DirectedFlowCutGap.PackedRomPart06
import DirectedFlowCutGap.PackedRomPart07
import DirectedFlowCutGap.PackedRomPart08
import DirectedFlowCutGap.PackedRomPart09
import DirectedFlowCutGap.PackedRomPart10
import DirectedFlowCutGap.PackedRomPart11
import DirectedFlowCutGap.PackedRomPart12
import DirectedFlowCutGap.PackedRomPart13
import DirectedFlowCutGap.PackedRomPart14
import DirectedFlowCutGap.PackedRomPart15
import DirectedFlowCutGap.PackedRomPart16
import DirectedFlowCutGap.PackedRomPart17
import DirectedFlowCutGap.PackedRomPart18
import DirectedFlowCutGap.PackedRomPart19
import DirectedFlowCutGap.PackedRomPart20
import DirectedFlowCutGap.PackedRomPart21
import DirectedFlowCutGap.PackedRomPart22
import DirectedFlowCutGap.PackedRomPart23
import DirectedFlowCutGap.PackedRomPart24
import DirectedFlowCutGap.PackedRomPart25
import DirectedFlowCutGap.PackedRomPart26

namespace DirectedFlowCutGap.FullPackedRom

open LiteralRomSegments
open BinaryArithmetic (Bits)
open DispatchCore (Run)
open PhysicalCoverAccess (Read)

set_option maxRecDepth 32768
set_option maxHeartbeats 1500000

def allRows : Segments 0 13384 :=
  .cons packed0 (
  .cons packed64 (
  .cons packed128 (
  .cons packed192 (
  .cons packed256 (
  .cons packed320 (
  .cons packed384 (
  .cons packed448 (
  .cons packed512 (
  .cons packed576 (
  .cons packed640 (
  .cons packed704 (
  .cons packed768 (
  .cons packed832 (
  .cons packed896 (
  .cons packed960 (
  .cons packed1024 (
  .cons packed1088 (
  .cons packed1152 (
  .cons packed1216 (
  .cons packed1280 (
  .cons packed1344 (
  .cons packed1408 (
  .cons packed1472 (
  .cons packed1536 (
  .cons packed1600 (
  .cons packed1664 (
  .cons packed1728 (
  .cons packed1792 (
  .cons packed1856 (
  .cons packed1920 (
  .cons packed1984 (
  .cons packed2048 (
  .cons packed2112 (
  .cons packed2176 (
  .cons packed2240 (
  .cons packed2304 (
  .cons packed2368 (
  .cons packed2432 (
  .cons packed2496 (
  .cons packed2560 (
  .cons packed2624 (
  .cons packed2688 (
  .cons packed2752 (
  .cons packed2816 (
  .cons packed2880 (
  .cons packed2944 (
  .cons packed3008 (
  .cons packed3072 (
  .cons packed3136 (
  .cons packed3200 (
  .cons packed3264 (
  .cons packed3328 (
  .cons packed3392 (
  .cons packed3456 (
  .cons packed3520 (
  .cons packed3584 (
  .cons packed3648 (
  .cons packed3712 (
  .cons packed3776 (
  .cons packed3840 (
  .cons packed3904 (
  .cons packed3968 (
  .cons packed4032 (
  .cons packed4096 (
  .cons packed4160 (
  .cons packed4224 (
  .cons packed4288 (
  .cons packed4352 (
  .cons packed4416 (
  .cons packed4480 (
  .cons packed4544 (
  .cons packed4608 (
  .cons packed4672 (
  .cons packed4736 (
  .cons packed4800 (
  .cons packed4864 (
  .cons packed4928 (
  .cons packed4992 (
  .cons packed5056 (
  .cons packed5120 (
  .cons packed5184 (
  .cons packed5248 (
  .cons packed5312 (
  .cons packed5376 (
  .cons packed5440 (
  .cons packed5504 (
  .cons packed5568 (
  .cons packed5632 (
  .cons packed5696 (
  .cons packed5760 (
  .cons packed5824 (
  .cons packed5888 (
  .cons packed5952 (
  .cons packed6016 (
  .cons packed6080 (
  .cons packed6144 (
  .cons packed6208 (
  .cons packed6272 (
  .cons packed6336 (
  .cons packed6400 (
  .cons packed6464 (
  .cons packed6528 (
  .cons packed6592 (
  .cons packed6656 (
  .cons packed6720 (
  .cons packed6784 (
  .cons packed6848 (
  .cons packed6912 (
  .cons packed6976 (
  .cons packed7040 (
  .cons packed7104 (
  .cons packed7168 (
  .cons packed7232 (
  .cons packed7296 (
  .cons packed7360 (
  .cons packed7424 (
  .cons packed7488 (
  .cons packed7552 (
  .cons packed7616 (
  .cons packed7680 (
  .cons packed7744 (
  .cons packed7808 (
  .cons packed7872 (
  .cons packed7936 (
  .cons packed8000 (
  .cons packed8064 (
  .cons packed8128 (
  .cons packed8192 (
  .cons packed8256 (
  .cons packed8320 (
  .cons packed8384 (
  .cons packed8448 (
  .cons packed8512 (
  .cons packed8576 (
  .cons packed8640 (
  .cons packed8704 (
  .cons packed8768 (
  .cons packed8832 (
  .cons packed8896 (
  .cons packed8960 (
  .cons packed9024 (
  .cons packed9088 (
  .cons packed9152 (
  .cons packed9216 (
  .cons packed9280 (
  .cons packed9344 (
  .cons packed9408 (
  .cons packed9472 (
  .cons packed9536 (
  .cons packed9600 (
  .cons packed9664 (
  .cons packed9728 (
  .cons packed9792 (
  .cons packed9856 (
  .cons packed9920 (
  .cons packed9984 (
  .cons packed10048 (
  .cons packed10112 (
  .cons packed10176 (
  .cons packed10240 (
  .cons packed10304 (
  .cons packed10368 (
  .cons packed10432 (
  .cons packed10496 (
  .cons packed10560 (
  .cons packed10624 (
  .cons packed10688 (
  .cons packed10752 (
  .cons packed10816 (
  .cons packed10880 (
  .cons packed10944 (
  .cons packed11008 (
  .cons packed11072 (
  .cons packed11136 (
  .cons packed11200 (
  .cons packed11264 (
  .cons packed11328 (
  .cons packed11392 (
  .cons packed11456 (
  .cons packed11520 (
  .cons packed11584 (
  .cons packed11648 (
  .cons packed11712 (
  .cons packed11776 (
  .cons packed11840 (
  .cons packed11904 (
  .cons packed11968 (
  .cons packed12032 (
  .cons packed12096 (
  .cons packed12160 (
  .cons packed12224 (
  .cons packed12288 (
  .cons packed12352 (
  .cons packed12416 (
  .cons packed12480 (
  .cons packed12544 (
  .cons packed12608 (
  .cons packed12672 (
  .cons packed12736 (
  .cons packed12800 (
  .cons packed12864 (
  .cons packed12928 (
  .cons packed12992 (
  .cons packed13056 (
  .cons packed13120 (
  .cons packed13184 (
  .cons packed13248 (
  .cons packed13312 (
  .cons packed13376 (
  .nil))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))

theorem literal_size : bitCount allRows = 455179 := by decide

theorem compilerReserve : budget allRows = 1820943 := by decide

def source : Bits × Nat := emit allRows []

attribute [local irreducible] emit allRows CanonicalInstructionRom.source in
theorem source_spec : source = (CanonicalInstructionRom.source, 1820943) := by
  unfold source CanonicalInstructionRom.source
  rw [emit_spec, compilerReserve, reference_canonical]

def run (threshold fuel : Nat) (input : Bits) : Read (Run 13384) :=
  let generated := source
  let loaded := InstructionRom.read 13384 generated.1
  let dispatched := Read.bind loaded fun (table, _) =>
    let reached := CachedCopiedDispatch.run table threshold fuel (PhysicalSourceDispatch.parseLabel 48) input
    (some reached.1, reached.2)
  (dispatched.1, generated.2 + dispatched.2)

attribute [local irreducible] source CanonicalInstructionRom.source in
theorem run_value (threshold fuel : Nat) (input : Bits) :
    let prior := CanonicalInstructionRom.run threshold fuel input
    run threshold fuel input = (prior.1, 1820943 + prior.2) := by
  simp only [run, source_spec, CanonicalInstructionRom.run, CanonicalInstructionRom.load]

attribute [local irreducible] run CanonicalInstructionRom.run in
theorem run_polynomial {threshold : Nat} (positive : 0 < threshold) :
    ∃ p : Polynomial Nat, ∀ fuel input, (run threshold fuel input).2 ≤ p.eval fuel := by
  obtain ⟨p, paid⟩ := CanonicalInstructionRom.run_polynomial positive
  refine ⟨Polynomial.C 1820943 + p, fun fuel input => ?_⟩
  rw [run_value, Polynomial.eval_add, Polynomial.eval_C]
  exact Nat.add_le_add_left (paid fuel input) _

end DirectedFlowCutGap.FullPackedRom
