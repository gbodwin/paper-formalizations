import DirectedFlowCutGap.PairedFrameComposition
import DirectedFlowCutGap.SerializedOriginalOutput

/-! Replace the original graph solvers' final serializer with the addressed
frame machine. The prior solver charges and measured list-writing charges
remain explicit. This is a polynomial bound in the recorded-work model. -/
namespace DirectedFlowCutGap.PairedFrameOriginal
open BinaryArithmetic (Bits)
open ValidatedOriginalWires (vertexWithWrittenInstructionRom edgeWithWrittenInstructionRom)
open PhysicalIntegerRoundingCost (eval_mono)
open Polynomial

def vertex (k : ℕ) (source tape : Bits) :=
  PairedFrameComposition.vertex (vertexWithWrittenInstructionRom k source tape)

def edge (k : ℕ) (source tape : Bits) :=
  PairedFrameComposition.edge (edgeWithWrittenInstructionRom k source tape)

theorem paired : ∃ p : Polynomial ℕ, ∀ k (source tape : Bits),
    (vertex k source tape).1 = (SerializedOriginalOutput.vertex k source tape).1 ∧
    (edge k source tape).1 = (SerializedOriginalOutput.edge k source tape).1 ∧
    (vertex k source tape).2 + (edge k source tape).2 ≤ p.eval (source.length + k) := by
  obtain ⟨p,spec⟩ := PairedFrameComposition.both
  obtain ⟨v,vbound⟩ := ValidatedOriginalWires.vertexWithWrittenInstructionRom_polynomial
  obtain ⟨e,ebound⟩ := ValidatedOriginalWires.edgeWithWrittenInstructionRom_polynomial
  refine ⟨(v+p+C 4)+(e+p+C 4),fun k s t => ?_⟩
  obtain ⟨vout,vdim⟩ := SerializedOriginalOutput.vertex_before_output k s t
  obtain ⟨eout,edim⟩ := SerializedOriginalOutput.edge_before_output k s t
  obtain ⟨veq,vfee⟩ := (spec s.length).1 _ vdim
  obtain ⟨eeq,efee⟩ := (spec s.length).2 _ edim
  have wide := eval_mono p (Nat.le_add_right s.length k)
  refine ⟨veq.trans vout.symm,eeq.trans eout.symm,?_⟩
  simp only [eval_add,eval_C]
  exact Nat.add_le_add
    (vfee.trans (Nat.add_le_add_right (Nat.add_le_add (vbound k s t) wide) 4))
    (efee.trans (Nat.add_le_add_right (Nat.add_le_add (ebound k s t) wide) 4))

theorem decoded (k : ℕ) (source tape : Bits) :
    (vertex k source tape).1.bind MeasuredPairedOutputCodec.readVertex =
      (vertexWithWrittenInstructionRom k source tape).1 ∧
    (edge k source tape).1.bind MeasuredPairedOutputCodec.readEdge =
      (edgeWithWrittenInstructionRom k source tape).1 := by
  obtain ⟨_,spec⟩ := paired
  rw [(spec k source tape).1,(spec k source tape).2.1]
  exact ⟨SerializedOriginalOutput.vertex_value k source tape,SerializedOriginalOutput.edge_value k source tape⟩

end DirectedFlowCutGap.PairedFrameOriginal
