import DirectedFlowCutGap.TypedFrameWrite
import DirectedFlowCutGap.PairedFrameOriginal

/-! The typed-to-bits charge is included on both original solver branches.
This statement concerns the recorded work, with typed inputs to the writer.
The decoder in the round-trip theorem is a specification. -/
namespace DirectedFlowCutGap.TypedFrameOriginal
open BinaryArithmetic (Bits)
open AddressedFractionalWires (VertexOutput EdgeOutput)
open ValidatedOriginalWires (vertexWithWrittenInstructionRom edgeWithWrittenInstructionRom)
open PairedFrameComposition (finish finish_spec)
open PhysicalIntegerRoundingCost (eval_mono)
open Polynomial

def emitV (r : VertexOutput) := TypedFrameWrite.vertex r.2.1 r.2.2
def emitE (r : EdgeOutput) := TypedFrameWrite.edge r.2.1 r.2.2

def vertex (k : ℕ) (source tape : Bits) :=
  finish emitV (vertexWithWrittenInstructionRom k source tape)

def edge (k : ℕ) (source tape : Bits) :=
  finish emitE (edgeWithWrittenInstructionRom k source tape)

attribute [local irreducible] finish vertexWithWrittenInstructionRom
  edgeWithWrittenInstructionRom MeasuredPairedOutputCodec.vertex MeasuredPairedOutputCodec.edge in
theorem paired : ∃ p : Polynomial ℕ, ∀ k (source tape : Bits),
    (vertex k source tape).1 = (SerializedOriginalOutput.vertex k source tape).1 ∧
    (edge k source tape).1 = (SerializedOriginalOutput.edge k source tape).1 ∧
    (vertex k source tape).2 + (edge k source tape).2 ≤ p.eval (source.length + k) := by
  obtain ⟨p,spec⟩ := TypedFrameWrite.both
  obtain ⟨v,vbound⟩ := ValidatedOriginalWires.vertexWithWrittenInstructionRom_polynomial
  obtain ⟨e,ebound⟩ := ValidatedOriginalWires.edgeWithWrittenInstructionRom_polynomial
  refine ⟨(v+p+C 4)+(e+p+C 4),fun k s t => ?_⟩
  obtain ⟨vout,vdim⟩ := SerializedOriginalOutput.vertex_before_output k s t
  obtain ⟨eout,edim⟩ := SerializedOriginalOutput.edge_before_output k s t
  obtain ⟨veq,vfee⟩ := finish_spec (p:=p) Sigma.fst emitV MeasuredPairedOutputCodec.vertex
    (fun r => (spec r.1 r.2.2).1 r.2.1) _ s.length vdim
  obtain ⟨eeq,efee⟩ := finish_spec (p:=p) Sigma.fst emitE MeasuredPairedOutputCodec.edge
    (fun r => (spec r.1 r.2.2).2 r.2.1) _ s.length edim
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

end DirectedFlowCutGap.TypedFrameOriginal
