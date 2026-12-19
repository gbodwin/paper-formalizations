import DirectedFlowCutGap.CompactTypedFrame
import DirectedFlowCutGap.FetchPaidFrame

/-! The packed driver with the full table reservation and the compact
addressed output heap. The result law concerns the returned bits. -/
namespace DirectedFlowCutGap.CompactPaidFrame
open BinaryArithmetic (Bits)
open AddressedFractionalWires (VertexOutput EdgeOutput)
open ValidatedOriginalWires
open PairedFrameComposition (finish finish_spec)
open PhysicalIntegerRoundingCost (eval_mono)
open Polynomial

def emitV (r : VertexOutput) := CompactTypedFrame.vertex r.2.1 r.2.2
def emitE (r : EdgeOutput) := CompactTypedFrame.edge r.2.1 r.2.2

def vertex (κ : ℕ) (source tape : Bits) :=
  finish emitV (vertexWithVerifiedRom _ _ ReservedFetchTable.driver κ source tape)

def edge (κ : ℕ) (source tape : Bits) :=
  finish emitE (edgeWithVerifiedRom _ _ ReservedFetchTable.driver κ source tape)

attribute [local irreducible] finish vertexWithVerifiedRom edgeWithVerifiedRom
  ReservedFetchTable.run ReservedFetchTable.reserve MeasuredPairedOutputCodec.vertex
  MeasuredPairedOutputCodec.edge in
theorem paired : ∃ p : Polynomial ℕ, ∀ κ (source tape : Bits),
    (vertex κ source tape).1 = (FetchPaidFrame.vertex κ source tape).1 ∧
    (edge κ source tape).1 = (FetchPaidFrame.edge κ source tape).1 ∧
    (vertex κ source tape).2 + (edge κ source tape).2 ≤ p.eval (source.length + κ) := by
  obtain ⟨p,spec⟩ := CompactTypedFrame.both
  obtain ⟨q,old⟩ := TypedFrameWrite.both
  obtain ⟨v,vbound⟩ := vertexWithVerifiedRom_polynomial _ _ ReservedFetchTable.driver
  obtain ⟨e,ebound⟩ := edgeWithVerifiedRom_polynomial _ _ ReservedFetchTable.driver
  refine ⟨(v+p+C 4)+(e+p+C 4),fun k s t => ?_⟩
  obtain ⟨_,vdim⟩ := SerializedOriginalOutput.vertex_before_output k s t
  obtain ⟨_,edim⟩ := SerializedOriginalOutput.edge_before_output k s t
  let a := vertexWithVerifiedRom _ _ ReservedFetchTable.driver k s t
  let b := edgeWithVerifiedRom _ _ ReservedFetchTable.driver k s t
  have vf (r : VertexOutput) (h : a.1 = some r) : r.1 ≤ s.length :=
    vdim r ((vertexWithVerifiedRom_value _ _ ReservedFetchTable.driver k s t).symm.trans h)
  have ef (r : EdgeOutput) (h : b.1 = some r) : r.1 ≤ s.length :=
    edim r ((edgeWithVerifiedRom_value _ _ ReservedFetchTable.driver k s t).symm.trans h)
  obtain ⟨veq,vfee⟩ := finish_spec (p:=p) Sigma.fst emitV MeasuredPairedOutputCodec.vertex
    (fun r => (spec r.1 r.2.2).1 r.2.1) a s.length vf
  obtain ⟨eeq,efee⟩ := finish_spec (p:=p) Sigma.fst emitE MeasuredPairedOutputCodec.edge
    (fun r => (spec r.1 r.2.2).2 r.2.1) b s.length ef
  have ov := finish_spec (p:=q) Sigma.fst TypedFrameOriginal.emitV MeasuredPairedOutputCodec.vertex
    (fun r => (old r.1 r.2.2).1 r.2.1) a s.length vf
  have oe := finish_spec (p:=q) Sigma.fst TypedFrameOriginal.emitE MeasuredPairedOutputCodec.edge
    (fun r => (old r.1 r.2.2).2 r.2.1) b s.length ef
  have wide := eval_mono p (Nat.le_add_right s.length k)
  refine ⟨veq.trans ov.1.symm,eeq.trans oe.1.symm,?_⟩
  simp only [eval_add,eval_C]
  exact Nat.add_le_add
    (vfee.trans (Nat.add_le_add_right (Nat.add_le_add (vbound k s t) wide) 4))
    (efee.trans (Nat.add_le_add_right (Nat.add_le_add (ebound k s t) wide) 4))

theorem outcomes (κ : ℕ) (source tape : Bits) :
    (vertex κ source tape).1.bind MeasuredPairedOutputCodec.readVertex =
      (AddressedPairedVertex.run κ source tape).1 ∧
    (edge κ source tape).1.bind MeasuredPairedOutputCodec.readEdge =
      (AddressedPairedEdge.run κ source tape).1 := by
  obtain ⟨_,h⟩ := paired
  rw [(h κ source tape).1,(h κ source tape).2.1]
  exact FetchPaidFrame.outcomes κ source tape

end DirectedFlowCutGap.CompactPaidFrame
