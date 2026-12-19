import DirectedFlowCutGap.ReservedFetchTable
import DirectedFlowCutGap.TypedFrameLaw

/-! Include a fixed fetch-table preparation reservation inside the paired
solvers' fractional stage, preserving the literal packed outcome. -/
namespace DirectedFlowCutGap.FetchPaidFrame
open BinaryArithmetic (Bits)
open PhysicalCoverAccess (Read)
open TypedFrameOriginal (emitV emitE)
open PairedFrameComposition (finish)
open ValidatedOriginalWires
open Polynomial

def vertex (κ : ℕ) (source tape : Bits) :=
  finish emitV (vertexWithVerifiedRom _ _ ReservedFetchTable.driver κ source tape)

def edge (κ : ℕ) (source tape : Bits) :=
  finish emitE (edgeWithVerifiedRom _ _ ReservedFetchTable.driver κ source tape)

private theorem inheritFrame {A : Type} (emit : A → Read Bits) (a b : Read A)
    (same : a.1 = b.1) :
    (finish emit a).1 = (finish emit b).1 ∧
    (finish emit a).2 ≤ (finish emit b).2 + a.2 := by
  cases val : b.1 <;> simp only [finish,same,val,true_and] <;> omega

private theorem total {a b x y u v p q r : ℕ}
    (h : a ≤ x+u) (k : b ≤ y+v) (w : x+y ≤ p) (l : u ≤ q) (m : v ≤ r) :
    a+b ≤ p+q+r := by omega

attribute [local irreducible] finish vertexWithVerifiedRom edgeWithVerifiedRom
  ReservedFetchTable.run ReservedFetchTable.reserve PaidIndexedPackedRom.run in
theorem paired : ∃ p : Polynomial ℕ, ∀ κ (source tape : Bits),
    (vertex κ source tape).1 = (TypedFramePacked.vertex κ source tape).1 ∧
    (edge κ source tape).1 = (TypedFramePacked.edge κ source tape).1 ∧
    (vertex κ source tape).2 + (edge κ source tape).2 ≤ p.eval (source.length + κ) := by
  obtain ⟨p,fee⟩ := TypedFramePacked.paired
  obtain ⟨q,v⟩ := vertexWithVerifiedRom_polynomial _ _ ReservedFetchTable.driver
  obtain ⟨r,e⟩ := edgeWithVerifiedRom_polynomial _ _ ReservedFetchTable.driver
  refine ⟨p+q+r,fun κ source tape => ?_⟩
  have hv := inheritFrame emitV _ _
    ((vertexWithVerifiedRom_value _ _ ReservedFetchTable.driver κ source tape).trans
      (vertexWithVerifiedRom_value _ _ PaidIndexedPackedRom.driverSpec κ source tape).symm)
  have he := inheritFrame emitE _ _
    ((edgeWithVerifiedRom_value _ _ ReservedFetchTable.driver κ source tape).trans
      (edgeWithVerifiedRom_value _ _ PaidIndexedPackedRom.driverSpec κ source tape).symm)
  rw [eval_add,eval_add]
  exact ⟨hv.1,he.1,total hv.2 he.2 (fee κ source tape).2.2 (v κ source tape) (e κ source tape)⟩

theorem outcomes (κ : ℕ) (source tape : Bits) :
    (vertex κ source tape).1.bind MeasuredPairedOutputCodec.readVertex =
      (AddressedPairedVertex.run κ source tape).1 ∧
    (edge κ source tape).1.bind MeasuredPairedOutputCodec.readEdge =
      (AddressedPairedEdge.run κ source tape).1 := by
  obtain ⟨_,h⟩ := paired
  rw [(h κ source tape).1,(h κ source tape).2.1]
  exact ⟨TypedFrameLaw.Vertex.value κ source tape,TypedFrameLaw.Edge.value κ source tape⟩

end DirectedFlowCutGap.FetchPaidFrame
