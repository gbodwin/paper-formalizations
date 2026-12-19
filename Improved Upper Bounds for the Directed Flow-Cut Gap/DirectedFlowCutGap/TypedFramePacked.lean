import DirectedFlowCutGap.TypedFrameOriginal
import DirectedFlowCutGap.PaidIndexedPackedRom

/-! Use the literal instruction ROM with indexed dispatch in the
fractional phase, and the guarded addressed writer for both results. -/
namespace DirectedFlowCutGap.TypedFramePacked
open PhysicalCoverAccess (Read)
open BinaryArithmetic (Bits)
open TypedFrameOriginal (emitV emitE)
open PairedFrameComposition (finish)
open ValidatedOriginalWires
open Polynomial

private theorem replacePrior {A : Type} (emit : A → Read Bits) (a b : Read A)
    (same : a.1 = b.1) :
    (finish emit a).1 = (finish emit b).1 ∧
    (finish emit a).2 + b.2 = (finish emit b).2 + a.2 := by
  cases val : b.1 <;> simp only [finish,same,val,true_and] <;> omega

def vertex (κ : ℕ) (source tape : Bits) : Read Bits :=
  finish emitV (vertexWithVerifiedRom PaidIndexedPackedRom.run 1820943
    PaidIndexedPackedRom.driverSpec κ source tape)

def edge (κ : ℕ) (source tape : Bits) : Read Bits :=
  finish emitE (edgeWithVerifiedRom PaidIndexedPackedRom.run 1820943
    PaidIndexedPackedRom.driverSpec κ source tape)

private theorem total {a b x y u v s t p q r : ℕ}
    (h : a+s = x+u) (k : b+t = y+v) (w : x+y ≤ p) (l : u ≤ q) (m : v ≤ r) :
    a+b ≤ p+q+r := by omega

attribute [local irreducible] finish vertexWithVerifiedRom edgeWithVerifiedRom
  vertexWithWrittenInstructionRom edgeWithWrittenInstructionRom in
theorem paired : ∃ p : Polynomial ℕ, ∀ κ (source tape : Bits),
    (vertex κ source tape).1 = (TypedFrameOriginal.vertex κ source tape).1 ∧
    (edge κ source tape).1 = (TypedFrameOriginal.edge κ source tape).1 ∧
    (vertex κ source tape).2 + (edge κ source tape).2 ≤ p.eval (source.length + κ) := by
  obtain ⟨p,fee⟩ := TypedFrameOriginal.paired
  obtain ⟨q,v⟩ := vertexWithVerifiedRom_polynomial _ _ PaidIndexedPackedRom.driverSpec
  obtain ⟨r,e⟩ := edgeWithVerifiedRom_polynomial _ _ PaidIndexedPackedRom.driverSpec
  refine ⟨p+q+r,fun κ source tape => ?_⟩
  have hv := replacePrior emitV _ _ (vertexWithVerifiedRom_value _ _ PaidIndexedPackedRom.driverSpec κ source tape)
  have he := replacePrior emitE _ _ (edgeWithVerifiedRom_value _ _ PaidIndexedPackedRom.driverSpec κ source tape)
  rw [eval_add,eval_add]
  exact ⟨hv.1,he.1,total hv.2 he.2 (fee κ source tape).2.2 (v κ source tape) (e κ source tape)⟩

theorem decoded (κ : ℕ) (source tape : Bits) :
    (vertex κ source tape).1.bind MeasuredPairedOutputCodec.readVertex =
      (vertexWithWrittenInstructionRom κ source tape).1 ∧
    (edge κ source tape).1.bind MeasuredPairedOutputCodec.readEdge =
      (edgeWithWrittenInstructionRom κ source tape).1 := by
  obtain ⟨_,h⟩ := paired
  rw [(h κ source tape).1,(h κ source tape).2.1]
  exact TypedFrameOriginal.decoded κ source tape

end DirectedFlowCutGap.TypedFramePacked
