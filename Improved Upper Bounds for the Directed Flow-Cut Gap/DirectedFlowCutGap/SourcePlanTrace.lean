import DirectedFlowCutGap.PlanStateWire
import DirectedFlowCutGap.DirectPlanEntry
import DirectedFlowCutGap.PaidFramedEdgeCost
import DirectedFlowCutGap.PaidFramedVertexCost

/-! A polynomial bound on the reversible plan record in the original
input width for both graph models. The suffix may already hold other data. -/
namespace DirectedFlowCutGap.SourcePlanTrace
open BinaryArithmetic (Bits)
open PhysicalEdgeSolver (binaryLineInput)
open PhysicalIntegerRoundingCost (eval_mono)
open BinaryFractionalGuesses (Input)
open PlanStateWire (record recover)
open Polynomial

def pack {n : ℕ} (D : Input n) (rest : Bits) :=
  record (BinarySourceSerialization.run D).1 rest

theorem restored {n : ℕ} (D : Input n) (rest : Bits) :
    recover n (pack D rest) = some (DirectPlanVertex.prepare D,rest) :=
  (PlanStateWire.exact_plan D rest).1

def line {n : ℕ} (D : EncodedEdgeInput.Input n) :=
  binaryLineInput (EncodedEdgeInput.decodeInput D)

def vertex (s rest : Bits) : Option Bits :=
  (ChargedSourceAssembly.vertex s).1.map (fun ⟨_,D⟩ => pack D rest)

def edge (s rest : Bits) : Option Bits :=
  (ChargedSourceAssembly.edge s).1.map (fun ⟨_,D⟩ => pack (line D) rest)

def Length (m : ℕ) (rest : Bits) (result : Option Bits) : Prop :=
  ∀ bits, result = some bits → bits.length ≤ m+rest.length

private theorem size {n : ℕ} (D : Input n) (rest : Bits) {w : ℕ}
    (fit : (BinarySourceSerialization.run D).1.length ≤ w) :
    (pack D rest).length ≤ PlanStateWire.poly.eval w + rest.length :=
  (PlanStateWire.exact_plan D rest).2.trans (Nat.add_le_add_right (eval_mono _ fit) _)

theorem polynomial : ∃ p : Polynomial ℕ, ∀ s rest : Bits,
    Length (p.eval s.length) rest (vertex s rest) ∧
    Length (p.eval s.length) rest (edge s rest) := by
  obtain ⟨q,wire⟩ := PaidDirectEdgeWire.serialized_line_length
  let a := PlanStateWire.poly.comp PaidFramedVertexWire.serializedLengthBound
  let b := PlanStateWire.poly.comp q
  refine ⟨a+b,fun s rest => ?_⟩
  rw [eval_add]
  constructor
  · intro bits h
    obtain ⟨⟨n,D⟩,ok,rfl⟩ := Option.map_eq_some_iff.mp h
    have parsed : (PhysicalSourceInputJoin.vertex s).1 = some ⟨n,D⟩ := by
      rwa [PhysicalSourceInputJoin.vertex_value,← ChargedSourceAssembly.vertex_value]
    have fit := PaidFramedVertexWire.serialized_length_le parsed
    rw [← BinarySourceSerialization.run_value] at fit
    have bill := size D rest fit
    unfold a
    simp only [eval_comp]
    exact bill.trans (Nat.add_le_add_right (Nat.le_add_right _ _) _)
  · intro bits h
    obtain ⟨⟨n,D⟩,ok,rfl⟩ := Option.map_eq_some_iff.mp h
    have parsed : (PhysicalSourceInputJoin.edge s).1 = some ⟨n,D⟩ := by
      rwa [PhysicalSourceInputJoin.edge_value,← ChargedSourceAssembly.edge_value]
    have fit : (BinarySourceSerialization.run (line D)).1.length ≤ q.eval s.length := by
      simpa only [line,PhysicalAmplifiedBinaryEdge.line_value,PhysicalBinaryEdgeWire.decode_value]
        using wire parsed
    have bill := size (line D) rest fit
    unfold b
    simp only [eval_comp]
    exact bill.trans (Nat.add_le_add_right (Nat.le_add_left _ _) _)

end DirectedFlowCutGap.SourcePlanTrace
