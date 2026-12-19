import DirectedFlowCutGap.SourcePlanTrace

/-! Put the random tape immediately after the dispatcher record. Decode
the plan and supply exactly the remaining suffix to the rounding modes. -/
namespace DirectedFlowCutGap.RecordedPlanFrames
open BinaryArithmetic (Bits value)
open SourcePlanTrace (pack restored line)
open PlanStateWire (recover)

def vertex (s k : Bits) (data : Option Bits) : Option Bits := do
  let ⟨n,D⟩ ← (ChargedSourceAssembly.vertex s).1
  let bytes ← data
  let (p,tape) ← recover n bytes
  DirectPlanVertex.frame (value k) D p tape

theorem vertex_exact (s k t : Bits) :
    vertex s k (SourcePlanTrace.vertex s t) = (CompactBinarySolver.vertex s k t).1 := by
  rw [← DirectPlanEntry.vertex_eq]
  unfold vertex SourcePlanTrace.vertex DirectPlanEntry.vertex
  cases (ChargedSourceAssembly.vertex s).1 with
  | none => rfl
  | some input =>
    obtain ⟨n,D⟩ := input
    have out : recover n (pack D t) =
        some (DirectPlanVertex.prepare D,t) := restored D t
    simp only [Option.bind_eq_bind,Option.bind_some,Option.map_some,out]

def edge (s k : Bits) (data : Option Bits) : Option Bits := do
  let ⟨n,D⟩ ← (ChargedSourceAssembly.edge s).1
  let bytes ← data
  let (p,tape) ← recover (EncodedEdgeLineInput.lineSize n) bytes
  DirectPlanEdge.frame (value k) (EncodedEdgeInput.decodeInput D) p tape

theorem edge_exact (s k t : Bits) :
    edge s k (SourcePlanTrace.edge s t) = (CompactBinarySolver.edge s k t).1 := by
  rw [← DirectPlanEntry.edge_eq]
  unfold edge SourcePlanTrace.edge DirectPlanEntry.edge
  cases (ChargedSourceAssembly.edge s).1 with
  | none => rfl
  | some input =>
    obtain ⟨n,D⟩ := input
    have out : recover (EncodedEdgeLineInput.lineSize n) (pack (line D) t) =
        some (DirectPlanEdge.prepare (EncodedEdgeInput.decodeInput D),t) := restored (line D) t
    simp only [Option.bind_eq_bind,Option.bind_some,Option.map_some,out]

theorem both : ∃ p : Polynomial ℕ, ∀ s k t : Bits,
    SourcePlanTrace.Length (p.eval s.length) t (SourcePlanTrace.vertex s t) ∧
    SourcePlanTrace.Length (p.eval s.length) t (SourcePlanTrace.edge s t) ∧
    vertex s k (SourcePlanTrace.vertex s t) = (CompactBinarySolver.vertex s k t).1 ∧
    edge s k (SourcePlanTrace.edge s t) = (CompactBinarySolver.edge s k t).1 := by
  obtain ⟨p,fit⟩ := SourcePlanTrace.polynomial
  exact ⟨p, fun s k t => ⟨(fit s t).1,(fit s t).2,vertex_exact s k t,edge_exact s k t⟩⟩

end DirectedFlowCutGap.RecordedPlanFrames
