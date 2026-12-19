import DirectedFlowCutGap.CompactPrefixSuccess

/-! Every supported frame has the promised interpretation, including
on infeasible inputs. The output carries no unused random bits. -/
namespace DirectedFlowCutGap.CompactPrefixValid
open BinaryArithmetic (Bits value)
open CompactPrefixLoop (vertex edge)
open CompactPrefixFrames (encodeV encodeE)
open CompactFreshBits (Report)
open CompactFairWord (coin)

theorem paired (s k : Bits) :
    (∀ {n : ℕ} (D : BinaryFractionalGuesses.Input n), EncodedVertexInput.parse s = some ⟨n,D⟩ →
      ∀ r ∈ (vertex coin s k).support, ∃ f a, r.frame = some f ∧
        MeasuredPairedOutputCodec.readVertex f = some ⟨n,a,[]⟩ ∧
        EncodedVertexSolver.Valid (BinaryFractionalGuesses.decodeInput D) a) ∧
    (∀ {n : ℕ} (D : EncodedEdgeInput.Input n), EncodedEdgeInput.parse s = some ⟨n,D⟩ →
      ∀ r ∈ (edge coin s k).support, ∃ f a, r.frame = some f ∧
        MeasuredPairedOutputCodec.readEdge f = some ⟨n,a,[]⟩ ∧
        EncodedEdgeSolver.Valid (EncodedEdgeInput.decodeInput D) a) := by
  constructor
  · intro n D parsed r mem
    have h : r.frame ∈ ((vertex coin s k).map Report.frame).support :=
      by rw [PMF.mem_support_map_iff]; exact ⟨r,mem,rfl⟩
    rw [CompactPrefixFrames.vertex_law s k D parsed,PMF.mem_support_map_iff] at h
    obtain ⟨a,ha,eq⟩ := h
    exact ⟨encodeV a [],a,eq.symm,MeasuredPairedOutputCodec.vertex_spec _,
      PhysicalPairedVertex.support_valid (value k) D ha⟩
  · intro n D parsed r mem
    have h : r.frame ∈ ((edge coin s k).map Report.frame).support :=
      by rw [PMF.mem_support_map_iff]; exact ⟨r,mem,rfl⟩
    rw [CompactPrefixFrames.edge_law s k D parsed,PMF.mem_support_map_iff] at h
    obtain ⟨a,ha,eq⟩ := h
    exact ⟨encodeE a [],a,eq.symm,MeasuredPairedOutputCodec.edge_spec _,
      PhysicalPairedEdge.support_valid (value k) (EncodedEdgeInput.decodeInput D) ha⟩

end DirectedFlowCutGap.CompactPrefixValid
