import DirectedFlowCutGap.CompactUniformTape

/-! Exact bytes for every output, including the unused part of the
random tape. In particular no trailing garbage or alternative spelling
of a decodable result is allowed. -/
namespace DirectedFlowCutGap.CompactCanonicalOutput
open BinaryArithmetic (Bits)
open AddressedFractionalWires (VertexOutput EdgeOutput)
open PhysicalCoverAccess (Read)
open PairedFrameComposition (finish)
open PairedFrameCodec (limit)
open MeasuredPairedOutputCodec (vertexFields edgeFields readVertex readEdge)
open CompactPaidFrame (vertex edge emitV emitE)

private theorem canonical {A : Type} (code : A → Bits × ℕ) (read : Bits → Option A)
    (roundtrip : ∀ a, read (code a).1 = some a)
    (emit : A → Read Bits) (encode : ∀ a, (emit a).1 = some (code a).1)
    (prior : Read A) (out : Option A)
    (obs : (finish emit prior).1.bind read = out) :
    (finish emit prior).1 = out.map (fun a => (code a).1) := by
  rw [← obs]
  cases h : prior.1 with
  | none => simp only [finish,h,Option.bind_none,Option.map_none]
  | some a => simp only [finish,h,encode,Option.bind_some,roundtrip,Option.map_some]

attribute [local irreducible] finish MeasuredPairedOutputCodec.vertex MeasuredPairedOutputCodec.edge in
theorem exact_bytes (κ : ℕ) (s t : Bits) :
    (vertex κ s t).1 = (AddressedPairedVertex.run κ s t).1.map
      (fun a => (MeasuredPairedOutputCodec.vertex a).1) ∧
    (edge κ s t).1 = (AddressedPairedEdge.run κ s t).1.map
      (fun a => (MeasuredPairedOutputCodec.edge a).1) := by
  obtain ⟨_,h⟩ := CompactTypedFrame.both
  obtain ⟨v,e⟩ := CompactPaidFrame.outcomes κ s t
  unfold vertex at v ⊢
  unfold edge at e ⊢
  exact ⟨canonical _ readVertex MeasuredPairedOutputCodec.vertex_spec emitV
      (fun a => ((h a.1 a.2.2).1 a.2.1).1) _ _ v,
    canonical _ readEdge MeasuredPairedOutputCodec.edge_spec emitE
      (fun a => ((h a.1 a.2.2).2 a.2.1).1) _ _ e⟩

def Fits (o : Option Bits) (b : ℕ) : Prop := ∀ a, o = some a → a.length ≤ b

private theorem shorten {n used : ℕ} (t : Bits) (f : MeasuredPairedOutputCodec.Fields)
    (h : (PairedFrameCodec.inputBits n f).length ≤ limit n) :
    (PairedFrameMachine.frame n.bits f.tag f.rows ++ t.drop used).length ≤ limit n + t.length := by
  rw [List.length_append,List.length_drop]
  exact Nat.add_le_add ((PairedFrameStream.shorter _ _ _).trans h) (Nat.sub_le ..)

theorem vertex_length {n : ℕ} (κ : ℕ) (D : BinaryFractionalGuesses.Input n) (s t : Bits)
    (ok : EncodedVertexInput.parse s = some ⟨n,D⟩)
    (enough : PhysicalPairedVertex.tapeBudget κ D ≤ t.length) :
    Fits (vertex κ s t).1 (limit n + t.length) := by
  obtain ⟨a,u,ran,_,_⟩ := AddressedPairedVertex.complete κ D s t ok enough
  intro frame eq
  rw [(exact_bytes κ s t).1,ran,Option.map_some,Option.some.injEq] at eq
  rw [← eq,MeasuredPairedOutputCodec.vertex_fields]
  exact shorten (used:=u) t (vertexFields a) (PairedFrameCodec.vertex_bound a)

theorem edge_length {n : ℕ} (κ : ℕ) (D : EncodedEdgeInput.Input n) (s t : Bits)
    (ok : EncodedEdgeInput.parse s = some ⟨n,D⟩)
    (enough : PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D) ≤ t.length) :
    Fits (edge κ s t).1 (limit n + t.length) := by
  obtain ⟨a,u,ran,_,_⟩ := AddressedPairedEdge.complete κ D s t ok enough
  intro frame eq
  rw [(exact_bytes κ s t).2,ran,Option.map_some,Option.some.injEq] at eq
  rw [← eq,MeasuredPairedOutputCodec.edge_fields]
  exact shorten (used:=u) t (edgeFields a) (PairedFrameCodec.edge_bound a)

end DirectedFlowCutGap.CompactCanonicalOutput
