import DirectedFlowCutGap.AddressedFractionalEntry
import DirectedFlowCutGap.AddressedOriginalWireCost

/-! Both original entries use the addressed fractional dispatch and pass its
decoded plan to the existing paid rounding. The observable output and tape
stay the same. The accounting uses the cost of the addressed preparation. -/
namespace DirectedFlowCutGap.AddressedFractionalWires

open BinaryArithmetic EncodedEdgeLineInput Polynomial
open PhysicalCoverAccess (Read)
open PhysicalIntegerRoundingCost (eval_mono)
open PhysicalAmplifiedVertexSolver (Result)
open PhysicalAmplifiedEdgeSolver (EdgeResult)
open PhysicalEdgeSolver (binaryLineInput)
open AddressedFractionalEntry (vertexSpec edgeSpec)

abbrev VertexOutput := Σ n, EncodedVertexSolver.Output n × Bits
abbrev EdgeOutput := Σ n, EncodedEdgeSolver.Output n × Bits

def observeVertex (r : Σ n, Result n) : VertexOutput := ⟨r.1,r.2.observe⟩
def observeEdge (r : Σ n, EdgeResult n) : EdgeOutput := ⟨r.1,r.2.observe⟩

private def vertexFinish (κ : ℕ) (mode : ChargedVertexModes.Mode) (tape : Bits)
    (prepared : Σ n, AddressedFractionalEntry.VertexData n) : Read VertexOutput :=
  let ran := PaidFramedVertexWire.continueWithPlan κ mode prepared.2.1 prepared.2.2 tape
  (ran.1.map (fun result => ⟨prepared.1,result.observe⟩),ran.2)

def vertex (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) : Read VertexOutput :=
  AddressedFractionalEntry.vertex source >>= vertexFinish κ mode tape

private def edgeFinish (κ : ℕ) (mode : ChargedVertexModes.Mode) (tape : Bits)
    (prepared : Σ n, AddressedFractionalEntry.EdgeData n) : Read EdgeOutput :=
  let ran := PaidDirectEdgeWire.continueWithPlan κ prepared.2.1 mode prepared.2.2.1 prepared.2.2.2 tape
  (ran.1.map (fun result => ⟨prepared.1,result.observe⟩),ran.2)

def edge (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) : Read EdgeOutput :=
  AddressedFractionalEntry.edge source >>= edgeFinish κ mode tape

private theorem replace_phase {I J A B : Type} (parsed : Read I) (prepared : Read J)
    (prepare : I → J) (staged : prepared.1 = parsed.1.map prepare)
    (old : I → Read A) (new : J → Read B) (observe : A → B)
    (same : ∀ x, (new (prepare x)).1 = (old x).1.map observe ∧ (new (prepare x)).2 ≤ (old x).2) :
    (prepared >>= new).1 = (parsed >>= old).1.map observe ∧
      (prepared >>= new).2 ≤ prepared.2+(parsed >>= old).2 := by
  change (Read.bind prepared new).1 = (Read.bind parsed old).1.map observe ∧
    (Read.bind prepared new).2 ≤ prepared.2+(Read.bind parsed old).2
  cases found : parsed.1 with
  | none =>
    simp only [Read.bind,found,staged,Option.map_none]
    exact ⟨True.intro,Nat.le_add_right _ _⟩
  | some input =>
    simp only [Read.bind,found,staged,Option.map_some]
    exact ⟨(same input).1,Nat.add_le_add_left ((same input).2.trans (Nat.le_add_left _ _)) _⟩

attribute [local irreducible] PaidFramedVertexWire.run PaidDirectEdgeWire.runOn
  PaidFramedVertexWire.continueWithPlan PaidDirectEdgeWire.continueWithPlan

set_option maxHeartbeats 850000 in
theorem vertex_comparison (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (vertex κ mode source tape).1 = (AddressedOriginalWires.vertex κ mode source tape).1.map observeVertex ∧
      (vertex κ mode source tape).2 ≤ (AddressedFractionalEntry.vertex source).2+
        (AddressedOriginalWires.vertex κ mode source tape).2 := by
  have staged : (AddressedFractionalEntry.vertex source).1 =
      (AddressedCachedSourceInput.vertex source).1.map vertexSpec := by
    rw [AddressedCachedSourceInput.vertex_value,AddressedFractionalEntry.vertex_value]
  unfold vertex AddressedOriginalWires.vertex
  refine replace_phase _ _ vertexSpec staged _ _ observeVertex ?_
  intro x
  let old := PaidFramedVertexWire.run κ mode x.2 tape
  let new := PaidFramedVertexWire.continueWithPlan κ mode x.2 (vertexSpec x).2.2 tape
  have same := PaidFramedVertexWire.continueWithPlan_comparison κ mode x.2 tape
  change new.1.map Result.observe = old.1.map Result.observe ∧ new.2 ≤ old.2 at same
  constructor
  · have lifted := congrArg (Option.map (fun v : EncodedVertexSolver.Output x.1 × Bits => (⟨x.1,v⟩ : VertexOutput))) same.1
    simpa only [vertexFinish,vertexSpec,observeVertex,Option.map_map,Function.comp_def,new,old] using lifted
  · exact same.2.trans (Nat.le_add_right _ 8)

set_option maxHeartbeats 1000000 in
theorem edge_comparison (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits) :
    (edge κ mode source tape).1 = (AddressedOriginalWires.edge κ mode source tape).1.map observeEdge ∧
      (edge κ mode source tape).2 ≤ (AddressedFractionalEntry.edge source).2+
        (AddressedOriginalWires.edge κ mode source tape).2 := by
  have staged : (AddressedFractionalEntry.edge source).1 =
      (AddressedCachedSourceInput.edge source).1.map edgeSpec := by
    rw [AddressedCachedSourceInput.edge_value,AddressedFractionalEntry.edge_value]
  unfold edge AddressedOriginalWires.edge
  refine replace_phase _ _ edgeSpec staged _ _ observeEdge ?_
  intro x
  let raw := PhysicalBinaryEdgeWire.decodeWithCost x.2
  let prices := EncodedEdgeInput.decodeInput x.2
  have decoded : raw.1 = prices := PhysicalBinaryEdgeWire.decode_value x.2
  have line : (PhysicalAmplifiedBinaryEdge.lineWithCost prices).1 = binaryLineInput prices :=
    PhysicalAmplifiedBinaryEdge.line_value prices
  let old := PaidDirectEdgeWire.run κ prices mode tape
  let new := PaidDirectEdgeWire.continueWithPlan κ prices mode (binaryLineInput prices) (edgeSpec x).2.2.2 tape
  have same := PaidDirectEdgeWire.continueWithPlan_comparison κ prices mode tape
  simp only [line] at same
  change new.1.map EdgeResult.observe = old.1.map EdgeResult.observe ∧ new.2 ≤ old.2 at same
  constructor
  · have lifted := congrArg (Option.map (fun v : EncodedEdgeSolver.Output x.1 × Bits => (⟨x.1,v⟩ : EdgeOutput))) same.1
    simp only [edgeFinish,edgeSpec,PaidDirectEdgeWire.runOn_reference,observeEdge,
      Option.map_map,Function.comp_def]
    change new.1.map (fun r => (⟨x.1,r.observe⟩ : EdgeOutput)) =
      (PaidDirectEdgeWire.run κ raw.1 mode tape).1.map (fun r => (⟨x.1,r.observe⟩ : EdgeOutput))
    rw [decoded]
    simpa only [old,Option.map_map,Function.comp_def] using lifted
  · simp only [edgeFinish,edgeSpec,PaidDirectEdgeWire.runOn_reference]
    change new.2 ≤ raw.2+(PaidDirectEdgeWire.run κ raw.1 mode tape).2+8
    rw [decoded]
    exact (same.2.trans (Nat.le_add_left _ _)).trans (Nat.le_add_right _ 8)

theorem vertex_polynomial : ∃ p : Polynomial ℕ, ∀ (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits),
    (vertex κ mode source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨first,prepared⟩ := AddressedFractionalEntry.vertex_polynomial
  obtain ⟨second,solved⟩ := AddressedOriginalWireCost.vertex_polynomial
  refine ⟨first+second,fun κ mode source tape => ?_⟩
  rw [eval_add]
  exact (vertex_comparison κ mode source tape).2.trans
    (Nat.add_le_add ((prepared source).trans (eval_mono first (Nat.le_add_right ..))) (solved κ mode source tape))

theorem edge_polynomial : ∃ p : Polynomial ℕ, ∀ (κ : ℕ) (mode : ChargedVertexModes.Mode) (source tape : Bits),
    (edge κ mode source tape).2 ≤ p.eval (source.length+κ) := by
  obtain ⟨first,prepared⟩ := AddressedFractionalEntry.edge_polynomial
  obtain ⟨second,solved⟩ := AddressedOriginalWireCost.edge_polynomial
  refine ⟨first+second,fun κ mode source tape => ?_⟩
  rw [eval_add]
  exact (edge_comparison κ mode source tape).2.trans
    (Nat.add_le_add ((prepared source).trans (eval_mono first (Nat.le_add_right ..))) (solved κ mode source tape))

theorem vertex_complete {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : BinaryFractionalGuesses.Input n)
    (source tape : Bits) (parsed : EncodedVertexInput.parse source = some ⟨n,D⟩)
    (enough : EncodedSolverBits.vertexBudget κ (BinaryFractionalGuesses.decodeInput D) ≤ tape.length) :
    ∃ out used, (vertex κ mode source tape).1 = some ⟨n,out,tape.drop used⟩ ∧
      used ≤ EncodedSolverBits.vertexBudget κ (BinaryFractionalGuesses.decodeInput D) ∧
      EncodedVertexSolver.Valid (BinaryFractionalGuesses.decodeInput D) out := by
  obtain ⟨r,used,reached,rest,within,valid⟩ := AddressedOriginalWires.vertex_complete κ mode D source tape parsed enough
  refine ⟨r.output,used,?_,within,valid⟩
  rw [(vertex_comparison κ mode source tape).1,reached]
  simp only [Option.map_some,observeVertex,Result.observe,rest]

theorem edge_complete {n : ℕ} (κ : ℕ) (mode : ChargedVertexModes.Mode) (D : EncodedEdgeInput.Input n)
    (source tape : Bits) (parsed : EncodedEdgeInput.parse source = some ⟨n,D⟩)
    (enough : EncodedSolverBits.edgeBudget κ (EncodedEdgeInput.decodeInput D) ≤ tape.length) :
    ∃ out used, (edge κ mode source tape).1 = some ⟨n,out,tape.drop used⟩ ∧
      used ≤ EncodedSolverBits.edgeBudget κ (EncodedEdgeInput.decodeInput D) ∧
      EncodedEdgeSolver.Valid (EncodedEdgeInput.decodeInput D) out := by
  obtain ⟨r,used,reached,rest,within,valid⟩ := AddressedOriginalWires.edge_complete κ mode D source tape parsed enough
  refine ⟨r.output,used,?_,within,valid⟩
  rw [(edge_comparison κ mode source tape).1,reached]
  simp only [Option.map_some,observeEdge,EdgeResult.observe,rest]

end DirectedFlowCutGap.AddressedFractionalWires
