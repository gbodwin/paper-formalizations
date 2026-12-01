import DirectedFlowCutGap.CheckedCanonicalPlan
import DirectedFlowCutGap.AddressedSharedPairedWires

/-! Use the checked compact plan after the original binary parse and edge
line-graph construction. The ledger charges the proved instruction allowance
for the fractional table. Collector and readback costs have separate scopes. -/
namespace DirectedFlowCutGap.CheckedOriginalWires

open BinaryArithmetic Polynomial
open PhysicalCoverAccess (Read)
open PhysicalCoverReader (Plan)
open AddressedFractionalEntry (VertexData EdgeData)
open AddressedFractionalWires (VertexOutput EdgeOutput)

def threshold : Nat := 1048576

def allowance {n : Nat} (D : BinaryFractionalGuesses.Input n) : Read (Plan n) :=
  (CheckedCanonicalPlan.compute threshold D, PhysicalSourceDispatch.steps D + 1)

private theorem threshold_positive : 0 < threshold := by decide

attribute [local irreducible] CheckedCanonicalPlan.compute PhysicalSourceDispatch.steps
  BinaryFractionalGuesses.solveInput in
theorem allowance_value {n : Nat} (D : BinaryFractionalGuesses.Input n) :
    (allowance D).1 = some (PhysicalCoverReader.plan (BinaryFractionalGuesses.solveInput D).1) := by
  change CheckedCanonicalPlan.compute threshold D = _
  exact CheckedCanonicalPlan.compute_eq D threshold_positive

theorem allowance_polynomial :
    ∃ p : Polynomial Nat, ∀ {n : Nat} (D : BinaryFractionalGuesses.Input n),
      (allowance D).2 ≤ p.eval (PhysicalSourceDispatch.input D).length := by
  refine ⟨PhysicalSourceDispatch.instructionPolynomial + 1, ?_⟩
  intro n D
  simpa only [allowance, eval_add, eval_one] using
    Nat.add_le_add_right (PhysicalSourceDispatch.steps_polynomial D) 1

def vertexEntry : Bits → Read (Σ n, VertexData n) :=
  AddressedFractionalEntry.vertexWithReader AddressedCompactSourceInput.vertex allowance

def edgeEntry : Bits → Read (Σ n, EdgeData n) :=
  AddressedFractionalEntry.edgeWithReader AddressedCompactSourceInput.edge allowance

theorem vertexEntry_value (source : Bits) :
    (vertexEntry source).1 = (EncodedVertexInput.parse source).map AddressedFractionalEntry.vertexSpec :=
  AddressedFractionalEntry.vertexWithReader_value _ AddressedCompactSourceInput.vertex_value _
    allowance_value source

theorem edgeEntry_value (source : Bits) :
    (edgeEntry source).1 = (EncodedEdgeInput.parse source).map AddressedFractionalEntry.edgeSpec :=
  AddressedFractionalEntry.edgeWithReader_value _ AddressedCompactSourceInput.edge_value _
    allowance_value source

def vertex (κ : Nat) (source tape : Bits) : Read VertexOutput :=
  AddressedSharedPairedWires.vertexUsing vertexEntry κ source tape

def edge (κ : Nat) (source tape : Bits) : Read EdgeOutput :=
  AddressedSharedPairedWires.edgeUsing edgeEntry κ source tape

theorem vertex_value (κ : Nat) (source tape : Bits) :
    (vertex κ source tape).1 = (AddressedSharedPairedWires.vertex κ source tape).1 :=
  (AddressedSharedPairedWires.vertexUsing_replace vertexEntry κ source tape
    ((vertexEntry_value source).trans (AddressedCompactFramedWires.vertexEntry_value source).symm)).1

theorem edge_value (κ : Nat) (source tape : Bits) :
    (edge κ source tape).1 = (AddressedSharedPairedWires.edge κ source tape).1 :=
  (AddressedSharedPairedWires.edgeUsing_replace edgeEntry κ source tape
    ((edgeEntry_value source).trans (AddressedCompactFramedWires.edgeEntry_value source).symm)).1

theorem vertex_fairTape {n : Nat} (κ : Nat) (D : BinaryFractionalGuesses.Input n) (source : Bits)
    (parsed : EncodedVertexInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedVertex.tapeBudget κ D)).map
      (fun tape => ((vertex κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedVertex.tree κ D)).map some := by
  simpa only [vertex_value] using AddressedSharedPairedWires.vertex_fairTape κ D source parsed

theorem edge_fairTape {n : Nat} (κ : Nat) (D : EncodedEdgeInput.Input n) (source : Bits)
    (parsed : EncodedEdgeInput.parse source = some ⟨n,D⟩) :
    (EncodedSolverBits.fairTape (PhysicalPairedEdge.tapeBudget κ (EncodedEdgeInput.decodeInput D))).map
      (fun tape => ((edge κ source tape).1.bind (MeasuredPairedCutSearch.unpack n)).map Prod.fst) =
        (FiniteDrawTrees.ideal (PhysicalPairedEdge.tree κ (EncodedEdgeInput.decodeInput D))).map some := by
  simpa only [edge_value] using AddressedSharedPairedWires.edge_fairTape κ D source parsed

end DirectedFlowCutGap.CheckedOriginalWires
