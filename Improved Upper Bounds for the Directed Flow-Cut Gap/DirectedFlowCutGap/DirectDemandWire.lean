import DirectedFlowCutGap.DirectDemandCut
import DirectedFlowCutGap.MeasuredPairedOutputCodec

/-! The checked direct-demand branch reads the original edge wire and returns
a frame with the minimum cut and the entire original tape on acceptance. -/
namespace DirectedFlowCutGap.DirectDemandWire

open scoped NNReal
open BinaryArithmetic (Bits)
open RationalExactEdgeOracle (Edge)
open RetainedGridState (PairFlags)
open BinaryFractionalWalkOracle (graph)

def mask {n : Nat} (X : Finset (Edge n)) : PairFlags n :=
  Vector.ofFn fun s => Vector.ofFn fun t => decide ((s,t) ∈ X)

theorem mask_edges {n : Nat} (X : Finset (Edge n)) :
    EncodedEdgeRounding.selectedEdges (mask X) = X := by
  ext e
  simp [EncodedEdgeRounding.selectedEdges, RetainedGridState.flag, mask]

def run (source tape : Bits) : Option Bits := do
  let ⟨n,D⟩ ← EncodedEdgeInput.parse source
  let X ← DirectDemandCut.select D.adjacency D.demands
  pure (MeasuredPairedOutputCodec.edge ⟨n,.cut (mask X),tape⟩).1

theorem run_spec {source tape frame : Bits} (returned : run source tape = some frame) :
    ∃ (n : Nat) (D : EncodedEdgeInput.Input n) (X : Finset (Edge n)),
      EncodedEdgeInput.parse source = some ⟨n,D⟩ ∧
      MeasuredPairedOutputCodec.readEdge frame = some ⟨n,.cut (mask X),tape⟩ ∧
      X ⊆ graphEdges (graph D.adjacency) ∧
      IsIntegralEdgeCut (graph D.adjacency) X {e | e ∈ D.demands} ∧
      ∀ (c : Edge n → ℝ≥0) (Y : Finset (Edge n)),
        IsIntegralEdgeCut (graph D.adjacency) Y {e | e ∈ D.demands} →
          edgeCutCost (graph D.adjacency) c X ≤ edgeCutCost (graph D.adjacency) c Y := by
  obtain ⟨⟨n,D⟩,parsed,branch⟩ := Option.bind_eq_some_iff.mp returned
  obtain ⟨X,chosen,encoded⟩ := Option.bind_eq_some_iff.mp branch
  cases encoded
  exact ⟨n,D,X,parsed,MeasuredPairedOutputCodec.edge_spec _,
    DirectDemandCut.select_optimal chosen⟩

end DirectedFlowCutGap.DirectDemandWire
