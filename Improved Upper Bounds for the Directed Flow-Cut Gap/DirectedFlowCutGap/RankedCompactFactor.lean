import DirectedFlowCutGap.CompactWeakComponentFactor
import DirectedFlowCutGap.RankedInstanceEdgeFactor

/-! Evaluate the exact factor in each compact weak component, checking
the rank certificate before entering its general local solver. -/
namespace DirectedFlowCutGap.RankedCompactFactor

open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)

def evaluate {n : Nat} (A : Adjacency n) (w : Weights n) : Nat :=
  CompactWeakComponentFactor.evaluateUsing (fun localA localW => (RankedInstanceEdgeFactor.evaluate localA localW).1) A w

theorem evaluate_factor {n : Nat} (A : Adjacency n) (w : Weights n) :
    evaluate A w = RationalInstanceEdgeFactor.least A w :=
  CompactWeakComponentFactor.evaluateUsing_factor _ RankedInstanceEdgeFactor.evaluate_factor A w

end DirectedFlowCutGap.RankedCompactFactor
