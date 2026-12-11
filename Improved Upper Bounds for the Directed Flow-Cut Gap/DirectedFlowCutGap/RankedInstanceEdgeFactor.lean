import DirectedFlowCutGap.RationalRankedEdgeOracle

/-! Check the existing two-layer rank before calling the general exact
instance factor routine. A successful rank certifies factor at most one. -/
namespace DirectedFlowCutGap.RankedInstanceEdgeFactor

open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalInstanceEdgeFactor (emptyCutAccepted emptyCutAccepted_zero least leastSupported leastSupported_eq)
open RationalRankedEdgeOracle (recognizes)

theorem least_le_one {n : Nat} (A : Adjacency n) (w : Weights n) (accepted : recognizes A w = true) :
    least A w ≤ 1 := by
  let ranks := RationalTwoLayerCertificate.assign A w
  have formed : RationalTwoLayerCertificate.accepts A w ranks = true := accepted
  have factor := TwoSideEdgeFactor.factor_one (graph A) (weights w) (RationalTwoLayerCertificate.side ranks)
    (fun p => RationalTwoLayerCertificate.separates A w ranks formed p)
  exact RationalInstanceEdgeFactor.least_le_of_factor A w 1 (by simpa only [Nat.cast_one] using factor)

/-- Return the exact factor and whether the general local routine was called. -/
def evaluate {n : Nat} (A : Adjacency n) (w : Weights n) : Nat × Bool :=
  if recognizes A w then (if emptyCutAccepted A w then 0 else 1,false)
  else (leastSupported A w,true)

theorem evaluate_factor {n : Nat} (A : Adjacency n) (w : Weights n) : (evaluate A w).1 = least A w := by
  by_cases ranked : recognizes A w = true
  · rw [evaluate,ite_eq_left ranked]
    by_cases empty : emptyCutAccepted A w = true
    · simpa only [empty,ite_true] using ((emptyCutAccepted_zero A w).mp empty).symm
    · simp only [empty,Bool.false_eq_true,ite_false]
      exact le_antisymm (Nat.one_le_iff_ne_zero.mpr fun h => empty ((emptyCutAccepted_zero A w).mpr h))
        (least_le_one A w ranked)
  · simp only [evaluate,ranked,Bool.false_eq_true,ite_false,leastSupported_eq]

theorem evaluate_general {n : Nat} (A : Adjacency n) (w : Weights n) :
    (evaluate A w).2 = !recognizes A w := by
  cases ranked : recognizes A w <;> simp [evaluate,ranked]

end DirectedFlowCutGap.RankedInstanceEdgeFactor
