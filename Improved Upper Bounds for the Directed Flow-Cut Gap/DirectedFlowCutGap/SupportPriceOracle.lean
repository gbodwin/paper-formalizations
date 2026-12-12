import DirectedFlowCutGap.DiscountHeightMaximum

/-! Remove zero-weight arcs from the cut inventory once. The remaining
priced minimizer agrees with the penalized oracle at every valid factor.
No factor is an input to the executable. -/
namespace DirectedFlowCutGap.SupportPriceOracle

open scoped NNRat NNReal BigOperators
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights demands)
open RationalEdgeDecomposition (originalWeight Good)
open RationalExactEdgeOracle (Edge selectAvoiding selectAvoidingWithWork)
open RationalWeakFamily (penalizedCosts penalized_potential)
open RationalClippedThresholdDistance (thresholdDemands thresholdDemands_eq)

variable {n : ℕ}

def banned (A : Adjacency n) (q : Weights n) : Finset (Edge n) :=
  Finset.univ.filter fun e => originalWeight A q e = 0

def oracle (A : Adjacency n) (D : List (Edge n)) (avoid : Finset (Edge n))
    (c : Edge n → ℚ≥0) : Finset (Edge n) :=
  (selectAvoidingWithWork A D avoid c).result.getD ∅

theorem oracle_value (A : Adjacency n) (q : Weights n) (a : ℚ≥0)
    (valid : HasEdgeRoundingFactor (graph A) (weights q) (a : ℝ)) :
    oracle A (RationalClippedThresholdDistance.thresholdDemands A q) (banned A q) =
      RationalExactEdgeOracle.run A q ∘ penalizedCosts (originalWeight A q) a := by
  funext c
  let w := originalWeight A q
  let priced := penalizedCosts w a c
  have guarantee := RationalExactEdgeOracle.run_spec A q priced a valid
  have good := guarantee.1
  obtain ⟨X,found,_,_,_⟩ := RationalExactEdgeOracle.select_minimum A (demands A q) priced good.1 good.2
  have same : RationalExactEdgeOracle.run A q priced = X := by
    simp only [RationalExactEdgeOracle.run,found,Option.getD_some]
  have paid : (∑ e ∈ X, priced e) ≤ a * ∑ e, c e * w e := by
    rw [same] at guarantee
    simpa only [priced,w,penalized_potential] using guarantee.2
  have positive := (RationalWeakFamily.penalized_accepted w a c X paid).1
  have apart : Disjoint X (banned A q) := by
    refine Finset.disjoint_left.mpr fun e he avoid => (positive e he).ne' ?_
    exact (Finset.mem_filter.mp avoid).2
  have known : selectAvoiding A (demands A q) (banned A q) priced = some X :=
    RationalExactEdgeOracle.selectAvoiding_unchanged_when_allowed A (demands A q) _ priced found apart
  have fees : selectAvoiding A (demands A q) (banned A q) priced =
      selectAvoiding A (demands A q) (banned A q) c := by
    apply RationalExactEdgeOracle.selectAvoiding_price_congr
    intro e allowed
    have nonzero : w e ≠ 0 := fun h => allowed (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    simp only [priced,penalizedCosts,ite_eq_left (pos_iff_ne_zero.mpr nonzero)]
  change _ = RationalExactEdgeOracle.run A q priced
  rw [oracle,RationalExactEdgeOracle.selectAvoidingWithWork_value,thresholdDemands_eq,← fees,
    known,Option.getD_some,same]

theorem zero_good (A : Adjacency n) (q : Weights n)
    (valid : HasEdgeRoundingFactor (graph A) (weights q) 0) : Good A q ∅ := by
  have cert : HasEdgeRoundingFactor (graph A) (weights q) ((0 : ℚ≥0) : ℝ) := by simpa
  obtain ⟨ok,bound⟩ := RationalExactEdgeOracle.run_spec A q (fun _ => 1) 0 cert
  have empty : RationalExactEdgeOracle.run A q (fun _ => 1) = ∅ := by
    simpa using bound
  rwa [empty] at ok

end DirectedFlowCutGap.SupportPriceOracle
