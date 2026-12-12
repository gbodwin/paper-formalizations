import DirectedFlowCutGap.MeasuredPrunedDraw
import DirectedFlowCutGap.MeasuredLogSearch

/-! Bound the number of eligible candidates by an input statistic
independent of the adaptive scan. Only actual arcs of strictly
positive weight below 1/40 count, even in a complete graph. -/
namespace DirectedFlowCutGap.PrunedSearchSupport

open scoped NNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (weightQ)
open RationalExactEdgeOracle (Edge)
open RationalQuadraticCorridorGuard (lightAdjacency corridorAdjacency corridorAdjacency_graph)
open RationalTunableEdgeFamily (processed processed_value)
open RationalPositiveArcEdgeFamily (positiveArcs positiveArcs_mem)
open MeasuredPrunedTrial (count count_support)

variable {n : ℕ}

def support (A : Adjacency n) (w : Weights n) : Finset (Edge n) :=
  (positiveArcs A w).filter fun e => 40 * weightQ w e < 1

theorem support_le (A : Adjacency n) (w : Weights n) :
    (support A w).card ≤ (positiveArcs A w).card ∧ (positiveArcs A w).card ≤ n*n := by
  exact ⟨Finset.card_filter_le .., (Finset.card_le_univ _).trans_eq (by simp [Edge])⟩

theorem subset (A : Adjacency n) (w : Weights n) {a : ℕ} (pos : 0 < a) (k : ℕ) :
    positiveArcs (corridorAdjacency A w a) (processed k w) ⊆ support A w := by
  intro e he
  rw [positiveArcs_mem,mem_graphEdges,corridorAdjacency_graph,processed_value] at he
  have small : (graph (lightAdjacency A w a)).Adj e.1 e.2 := he.1.1
  change (lightAdjacency A w a)[e.1.val][e.2.val] = true at small
  simp only [lightAdjacency,Vector.getElem_ofFn,Fin.eta,Bool.and_eq_true,decide_eq_true_eq] at small
  have present : 0 < weights w e := by
    by_contra! failed
    have zero : weights w e = 0 := le_antisymm failed zero_le
    have nonzero := he.2
    simp [ExactFlowCutGap.budgetReweight,zero] at nonzero
  refine Finset.mem_filter.mpr ⟨(positiveArcs_mem ..).mpr ⟨(mem_graphEdges ..).mpr small.1,present⟩,?_⟩
  have factor : 1 ≤ (a : ℚ≥0) := by exact_mod_cast pos
  exact lt_of_le_of_lt
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_right (by norm_num) factor) zero_le) small.2

def candidates (A : Adjacency n) (w : Weights n) (m a : ℕ) : ℕ :=
  if n-1 ≤ 5*a then 0 else count (corridorAdjacency A w a) (processed (a*m) w)

theorem candidates_le (A : Adjacency n) (w : Weights n) (m : ℕ) {a : ℕ} (pos : 0 < a) :
    candidates A w m a ≤ (support A w).card := by
  unfold candidates
  split
  · exact Nat.zero_le _
  · exact (count_support ..).trans (Finset.card_le_card (subset A w pos _))

end DirectedFlowCutGap.PrunedSearchSupport
