import DirectedFlowCutGap.LabelledLocalSpan

/-! Use the size of a supplied label class to bound each restricted path.
The family builder uses the same original-weight normalization. -/
namespace DirectedFlowCutGap.LocalSpanDraw

open scoped NNReal ENNReal NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights weights)
open RationalEdgeDecomposition (originalTotal)
open RationalExactEdgeOracle (Edge)
open RefinedSurplusBlocks (restrict)
open SurplusExcessWire (Accepted)
open LabelledSurplusDraw (block build)
open WeakDecomposition (familyLaw familyLaw_marginal)

private def qualifies {n : Nat} (A : Adjacency n) (w : Weights n) (m : Nat) : Bool :=
  (RetainedTapeInput.allPairs n).any fun e =>
    decide (SurplusExcess.admittedWithin A w m (RationalEdgeDecomposition.originalWeight A w e))

def check {n k : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k) : Bool :=
  ((RetainedTapeInput.allPairs n).all fun e =>
    !A[e.1.val][e.2.val] || decide (label e.1 = label e.2)) &&
  ((List.finRange k).all fun i =>
    let B := restrict A (block A label i)
    decide (originalTotal B w < 1 ∨ Accepted B w) ||
      qualifies B w (LabelledLocalSpan.members label i).card)

private theorem compatible {n k : Nat} (A : Adjacency n) (w : Weights n)
    (label : Fin n → Fin k) (verified : check A w label = true) :
    ∀ ⦃s t⦄, (graph A).Adj s t → label s = label t := by
  intro s t edge
  unfold check at verified
  simp only [Bool.and_eq_true] at verified
  have observed := List.all_eq_true.mp verified.1 (s,t) (by simp)
  have actual : A[s.val][t.val] = true := edge
  simpa only [actual, Bool.not_true, Bool.false_or, decide_eq_true_eq] using observed

private theorem budget_spec {n k : Nat} (A : Adjacency n) (w : Weights n)
    (label : Fin n → Fin k) (verified : check A w label = true) (i : Fin k) :
    let B := restrict A (block A label i)
    originalTotal B w < 1 ∨ RefinedSurplusBlocks.QuotaSpec B w := by
  unfold check at verified
  simp only [Bool.and_eq_true] at verified
  have observed := List.all_eq_true.mp verified.2 i (List.mem_finRange i)
  let B := restrict A (block A label i)
  change (decide (originalTotal B w < 1 ∨ Accepted B w) ||
    qualifies B w (LabelledLocalSpan.members label i).card) = true at observed
  rw [Bool.or_eq_true] at observed
  rcases observed with legacy | tighter
  · rcases of_decide_eq_true legacy with small | original
    · exact Or.inl small
    · exact Or.inr (SurplusExcessWire.family_spec B w original)
  · unfold qualifies at tighter
    obtain ⟨e, _, budget⟩ := List.any_eq_true.mp tighter
    exact Or.inr (LabelledLocalSpan.block_cuts A w label i _ (of_decide_eq_true budget))

theorem build_spec {n k : Nat} (positive : 0 < n) (A : Adjacency n) (w : Weights n)
    (label : Fin n → Fin k) (verified : check A w label = true) :
    let α : ℝ := ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))
    let law := familyLaw (by omega : 0 < 2*n) (build A w label)
    (∀ Y ∈ law.support, Y ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) Y (edgeThresholdDemands (graph A) (weights w))) ∧
    ∀ e, (law.toOuterMeasure {Y | e ∈ Y}).toReal ≤ 8*α*(weights w e : ℝ) :=
  LabelledSurplusDraw.build_spec_of_quotas positive A w label (compatible A w label verified)
    (budget_spec A w label verified)

open BinaryArithmetic (Bits)
open RationalGuardedLargeBudgetEdgeWire (Draw)

def draw {n k : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (trials : Nat) (tape : Bits) : Option (Draw n) :=
  if check A w label then
    some (EncodedSolverBits.run (BinaryFamilySampler.chooseAt (build A w label) trials) tape)
  else none

end DirectedFlowCutGap.LocalSpanDraw
