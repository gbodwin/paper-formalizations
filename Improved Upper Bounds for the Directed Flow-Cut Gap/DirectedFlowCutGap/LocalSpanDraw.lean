import DirectedFlowCutGap.SortedSurplusGuard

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

private def checkWith {n k : Nat} (accepts : Adjacency n → Weights n → Nat → Bool)
    (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k) : Bool :=
  ((RetainedTapeInput.allPairs n).all fun e =>
    !A[e.1.val][e.2.val] || decide (label e.1 = label e.2)) &&
  ((List.finRange k).all fun i =>
    let B := restrict A (block A label i)
    decide (originalTotal B w < 1 ∨ Accepted B w) ||
      accepts B w (LabelledLocalSpan.members label i).card)

def check {n k : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k) : Bool :=
  checkWith qualifies A w label

private def qualifiesSorted {n : Nat} (A : Adjacency n) (w : Weights n) (span : Nat) : Bool :=
  decide (SortedSurplusGuard.admits A w span)

def checkSorted {n k : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k) : Bool :=
  checkWith qualifiesSorted A w label

theorem checkSorted_of_check {n k : Nat} (A : Adjacency n) (w : Weights n)
    (label : Fin n → Fin k) (verified : check A w label = true) :
    checkSorted A w label = true := by
  rw [check, checkWith, Bool.and_eq_true] at verified
  rw [checkSorted, checkWith, Bool.and_eq_true]
  refine ⟨verified.1, List.all_eq_true.mpr ?_⟩
  intro i hi
  have old := List.all_eq_true.mp verified.2 i hi
  simp only [Bool.or_eq_true] at old ⊢
  rcases old with legacy | scan
  · exact Or.inl legacy
  · unfold qualifies at scan
    obtain ⟨e, _, budget⟩ := List.any_eq_true.mp scan
    exact Or.inr (decide_eq_true ((SortedSurplusGuard.admits_iff _ _ _).mpr
      ⟨RationalEdgeDecomposition.originalWeight _ _ e, of_decide_eq_true budget⟩))

private theorem compatible {n k : Nat} (accepts : Adjacency n → Weights n → Nat → Bool)
    (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (verified : checkWith accepts A w label = true) :
    ∀ ⦃s t⦄, (graph A).Adj s t → label s = label t := by
  intro s t edge
  unfold checkWith at verified
  simp only [Bool.and_eq_true] at verified
  have observed := List.all_eq_true.mp verified.1 (s,t) (by simp)
  have actual : A[s.val][t.val] = true := edge
  simpa only [actual, Bool.not_true, Bool.false_or, decide_eq_true_eq] using observed

private theorem budget_spec {n k : Nat} (accepts : Adjacency n → Weights n → Nat → Bool)
    (sound : ∀ B v span, accepts B v span = true → ∃ t, SurplusExcess.admittedWithin B v span t)
    (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (verified : checkWith accepts A w label = true) (i : Fin k) :
    let B := restrict A (block A label i)
    originalTotal B w < 1 ∨ RefinedSurplusBlocks.QuotaSpec B w := by
  unfold checkWith at verified
  simp only [Bool.and_eq_true] at verified
  have observed := List.all_eq_true.mp verified.2 i (List.mem_finRange i)
  let B := restrict A (block A label i)
  change (decide (originalTotal B w < 1 ∨ Accepted B w) ||
    accepts B w (LabelledLocalSpan.members label i).card) = true at observed
  rw [Bool.or_eq_true] at observed
  rcases observed with legacy | tighter
  · rcases of_decide_eq_true legacy with small | original
    · exact Or.inl small
    · exact Or.inr (SurplusExcessWire.family_spec B w original)
  · obtain ⟨t, budget⟩ := sound B w _ tighter
    exact Or.inr (LabelledLocalSpan.block_cuts A w label i t budget)

theorem build_spec {n k : Nat} (positive : 0 < n) (A : Adjacency n) (w : Weights n)
    (label : Fin n → Fin k) (verified : check A w label = true) :
    let α : ℝ := ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))
    let law := familyLaw (by omega : 0 < 2*n) (build A w label)
    (∀ Y ∈ law.support, Y ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) Y (edgeThresholdDemands (graph A) (weights w))) ∧
    ∀ e, (law.toOuterMeasure {Y | e ∈ Y}).toReal ≤ 8*α*(weights w e : ℝ) :=
  LabelledSurplusDraw.build_spec_of_quotas positive A w label (compatible _ A w label verified)
    (budget_spec qualifies (by
      intro B v span scan
      unfold qualifies at scan
      obtain ⟨e, _, budget⟩ := List.any_eq_true.mp scan
      exact ⟨RationalEdgeDecomposition.originalWeight B v e, of_decide_eq_true budget⟩)
      A w label verified)

theorem build_spec_sorted {n k : Nat} (positive : 0 < n) (A : Adjacency n) (w : Weights n)
    (label : Fin n → Fin k) (verified : checkSorted A w label = true) :
    let α : ℝ := ExactFlowCutGap.efg n (totalEdgeWeight (graph A) (weights w))
    let law := familyLaw (by omega : 0 < 2*n) (build A w label)
    (∀ Y ∈ law.support, Y ⊆ graphEdges (graph A) ∧
      IsIntegralEdgeCut (graph A) Y (edgeThresholdDemands (graph A) (weights w))) ∧
    ∀ e, (law.toOuterMeasure {Y | e ∈ Y}).toReal ≤ 8*α*(weights w e : ℝ) :=
  LabelledSurplusDraw.build_spec_of_quotas positive A w label (compatible _ A w label verified)
    (budget_spec qualifiesSorted (by
      intro B v span sorted
      exact (SortedSurplusGuard.admits_iff B v span).mp (of_decide_eq_true sorted))
      A w label verified)

open BinaryArithmetic (Bits)
open RationalGuardedLargeBudgetEdgeWire (Draw)

def draw {n k : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (trials : Nat) (tape : Bits) : Option (Draw n) :=
  if check A w label then
    some (EncodedSolverBits.run (BinaryFamilySampler.chooseAt (build A w label) trials) tape)
  else none

def drawSorted {n k : Nat} (A : Adjacency n) (w : Weights n) (label : Fin n → Fin k)
    (trials : Nat) (tape : Bits) : Option (Draw n) :=
  if checkSorted A w label then
    some (EncodedSolverBits.run (BinaryFamilySampler.chooseAt (build A w label) trials) tape)
  else none

theorem drawSorted_eq_of_check {n k : Nat} (A : Adjacency n) (w : Weights n)
    (label : Fin n → Fin k) (verified : check A w label = true) (trials : Nat) (tape : Bits) :
    drawSorted A w label trials tape = draw A w label trials tape := by
  rw [drawSorted, draw, checkSorted_of_check A w label verified, verified]

end DirectedFlowCutGap.LocalSpanDraw
