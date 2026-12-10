import DirectedFlowCutGap.RationalReachedFamilyWork

/-! The exact processed-factor guarantee permits forbidding zero-weight
arcs directly. The selected cut keeps the reference tie order without
requiring the expensive price penalty for those arcs. -/
namespace DirectedFlowCutGap.RationalProcessedCutSupport

open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency graph)
open RationalEdgeThresholds (Weights demands weights)
open RationalExactEdgeOracle (Edge selectAvoiding selectAvoidingWithWork)
open RationalEdgeDecomposition (originalWeight modifiedWeight originalTotal)

def zeroSupport {n : Nat} (A : Adjacency n) (w : Weights n) : Finset (Edge n) :=
  Finset.univ.filter fun e => modifiedWeight A w e = 0

theorem select_exact {n : Nat} (A : Adjacency n) (w : Weights n) (α : ℚ≥0)
    (valid : HasEdgeRoundingFactor (graph A) (weights (RationalLargeBudgetEdgeFamily.processed w)) (α : ℝ))
    (c : Edge n → ℚ≥0) :
    let modified := RationalLargeBudgetEdgeFamily.processed w
    (selectAvoidingWithWork A (demands A modified) (zeroSupport A w) c).result.getD ∅ =
      RationalExactEdgeOracle.run A modified (RationalWeakFamily.penalizedCosts (modifiedWeight A w) α c) := by
  let modified := RationalLargeBudgetEdgeFamily.processed w
  let W := modifiedWeight A w
  let priced := RationalWeakFamily.penalizedCosts W α c
  let cap := α*∑ e, c e*W e
  have guarantee := RationalExactEdgeOracle.run_spec A modified priced α valid
  have good := guarantee.1
  obtain ⟨X,found,_,_,_⟩ := RationalExactEdgeOracle.select_minimum A (demands A modified) priced good.1 good.2
  have same : RationalExactEdgeOracle.run A modified priced = X := by
    simp only [RationalExactEdgeOracle.run,found,Option.getD_some]
  have paid : (∑ e ∈ X, priced e) ≤ cap := by
    have equality (e : Edge n) : originalWeight A modified e = W e :=
      RationalLargeBudgetEdgeFamily.processed_originalWeight A w e
    simpa only [same,equality,priced,RationalWeakFamily.penalized_potential,cap] using guarantee.2
  have apart : Disjoint X (zeroSupport A w) := by
    refine Finset.disjoint_left.mpr ?_
    intro e member free
    have zero : W e = 0 := (Finset.mem_filter.mp free).2
    have price : priced e = cap+1 := by
      simp only [priced,RationalWeakFamily.penalizedCosts,zero,lt_irrefl,ite_false,cap]
    have lower : priced e ≤ ∑ f ∈ X, priced f := Finset.single_le_sum (fun _ _ => zero_le) member
    exact (not_le_of_gt (lt_add_of_pos_right cap zero_lt_one)) (price ▸ lower.trans paid)
  have known : selectAvoiding A (demands A modified) (zeroSupport A w) priced = some X :=
    RationalExactEdgeOracle.selectAvoiding_unchanged_when_allowed A (demands A modified) _ priced found apart
  have fees : selectAvoiding A (demands A modified) (zeroSupport A w) priced =
      selectAvoiding A (demands A modified) (zeroSupport A w) c := by
    apply RationalExactEdgeOracle.selectAvoiding_price_congr
    intro e allowed
    have nonzero : W e ≠ 0 := fun h => allowed (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    simp only [priced,RationalWeakFamily.penalizedCosts,ite_eq_left (pos_iff_ne_zero.mpr nonzero)]
  change (selectAvoidingWithWork A (demands A modified) (zeroSupport A w) c).result.getD ∅ = _
  rw [RationalExactEdgeOracle.selectAvoidingWithWork_value,← fees,known,Option.getD_some,same]

/-- Keep the reference processed history, specializing the priced-cut
oracle to the positive adjusted support. -/
def build {n : Nat} (A : Adjacency n) (w : Weights n) (α : ℚ≥0) :
    RationalWeakFamily.History (Edge n) × RationalReachedFamilyWork.Work :=
  if α=0 then (⟨fun _ => 1,[∅]⟩,⟨0,0,0,0⟩)
  else
    let modified := RationalLargeBudgetEdgeFamily.processed w
    RationalReachedFamilyWork.run (fun e => max ((n : ℚ≥0)⁻¹) (modifiedWeight A w e)) α ((2*(n : ℚ≥0))⁻¹)
      (selectAvoidingWithWork A (demands A modified) (zeroSupport A w))
      (RationalWeakFamily.edgeRounds n (originalTotal A w))

theorem build_value {n : Nat} (A : Adjacency n) (w : Weights n) (α : ℚ≥0)
    (valid : HasEdgeRoundingFactor (graph A) (weights (RationalLargeBudgetEdgeFamily.processed w)) (α : ℝ)) :
    (build A w α).1 = (RationalReachedFamilyWork.processed A w α).1 := by
  rw [RationalReachedFamilyWork.processed_value]
  unfold build
  split
  · rfl
  · simp only [RationalReachedFamilyWork.run_value,select_exact A w α valid]
    rfl

theorem build_paid {n : Nat} (A : Adjacency n) (w : Weights n) (α : ℚ≥0) :
    let rounds := RationalWeakFamily.edgeRounds n (originalTotal A w)
    let work := (build A w α).2
    work.visits ≤ rounds*RationalExactEdgeOracle.selectionBudget A
      (demands A (RationalLargeBudgetEdgeFamily.processed w)) (zeroSupport A w) ∧
      work.closures ≤ 2*work.visits ∧ work.priceBounds ≤ work.visits ∧ work.updates ≤ rounds*(n*n) := by
  dsimp only [build]
  split
  · simp
  · apply RationalReachedFamilyWork.run_paid
    intro c
    exact RationalExactEdgeOracle.selectAvoidingWithWork_paid A (demands A (RationalLargeBudgetEdgeFamily.processed w)) _ c

end DirectedFlowCutGap.RationalProcessedCutSupport
