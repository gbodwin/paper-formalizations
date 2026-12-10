import DirectedFlowCutGap.RationalOriginalEdgeSampler

/-! Preserve the exact ordered fallback families while recording just the
reached elimination in their instance-factor queries. The guards, input
preparation and construction of the cut history have separate costs. -/
namespace DirectedFlowCutGap.RationalEliminationFamilyDispatch

open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalTotal)
open RationalExactEdgeOracle (Edge)
open RationalNearUnitEdgeFamily (NearBudget)

private def processed {n : Nat} (A : Adjacency n) (w : Weights n) :
    List (Finset (Edge n)) × Nat :=
  let modified := RationalLargeBudgetEdgeFamily.processed w
  let reached := RationalInstanceEdgeFactor.leastSupportedWithEliminationWork A modified
  let history : RationalWeakFamily.History (Edge n) :=
    if reached.1 = 0 then ⟨fun _ => 1,[∅]⟩
    else RationalEdgeDecomposition.build A w (reached.1 : ℚ≥0) (RationalExactEdgeOracle.run A modified)
  (history.cuts,reached.2.2)

private theorem processed_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (processed A w).1 = (RationalLargeBudgetEdgeFamily.family A w).cuts := by
  simp only [processed,RationalLargeBudgetEdgeFamily.family,RationalLargeBudgetEdgeFamily.factor,
    RationalInstanceEdgeFactor.elimination_factor_exact,RationalInstanceEdgeFactor.leastSupported_eq]

private def unprocessed {n : Nat} (A : Adjacency n) (w : Weights n) :
    List (Finset (Edge n)) × Nat :=
  let reached := RationalDerivedEdgeFamily.familyWithEliminationWork A w
  (reached.1.cuts,reached.2)

private theorem unprocessed_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (unprocessed A w).1 = (RationalDerivedEdgeFamily.family A w).cuts := by
  simp only [unprocessed,RationalDerivedEdgeFamily.familyWithEliminationWork_value]

/-- Compute the same original-budget family, attaching the charged
elimination only when either instance-factor branch is reached. -/
def cuts {n : Nat} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) × Nat :=
  let total := originalTotal A w
  if 2 ≤ n ∧ total = 1 then (RationalUnitBudgetEdgeFamily.cuts A w,0)
  else if 2 ≤ n ∧ NearBudget n total then (RationalNearUnitEdgeFamily.cuts A w,0)
  else match RationalResidualGuardedEdgeFamily.singleton A w with
  | some X => ([X],0)
  | none =>
    if RationalResidualGuardedEdgeFamily.useResidualBudget A w then processed A w
    else if RationalGuardedLargeBudgetEdgeFamily.useLargeBudget A w then processed A w
    else unprocessed A w

theorem cuts_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (cuts A w).1 = RationalOriginalEdgeSampler.cuts A w := by
  unfold cuts RationalOriginalEdgeSampler.cuts RationalResidualGuardedEdgeFamily.cuts
    RationalGuardedLargeBudgetEdgeFamily.family
  dsimp only
  by_cases unit : 2 ≤ n ∧ originalTotal A w = 1
  · simp only [ite_eq_left unit]
  simp only [ite_eq_right unit]
  by_cases near : 2 ≤ n ∧ NearBudget n (originalTotal A w)
  · simp only [ite_eq_left near]
  simp only [ite_eq_right near]
  cases RationalResidualGuardedEdgeFamily.singleton A w with
  | some X => rfl
  | none =>
    by_cases residual : RationalResidualGuardedEdgeFamily.useResidualBudget A w = true
    · simpa only [residual,ite_true] using processed_value A w
    simp only [residual,Bool.false_eq_true,ite_false]
    by_cases large : RationalGuardedLargeBudgetEdgeFamily.useLargeBudget A w = true
    · simpa only [large,ite_true] using processed_value A w
    · simpa only [large,Bool.false_eq_true,ite_false] using unprocessed_value A w

theorem cuts_elimination_paid {n : Nat} (A : Adjacency n) (w : Weights n) :
    (cuts A w).2 ≤ RationalInstanceEdgeFactor.eliminationBudget n := by
  unfold cuts
  dsimp only
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · split
      · exact Nat.zero_le _
      · split
        · exact RationalInstanceEdgeFactor.leastSupportedWithEliminationWork_paid A _
        · split
          · exact RationalInstanceEdgeFactor.leastSupportedWithEliminationWork_paid A _
          · exact RationalDerivedEdgeFamily.familyWithEliminationWork_paid A w

end DirectedFlowCutGap.RationalEliminationFamilyDispatch
