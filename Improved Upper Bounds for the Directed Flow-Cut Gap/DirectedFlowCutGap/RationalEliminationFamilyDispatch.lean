import DirectedFlowCutGap.RationalOriginalEdgeSampler

/-! Preserve the exact ordered fallback families while recording just the
reached elimination in their instance-factor queries. The guards, input
preparation and construction of the cut history have separate costs. -/
namespace DirectedFlowCutGap.RationalEliminationFamilyDispatch

open scoped NNRat
open BinaryFractionalWalkOracle (Adjacency)
open RationalEdgeThresholds (Weights)
open RationalEdgeDecomposition (originalTotal originalWeight modifiedWeight)
open RationalExactEdgeOracle (Edge)
open RationalNearUnitEdgeFamily (NearBudget)

private def processed {n : Nat} (A : Adjacency n) (w : Weights n) (search : Weights n → Nat × Nat × Nat) :
    List (Finset (Edge n)) × Nat :=
  let modified := RationalLargeBudgetEdgeFamily.processed w
  let reached := search modified
  let history : RationalWeakFamily.History (Edge n) :=
    if reached.1 = 0 then ⟨fun _ => 1,[∅]⟩
    else RationalEdgeDecomposition.build A w (reached.1 : ℚ≥0) (RationalExactEdgeOracle.run A modified)
  (history.cuts,reached.2.2)

private theorem processed_value {n : Nat} (A : Adjacency n) (w : Weights n) (search : Weights n → Nat × Nat × Nat)
    (factor : ∀ v, (search v).1 = RationalInstanceEdgeFactor.least A v) :
    (processed A w search).1 = (RationalLargeBudgetEdgeFamily.family A w).cuts := by
  simp only [processed,RationalLargeBudgetEdgeFamily.family,RationalLargeBudgetEdgeFamily.factor,
    factor,RationalInstanceEdgeFactor.leastSupported_eq]

private def unprocessed {n : Nat} (A : Adjacency n) (w : Weights n) (search : Weights n → Nat × Nat × Nat) :
    List (Finset (Edge n)) × Nat :=
  let reached := search w
  ((RationalOriginalEdgeFamily.adaptive A w (reached.1 : ℚ≥0)).cuts,reached.2.2)

private theorem unprocessed_value {n : Nat} (A : Adjacency n) (w : Weights n) (search : Weights n → Nat × Nat × Nat)
    (factor : ∀ v, (search v).1 = RationalInstanceEdgeFactor.least A v) :
    (unprocessed A w search).1 = (RationalDerivedEdgeFamily.family A w).cuts := by
  simp only [unprocessed,RationalDerivedEdgeFamily.family,RationalDerivedEdgeFamily.factor,factor]

private def cutsViaFactor {n : Nat} (A : Adjacency n) (w : Weights n) (search : Weights n → Nat × Nat × Nat) :
    List (Finset (Edge n)) × Nat :=
  let total := originalTotal A w
  if 2 ≤ n ∧ total = 1 then (RationalUnitBudgetEdgeFamily.cuts A w,0)
  else if 2 ≤ n ∧ NearBudget n total then (RationalNearUnitEdgeFamily.cuts A w,0)
  else match RationalResidualGuardedEdgeFamily.singleton A w with
  | some X => ([X],0)
  | none =>
    if RationalResidualGuardedEdgeFamily.useResidualBudget A w then processed A w search
    else if RationalGuardedLargeBudgetEdgeFamily.useLargeBudget A w then processed A w search
    else unprocessed A w search

private theorem cutsViaFactor_value {n : Nat} (A : Adjacency n) (w : Weights n) (search : Weights n → Nat × Nat × Nat)
    (factor : ∀ v, (search v).1 = RationalInstanceEdgeFactor.least A v) :
    (cutsViaFactor A w search).1 = RationalOriginalEdgeSampler.cuts A w := by
  unfold cutsViaFactor RationalOriginalEdgeSampler.cuts RationalResidualGuardedEdgeFamily.cuts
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
    · simpa only [residual,ite_true] using processed_value A w search factor
    simp only [residual,Bool.false_eq_true,ite_false]
    by_cases large : RationalGuardedLargeBudgetEdgeFamily.useLargeBudget A w = true
    · simpa only [large,ite_true] using processed_value A w search factor
    · simpa only [large,Bool.false_eq_true,ite_false] using unprocessed_value A w search factor

private theorem cutsViaFactor_paid {n cap : Nat} (A : Adjacency n) (w : Weights n)
    (search : Weights n → Nat × Nat × Nat) (original : (search w).2.2 ≤ cap)
    (modified : (search (RationalLargeBudgetEdgeFamily.processed w)).2.2 ≤ cap) :
    (cutsViaFactor A w search).2 ≤ cap := by
  unfold cutsViaFactor
  dsimp only
  split
  · exact Nat.zero_le _
  · split
    · exact Nat.zero_le _
    · split
      · exact Nat.zero_le _
      · split
        · exact modified
        · split
          · exact modified
          · exact original

/-- Compute the same original-budget family with the primitive operation
counter for the instance-factor solve. -/
def cuts {n : Nat} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) × Nat :=
  cutsViaFactor A w (RationalInstanceEdgeFactor.leastSupportedWithEliminationWork A)

theorem cuts_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (cuts A w).1 = RationalOriginalEdgeSampler.cuts A w :=
  cutsViaFactor_value A w _ (RationalInstanceEdgeFactor.elimination_factor_exact A)

theorem cuts_elimination_paid {n : Nat} (A : Adjacency n) (w : Weights n) :
    (cuts A w).2 ≤ RationalInstanceEdgeFactor.eliminationBudget n :=
  cutsViaFactor_paid A w _ (RationalInstanceEdgeFactor.leastSupportedWithEliminationWork_paid A _)
    (RationalInstanceEdgeFactor.leastSupportedWithEliminationWork_paid A _)

/-- Same dispatcher with measured binary arithmetic in each instance-factor
query. The ordered cuts and all reached structural guards are unchanged. -/
def cutsWithBinaryWork {n : Nat} (A : Adjacency n) (w : Weights n) : List (Finset (Edge n)) × Nat :=
  cutsViaFactor A w (RationalInstanceEdgeFactor.leastSupportedWithBinaryWork A)

theorem cutsWithBinaryWork_value {n : Nat} (A : Adjacency n) (w : Weights n) :
    (cutsWithBinaryWork A w).1 = RationalOriginalEdgeSampler.cuts A w :=
  cutsViaFactor_value A w _ (RationalInstanceEdgeFactor.binary_factor_exact A)

open RationalEliminationScalarBounds (Bounded)

private theorem modifiedWeight_bounded {n a : Nat} (A : Adjacency n) (w : Weights n) (positive : 1 ≤ a)
    (weightsBound : ∀ e, Bounded a (originalWeight A w e : ℚ)) (e : Edge n) :
    Bounded (2*a) (originalWeight A (RationalLargeBudgetEdgeFamily.processed w) e : ℚ) := by
  rw [RationalLargeBudgetEdgeFamily.processed_originalWeight]
  change Bounded _ (((if originalWeight A w e ≤ (2*(n : ℚ≥0))⁻¹ then 0 else 2*originalWeight A w e) : ℚ≥0) : ℚ)
  split
  · rw [NNRat.cast_zero]
    exact RationalEliminationScalarBounds.zero (Nat.mul_pos (by decide) positive)
  · rw [NNRat.cast_mul,NNRat.cast_ofNat]
    exact (RationalEliminationScalarBounds.natural 2).mul (weightsBound e)

def binaryCutsBudget {n : Nat} (A : Adjacency n) (w : Weights n) (a : Nat) : Nat :=
  max (RationalInstanceEdgeFactor.binaryEliminationBudget A w a)
    (RationalInstanceEdgeFactor.binaryEliminationBudget A (RationalLargeBudgetEdgeFamily.processed w) (2*a))

theorem cutsWithBinaryWork_paid {n a : Nat} (A : Adjacency n) (w : Weights n) (positive : 1 ≤ a)
    (weightsBound : ∀ e, Bounded a (originalWeight A w e : ℚ)) :
    (cutsWithBinaryWork A w).2 ≤ binaryCutsBudget A w a := by
  unfold cutsWithBinaryWork binaryCutsBudget
  apply cutsViaFactor_paid
  · exact (RationalInstanceEdgeFactor.leastSupportedWithBinaryWork_paid A w positive weightsBound).trans (Nat.le_max_left ..)
  · exact (RationalInstanceEdgeFactor.leastSupportedWithBinaryWork_paid A (RationalLargeBudgetEdgeFamily.processed w)
      (Nat.mul_pos (by decide) positive) (modifiedWeight_bounded A w positive weightsBound)).trans (Nat.le_max_right ..)

theorem binaryCutsBudget_le_size {n : Nat} (A : Adjacency n) (w : Weights n) (a : Nat) :
    binaryCutsBudget A w a ≤ RationalInstanceEdgeFactor.binaryEliminationSizeBudget n (2*a) := by
  unfold binaryCutsBudget
  apply max_le
  · exact (RationalInstanceEdgeFactor.binaryEliminationBudget_le_size A w a).trans
      (RationalInstanceEdgeFactor.binaryEliminationSizeBudget_mono (le_refl _) (by omega))
  · exact RationalInstanceEdgeFactor.binaryEliminationBudget_le_size A (RationalLargeBudgetEdgeFamily.processed w) (2*a)

end DirectedFlowCutGap.RationalEliminationFamilyDispatch
