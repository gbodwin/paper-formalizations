import DirectedFlowCutGap.PrunedSearchSupport

/-! Account for the extra comparisons and mask accesses once per
reached search. The cutoff adds just three bits to the field bound. -/
namespace DirectedFlowCutGap.PrunedSetupCost

open MeasuredDirectDemandMask (tableBudget comparisonCap)
open AddressedClosedBooleanMatrix (readBudget packBudget)
open StoredCorridorCandidates (maskedReversedBudget reversedBudget)
open MeasuredSearchCosts (setup setup_mono setup_eval setup_eq)

private theorem mask (n d : ℕ) :
    maskedReversedBudget n d = reversedBudget n d + n*n*18 := by
  let q := comparisonCap n + readBudget n + 2
  let s := AddressedShortcutMatrix.addressedFlagsBudget n + packBudget n
  change s + (n*n*(d*(2*q+4)+(18+32))+1) + 2 + (n*n+1) =
    s + (n*n*(d*(2*q+4)+(0+32))+1) + 2 + (n*n+1) + n*n*18
  ring

def cost {R : Type*} [Semiring R] (n B d r : R) :=
  tableBudget n (2048*((B+3)+1)^2+22) +
    (setup n (B+3) d r+n*n*18) + 4*(B+3)+3

theorem cost_eq (n B d r : ℕ) : MeasuredZeroPricePlan.bound n B d r = cost n B d r := by
  unfold cost MeasuredZeroPricePlan.bound StoredCorridorMaskedOracle.prepareFlaggedBudget
  rw [← setup_eq,mask]
  unfold StoredCorridorMaskedOracle.prepareBudget StoredCorridorLightMask.budget
  omega

theorem cost_mono {n B d r N U D R : ℕ} (v : n ≤ N) (b : B ≤ U) (h : d ≤ D) (l : r ≤ R) :
    cost n B d r ≤ cost N U D R := by
  have plan := setup_mono v (Nat.add_le_add_right b 3) h l
  simp only [cost,tableBudget,BinaryArrayBatch.childCeiling]
  gcongr

theorem cost_eval (n B d r : Polynomial ℕ) (x : ℕ) :
    (cost n B d r).eval x = cost (n.eval x) (B.eval x) (d.eval x) (r.eval x) := by
  simp only [cost,tableBudget,BinaryArrayBatch.childCeiling,setup_eval,Polynomial.eval_add,
    Polynomial.eval_mul,Polynomial.eval_pow,Polynomial.eval_ofNat,Polynomial.eval_zero,Polynomial.eval_one]

end DirectedFlowCutGap.PrunedSetupCost
