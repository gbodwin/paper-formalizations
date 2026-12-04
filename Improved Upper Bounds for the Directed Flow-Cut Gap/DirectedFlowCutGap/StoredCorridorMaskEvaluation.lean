import DirectedFlowCutGap.StoredCorridorScore
import DirectedFlowCutGap.StoredCorridorClosure
import DirectedFlowCutGap.StoredCorridorCutMask

namespace DirectedFlowCutGap.StoredCorridorMaskEvaluation

open scoped NNRat BigOperators
open BinaryRational (Fraction StoredBounded decode)
open BinaryFractionalRows (Row get)
open BinaryFractionalWalkOracle (Adjacency)
open RationalExactEdgeOracle (Edge)
open StoredCorridorCutMask (Mask toCut)
open EncodedRoundingInput (tabulate tabulate_get)
open MeasuredDirectDemandMask (table table_cell tableBudget table_paid)
open MeasuredDirectDemandClosure (packedChecks packedChecksBudget)

variable {n : ℕ}

/-- Read the stored candidate mask directly when scoring the incumbent. -/
def score (costs : Row (n*n)) (mask : Mask n) : Fraction × ℕ :=
  BinaryCutPriceSelection.maskScore costs mask

private theorem maskPoints (mask : Mask n) :
    (tabulate fun i : Fin (n*n) => (decide (finProdFinEquiv.symm i ∈ toCut mask), 2)).1 = mask := by
  apply Vector.ext
  intro i hi
  rw [tabulate_get _ ⟨i, hi⟩]
  simp only [StoredCorridorCutMask.mem_toCut, StoredCorridorCutMask.read,
    EncodedArrayStorage.readCallback, Equiv.apply_symm_apply, Bool.decide_eq_true]

theorem score_value (costs : Row (n*n)) (mask : Mask n) :
    (decode (score costs mask).1).value =
      ∑ e ∈ toCut mask, (decode (StoredCorridorScore.price costs e)).value := by
  have spec := StoredCorridorScore.score_value costs (toCut mask)
  unfold StoredCorridorScore.score at spec
  simpa only [score, maskPoints] using spec

theorem score_bounds (costs : Row (n*n)) (mask : Mask n) {width : ℕ}
    (positive : 1 ≤ width) (fit : ∀ i : Fin (n*n), StoredBounded (get costs i) width) :
    StoredBounded (score costs mask).1 (n*n*(width+1)+1) ∧
      (score costs mask).2 ≤ BinaryFractionalRows.sumBound (n*n) width :=
  BinaryCutPriceSelection.maskScore_charge costs mask positive fit

private def residualFlags (mask : Mask n) : Adjacency n × ℕ :=
  table fun s t => StoredCorridorCutMask.read mask (s,t)

private theorem residualFlags_value (mask : Mask n) :
    (residualFlags mask).1 = DirectDemandWire.mask (toCut mask) := by
  apply Vector.ext
  intro s hs
  apply Vector.ext
  intro t ht
  rw [residualFlags, table_cell _ ⟨s,hs⟩ ⟨t,ht⟩]
  simp [DirectDemandWire.mask, StoredCorridorCutMask.mem_toCut]

/-- Feed the existing packed feasibility checker with reads from the current mask. -/
def check (A : Adjacency n) (D : List (Edge n)) (mask : Mask n) : Bool × ℕ :=
  if D.isEmpty then (true, 1) else
    let removed := residualFlags mask
    let surveyed := packedChecks A D removed.1
    (surveyed.1, removed.2 + surveyed.2 + 2)

theorem check_value (A : Adjacency n) (D : List (Edge n)) (mask : Mask n) :
    (check A D mask).1 = RationalExactEdgeOracle.corridorFeasible A D (toCut mask) := by
  cases D with
  | nil =>
    simp [check, RationalExactEdgeOracle.corridorFeasible_iff, IsIntegralEdgeCut]
  | cons first rest =>
    apply Bool.eq_iff_iff.mpr
    rw [RationalExactEdgeOracle.corridorFeasible_iff]
    simp only [check, List.isEmpty_cons, Bool.false_eq_true, ite_false, residualFlags_value,
      MeasuredDirectDemandClosure.packedChecks_value, MeasuredDirectDemandClosure.checks_value]

def checkBudget (n demands : ℕ) : ℕ :=
  tableBudget n 7 + packedChecksBudget n demands + 2

theorem check_paid (A : Adjacency n) (D : List (Edge n)) (mask : Mask n) :
    (check A D mask).2 ≤ checkBudget n D.length := by
  unfold check
  split
  · unfold checkBudget
    omega
  · have removedPaid : (residualFlags mask).2 ≤ tableBudget n 7 :=
      table_paid (fun s t => StoredCorridorCutMask.read mask (s,t)) (fun _ _ => le_rfl)
    exact Nat.add_le_add_right (Nat.add_le_add removedPaid
      (MeasuredDirectDemandClosure.packedChecks_paid A D (residualFlags mask).1)) 2

end DirectedFlowCutGap.StoredCorridorMaskEvaluation
