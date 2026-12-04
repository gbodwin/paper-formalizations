import DirectedFlowCutGap.MeasuredDirectDemandClosure
import DirectedFlowCutGap.RationalExactEdgeOracle

namespace DirectedFlowCutGap.StoredCorridorClosure

open BinaryFractionalWalkOracle (Adjacency)
open RationalExactEdgeOracle (Edge corridorFeasible)
open MeasuredDirectDemandMask (table table_cell tableBudget table_paid)
open MeasuredDirectDemandClosure (packedChecks packedChecksBudget)

private def mask {n : ℕ} (cut : Finset (Edge n)) : Adjacency n × ℕ :=
  table fun s t => (decide ((s,t) ∈ cut), 2)

private theorem mask_value {n : ℕ} (cut : Finset (Edge n)) :
    (mask cut).1 = DirectDemandWire.mask cut := by
  apply Vector.ext
  intro s hs
  apply Vector.ext
  intro t ht
  rw [mask, table_cell _ ⟨s,hs⟩ ⟨t,ht⟩]
  simp [DirectDemandWire.mask]

def check {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (cut : Finset (Edge n)) : Bool × ℕ :=
  if D.isEmpty then (true, 1) else
    let removed := mask cut
    let audited := packedChecks A D removed.1
    (audited.1, removed.2 + audited.2 + 2)

theorem check_value {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (cut : Finset (Edge n)) :
    (check A D cut).1 = corridorFeasible A D cut := by
  apply Bool.eq_iff_iff.mpr
  rw [RationalExactEdgeOracle.corridorFeasible_iff]
  cases D with
  | nil => simp [check, IsIntegralEdgeCut]
  | cons first rest =>
    simp only [check, List.isEmpty_cons, Bool.false_eq_true, ite_false, mask_value,
      MeasuredDirectDemandClosure.packedChecks_value, MeasuredDirectDemandClosure.checks_value]

def checkBudget (n demands : ℕ) : ℕ :=
  tableBudget n 2 + packedChecksBudget n demands + 2

theorem check_paid {n : ℕ} (A : Adjacency n) (D : List (Edge n)) (cut : Finset (Edge n)) :
    (check A D cut).2 ≤ checkBudget n D.length := by
  unfold check
  split
  · unfold checkBudget
    omega
  · have maskPaid : (mask cut).2 ≤ tableBudget n 2 :=
      table_paid (fun s t => (decide ((s,t) ∈ cut), 2)) (fun _ _ => le_rfl)
    exact Nat.add_le_add_right (Nat.add_le_add maskPaid
      (MeasuredDirectDemandClosure.packedChecks_paid A D (mask cut).1)) 2

end DirectedFlowCutGap.StoredCorridorClosure
