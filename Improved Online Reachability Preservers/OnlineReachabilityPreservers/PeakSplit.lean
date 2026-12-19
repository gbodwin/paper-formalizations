import OnlineReachabilityPreservers.PeakLedger
import OnlineReachabilityPreservers.CragCleaning

/-! Quantitative splitting at any prescribed width. The same offset works
on every row. No assumptions on the lengths or on the return distribution. -/
set_option autoImplicit false
noncomputable section
namespace OnlineReachabilityPreservers.PeakCount
open Finset HalfCrossing
open scoped Classical
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ} {rows : Fin p → List (Fin n)}

open scoped Sigma.Lex
variable {W : ℕ} {r : Fin W}

open Comparison

/-- Start from a linear family. We charge one per original position,
two times the width per vertex, and a square root depending on the
missing ordered comparisons. The cost on the left is in units of W. -/
theorem split (nd : ∀ i, (rows i).Nodup) (one : Unique rows)
    (free : HalfBridgeFree (Before rows) 6) (pos : 0 < W) :
    ∃ r : Fin W,
      (∀ j, (pieces rows r j).Nodup ∧ (pieces rows r j).Sublist (rows j.fst) ∧
        (pieces rows r j).length ≤ W) ∧
      HalfBridgeFree (Before (pieces rows r)) 6 ∧
      Fintype.card (Slot rows r)*W ≤ mass rows + 2*p*W ∧
      (∑ j, (pieces rows r j).length) ≤ mass rows ∧
      W*(mass rows - ∑ j, (pieces rows r j).length) ≤
        2*n*W + mass rows + Nat.sqrt (2*n*(missed rows).card) := by
  obtain ⟨r,h⟩ := select nd one free pos
  refine ⟨r,fun j => ⟨List.filter_sublist.nodup (nd _),List.filter_sublist,width rows r nd j⟩,
    legal nd one free r,slots rows r,?_,?_⟩
  · unfold mass
    exact (Nat.le_add_right ..).trans_eq (ledger nd r)
  unfold mass
  rw [show (∑ i, (rows i).length) - ∑ j, (pieces rows r j).length =
    ∑ i, (lost rows r i).card by rw [← ledger nd r,Nat.add_sub_cancel_left]]
  exact h

/-- Every simple family has such a split after taking a linear
restriction retaining at least one half. -/
theorem split_any (nd : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) 6) (pos : 0 < W) :
    ∃ src, Crag.Repair rows src ∧ ∃ r : Fin W,
      (∀ j, (pieces src r j).Nodup ∧ (pieces src r j).Sublist (rows j.fst) ∧
        (pieces src r j).length ≤ W) ∧
      HalfBridgeFree (Before (pieces src r)) 6 ∧
      Fintype.card (Slot src r)*W ≤ mass rows + 2*p*W ∧
      (∑ j, (pieces src r j).length) ≤ mass rows ∧
      W*(mass rows - 2*∑ j, (pieces src r j).length) ≤
        2*(2*n*W + mass rows + Nat.sqrt (2*n*(missed src).card)) := by
  obtain ⟨src,fix⟩ := Crag.exists_repair nd free
  have ss i := (fix.1 i).nodup (nd i)
  have ok := localOrderAdmissible_of_sublist (half := true) nd fix.1 free
  have small : mass src ≤ mass rows := sum_le_sum fun i _ => (fix.1 i).length_le
  obtain ⟨r,lists,allowed,count,upper,pay⟩ := split ss fix.2.1 ok pos
  refine ⟨src,fix,r,fun j => ⟨(lists j).1,(lists j).2.1.trans (fix.1 _),(lists j).2.2⟩,allowed,
    count.trans (Nat.add_le_add_right small _),upper.trans small,?_⟩
  have credit := fix.2.2
  calc
    _ ≤ W*(2*(mass src - ∑ j, (pieces src r j).length)) := Nat.mul_le_mul_left _ (by omega)
    _ = 2*(W*(mass src - ∑ j, (pieces src r j).length)) := mul_left_comm ..
    _ ≤ _ := Nat.mul_le_mul_left _ (pay.trans (by omega))

end OnlineReachabilityPreservers.PeakCount
