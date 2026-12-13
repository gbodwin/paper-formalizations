import OnlineReachabilityPreservers.WideBudgetPower
import OnlineReachabilityPreservers.InteriorHalf

/-! Lemma 23 at the starting averages on a range of path counts.
The hypotheses on n and p do not depend on the unknown maximum. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.WideBudget
open Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p h k M : ℕ}

/-- Four caps at the input means, with both budgets and a two-sided
mass estimate. The Boolean chooses the paper's half or full convention. -/
def Clean (half : Bool) (n p k M : ℕ) :=
  ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v),
    (∀ i, (out i).Nodup) ∧ localOrderAdmissible half k out ∧
    M ≤ 294*(∑ i, (out i).length) ∧ (∑ i, (out i).length) ≤ M ∧
    frozenListCaps n p M out

theorem of_box {half : Bool} (rows : Fin p → List (Fin n))
    (ss : ∀ i, (rows i).Nodup) (ok : HalfBridgeFree (Before rows) k)
    (two : 2 ≤ k) (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) (room : LiftedPowerRange n p (∑ i, (rows i).length)) :
    Clean half n p k (∑ i, (rows i).length) := by
  obtain ⟨v,hv,q,hq,out,nd,all,le,ub,caps⟩ :=
    regularization_list_half_full_all_of_lifted_power_range rows ss ok two hn hp dense long room
  refine ⟨v,hv,q,hq,out,nd,?_,by omega,ub,caps⟩
  cases half
  · exact all k
  exact (all k).halfFree

/-- For the half convention write k = h+4. -/
def HalfRange (n p h : ℕ) :=
  11*n*(h+6) ≤ p ∧ (10000*(h-1))^15*n^25 ≤ p^18

theorem half (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (ok : HalfBridgeFree (Before rows) (h+4)) (large : 2 ≤ h)
    (hn : 0 < n) (hp : 0 < p) (room : HalfRange n p h)
    (long : p ≤ ∑ i, (rows i).length) :
    Clean true n p (h+4) (∑ i, (rows i).length) := by
  have dense := room.1.trans long
  rcases fourth (M := ∑ i, (rows i).length) room.2 with fit | high
  · exact of_box rows ss ok (by omega) hn hp (by
      have := Nat.mul_le_mul_left (11*n) (show 1 ≤ h+6 by omega)
      omega) long fit
  exact Detour.Interior.regularization_list_frozen_half_interior rows ss large ok hn hp dense long high

end OnlineReachabilityPreservers.WideBudget
