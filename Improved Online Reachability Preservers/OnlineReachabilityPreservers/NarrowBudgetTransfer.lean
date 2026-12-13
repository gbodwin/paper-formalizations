import OnlineReachabilityPreservers.NarrowBudgetEven

/-! In the small path regime the return count needs only the same
cutoff as the length split. A separate cutoff can still be needed to
control degree copies. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.NarrowBudget
open Finset OrderedExpansion Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p k K h g r R : ℕ} {rows : Family n p}

def transferCost (g h r R : ℕ) :=
  1 + max (2*OrderedExpansion.cost g h*72*R) (rowLoss g h * densityLoss (40*(r+1)))

theorem transfer (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) K)
    (large : 2 ≤ g) (prune : g*(g+1)+1 ≤ K) (volume : h+4 ≤ K) (pos : 0 < h)
    (range : k ≤ 2*g+6) (fit : k ≤ g+r+4) (size : 2 ≤ k)
    (base : k ≤ h+4) (budget : r+k ≤ h+6) (hn : 0 < n) (hp : 0 < p)
    (positive : 0 < mass rows) (hr : 0 < R) (room : p^3 ≤ R^4*n^2) :
    Clean n p k (mass rows) (transferCost g h r R) := by
  by_cases long : p ≤ mass rows
  · rcases NarrowBudget.even ss free large prune volume pos hn hp long with low|same
    · have pay := low.linear hr room
      have nonzero := Nat.pos_of_mul_pos_right (positive.trans_le pay)
      exact from_full (Cascade.linear (k:=k) hn hp positive nonzero pay) le_rfl
        ((le_max_left ..).trans (Nat.le_add_left _ _))
    obtain ⟨v,hv,q,hq,out,nd,ok,low,high,caps⟩ :=
      same.clean hn hp positive large range fit size base (by omega : r+k ≤ (h+4)+2)
    refine ⟨v,hv,q,hq,out,nd,ok,low.trans (Nat.mul_le_mul_right _ ?_),high,caps⟩
    exact (le_max_right ..).trans (Nat.le_add_left _ _)
  exact from_full (Cascade.linear (k := k) hn hp positive (by decide : 0 < 1)
    (by omega)) le_rfl (Nat.le_add_right ..)

end OnlineReachabilityPreservers.NarrowBudget
