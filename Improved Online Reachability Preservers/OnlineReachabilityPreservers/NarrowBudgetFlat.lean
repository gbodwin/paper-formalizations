import OnlineReachabilityPreservers.NarrowBudgetSplit
import OnlineReachabilityPreservers.EnvelopeUpdate

/-! At small path budgets, equal positive lengths suffice without
decreasing the cutoff. The proof applies to all half cutoffs from six. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.NarrowBudget
open Finset OrderedExpansion Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p k h R : ℕ} {rows : Family n p}

def reserveCost (h : ℕ) := 2 * ((4*h)^2 * (4*h)^2)
def price (k : ℕ) := 2 * reserveCost (k-4)

/-- This dichotomy also applies outside the small-budget region. -/
theorem prepare (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (large : 6 ≤ k) (hn : 0 < n) (hp : 0 < p) (long : p ≤ mass rows) :
    Small n p (mass rows) (price k*72) ∨ Flat n p k (mass rows) (8*price k^2) := by
  let h := k-4
  have pos : 0 < h := by unfold h; omega
  have eq : h+4 = k := by unfold h; omega
  obtain ⟨core,sub,one,ok,_,share⟩ := prune_ordered_indices ss (by omega : 3 ≤ k) free
  have nd (i) := (sub i).nodup (ss i)
  obtain ⟨a,part,left,first⟩ := reserve_one core nd pos
  obtain ⟨b,inside,right,second⟩ := reserve_one a (fun i => (part i).nodup (nd i)) pos
  have within (i) := (inside i).trans (part i)
  have base : Support core b k := by
    refine ⟨fun i _ _ e => listBefore_of_sublist (nd i) (within i) e,?_,ok⟩
    intro i j x y diff u v w z
    exact one diff ((within i).subset u) ((within j).subset v)
      ((within i).subset w) ((within j).subset z)
  have firstCost : mass rows ≤ 2 * mass core := by unfold mass; exact_mod_cast share
  have keep : mass rows ≤ reserveCost h * mass b := by
    rw [reserveCost,mul_assoc,mul_assoc]
    exact firstCost.trans (Nat.mul_le_mul_left _ (left.trans (Nat.mul_le_mul_left _ right)))
  have result := NarrowBudget.alternative nd part inside first second base eq.le hn hp long
    (sum_le_sum fun i _ => ((within i).trans (sub i)).length_le) keep
  rw [eq] at result
  exact result

def flatLoss (k R : ℕ) := max (8*price k^2) (4*(price k*72*R))

theorem flat (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (large : 6 ≤ k) (hn : 0 < n) (hp : 0 < p) (long : p ≤ mass rows)
    (hr : 0 < R) (room : p^3 ≤ R^4*n^2) :
    Flat n p k (mass rows) (flatLoss k R) := by
  rcases NarrowBudget.prepare ss free large hn hp long with low|even
  · have pos := hp.trans_le long
    have paid := low.linear hr room
    have cost := Nat.pos_of_mul_pos_right (pos.trans_le paid)
    exact (of_full (Cascade.linear hn hp pos cost paid) pos).weaken (le_max_right ..)
  exact even.weaken (le_max_left ..)

end OnlineReachabilityPreservers.NarrowBudget
