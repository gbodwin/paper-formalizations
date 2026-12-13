import OnlineReachabilityPreservers.OrderedDensity

/-! Two independent cutoff budgets. One pays for the short cycles
and the other for the two reversals in a collision of routes. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.OrderedExpansion
open Finset Detour
local notation "Before" => SourceAudit.BeforeIn
variable {n p h k W : ℕ} {rows mid kept : Fin p → List (Fin n)}
  {i j a b c d : Fin p} {x y z t u v : Fin n}
open Comparison RowBand TerminalCut
variable {g r K C M d : ℕ}

theorem from_full (out : Cascade.Output n p K M C) (le : k ≤ K) (more : C ≤ d) :
    Clean n p k M d := by
  obtain ⟨v,hv,q,hq,rows,nd,free,lo,hi,caps⟩ := out.weaken more
  exact ⟨v,hv,q,hq,rows,nd,fun _ h => free.halfFree (h.trans le),lo,hi,caps⟩

theorem Uniform.clean (out : Uniform n p K g M C)
    (hn : 0 < n) (hp : 0 < p) (pos : 0 < M) (large : 2 ≤ g)
    (range : k ≤ 2*g+6) (fit : k ≤ g+r+4) (size : 2 ≤ k)
    (base : k ≤ K) (budget : r+k ≤ K+2) :
    Clean n p k M (C * densityLoss (40*(r+1))) := by
  obtain ⟨q,pq,paths,ss,free,safe,low,high,same⟩ := out
  have good := Nat.pos_of_mul_pos_left (pos.trans_le low)
  by_cases dense : n ≤ mass paths
  · have deg : UpperDegree paths k (40*(r+1)) := by
      refine upper_degree (C := 1 * (4*(r+1)) * 5) hn dense ?_ (by omega)
      intro D pd
      exact budgeted (c := 1) (t := r) ss (fun _ => List.Sublist.refl _) (by rw [one_mul])
        free safe range fit base budget (by omega) (by omega) pd
    obtain ⟨v,hv,a,ha,z,nd,ok,keep,cap,caps⟩ := regular good deg same
    exact ⟨v,hv,a,ha.trans pq,z,nd,ok,low.trans
      ((Nat.mul_le_mul_left _ keep).trans_eq (mul_assoc ..).symm),cap.trans high,caps⟩
  have cost : 0 < C := Nat.pos_of_mul_pos_right (pos.trans_le low)
  have small := low.trans (Nat.mul_le_mul_left C (show mass paths ≤ max n p by omega))
  exact from_full (Cascade.linear (k := k) hn hp pos cost small) le_rfl
    (Nat.le_mul_of_pos_right _ (Nat.mul_pos (by positivity) (Nat.mul_pos (by decide) (Nat.mul_pos (by decide) (Nat.succ_pos _)))))

def transferLoss (g h r : ℕ) :=
  1 + max (fullLoss g h) (rowLoss g h * densityLoss (40*(r+1)))

theorem transfer (ss : ∀ i, (rows i).Nodup)
    (free : HalfBridgeFree (Before rows) K) (large : 2 ≤ g)
    (prune : g*(g+1)+1 ≤ K) (volume : 2*h+6 ≤ K) (pos : 0 < h)
    (range : k ≤ 2*g+6) (fit : k ≤ g+r+4) (size : 2 ≤ k)
    (base : k ≤ h+4) (budget : r+k ≤ h+6)
    (hn : 0 < n) (hp : 0 < p) (positive : 0 < mass rows) :
    Clean n p k (mass rows) (transferLoss g h r) := by
  by_cases long : p ≤ mass rows
  · rcases prepare ss free large prune volume pos hn hp long with full|even
    · exact from_full full base ((le_max_left ..).trans (Nat.le_add_left _ _))
    obtain ⟨v,hv,q,hq,out,nd,ok,low,high,caps⟩ :=
      even.clean hn hp positive large range fit size base (by omega : r+k ≤ (h+4)+2)
    refine ⟨v,hv,q,hq,out,nd,ok,low.trans (Nat.mul_le_mul_right _ ?_),high,caps⟩
    exact (le_max_right ..).trans (Nat.le_add_left _ _)
  exact from_full (Cascade.linear (k := k) hn hp positive (by decide : 0 < 1)
    (by omega)) le_rfl (Nat.le_add_right ..)

end OnlineReachabilityPreservers.OrderedExpansion
