import OnlineReachabilityPreservers.ShoreHubFlat
import OnlineReachabilityPreservers.ShoreArms

/-! Many positions without robust arms suffice for equal-length extraction.
The loss depends on the number of labels per bin, not directly on its width. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Shore
open Finset HalfCrossing Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p M g b q h r : ℕ} {src rows : Family n p}

def robustCost (b q h r : ℕ) := hubCost b q (r*armLoss h q)

theorem robust_flat (ss : ∀ i, (src i).Nodup) (free : HalfBridgeFree (Before src) 6)
    (one : Unique src) (hp : 0 < p) (long : p ≤ M) (cap : mass src ≤ M)
    (part : ∀ i, (rows i).Sublist (src i)) (labels : BinLabels src rows (M/p) g b)
    (pb : 0 < b) (pq : 0 < q) (many : M ≤ r*weakMass src rows (M/p) g q h) :
    Flat n p 6 M (Crest.fee (robustCost b q h r)) := by
  classical
  obtain ⟨out,sub,keep,fail⟩ := weak_cut (fun i => (part i).nodup (ss i)) src (M/p) g h pq
  have reduced : BinLabels src out (M/p) g b := by
    obtain ⟨c,prop⟩ := labels
    exact ⟨c,fun i x hx y hy => prop i x ((sub i).subset hx) y ((sub i).subset hy)⟩
  have all : exceptions src out (M/p) g q = mass out := by
    refine sum_congr rfl fun i _ => ?_
    rw [filter_eq_self.mpr (fun x on => fail i x (List.mem_toFinset.mp on)),
      List.toFinset_card_of_nodup (((sub i).trans (part i)).nodup (ss i))]
  exact exceptions_flat ss free one hp long cap (fun i => (sub i).trans (part i)) reduced pb pq
    (r:=r*armLoss h q) (by rw [all,mul_assoc];exact many.trans (Nat.mul_le_mul_left _ keep))

end OnlineReachabilityPreservers.Shore
