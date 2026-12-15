import OnlineReachabilityPreservers.CrestPersistence

/-! The logarithmic extraction also improves the earlier distance-band
test, with exactly the same hypothesis on the successive restrictions. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Crest
open Finset Comparison RowBand Cove
local notation "Before" => SourceAudit.BeforeIn
variable {n p M k b r : ℕ} {rows src : Family n p}

def bandsCost (k b r : ℕ) := r * (3^b * (4*(b*(k-4))))

theorem bands (ss : ∀ i, (src i).Nodup) (ok : HalfBridgeFree (Before src) k)
    (lo : 6 ≤ k) (hp : 0 < p) (long : p ≤ M) (cap : mass src ≤ M) (pb : 0 < b)
    (share : M ≤ r * mass (thin src (M/p) k b)) :
    Flat n p k M (Crest.fee (bandsCost k b r)) := by
  obtain ⟨_,_,c⟩ := thin_cover ss (M/p) k b
  obtain ⟨active,kept,back,sub,pay,apart⟩ := c.select ss (Nat.mul_pos pb (by omega))
  have simple (i) := (back i).nodup (ss i)
  have valid := localOrderAdmissible_of_sublist (half:=true) ss back ok
  refine Crest.trim simple hp long ((sum_le_sum fun i _ => (back i).length_le).trans cap)
    (fun i => (kept i).toFinset) (fun i _ on => List.mem_toFinset.mpr
      ((sub i).subset (List.mem_toFinset.mp on))) ?_ (apart.split simple valid lo)
  simp only [List.toFinset_card_of_nodup ((sub _).nodup (simple _)),bandsCost]
  rw [mul_assoc r]
  exact share.trans (Nat.mul_le_mul_left r pay)

theorem distance (ss : ∀ i, (rows i).Nodup) (ok : HalfBridgeFree (Before rows) k)
    (lo : 6 ≤ k) (hp : 0 < p) (long : p ≤ mass rows) (pb : 0 < b)
    (test : ¬ Cove.Persistent rows k b r) :
    Flat n p k (mass rows) (Crest.fee (bandsCost k b r)) := by
  by_contra fail
  apply test
  intro src sub d pd
  let W := mass rows/p
  let A := Cove.peel src W k b
  have step (j) : r*mass (A j) < r*mass (A (j+1)) + mass rows := by
    have inc i := (earlier src W k b j i).trans (sub i)
    have small : r*mass (thin (A j) W k b) < mass rows := by
      by_contra! high
      exact fail (bands (fun i => (inc i).nodup (ss i))
        (localOrderAdmissible_of_sublist (half:=true) ss inc ok) lo hp long
        (sum_le_sum fun i _ => (inc i).length_le) pb high)
    unfold A at *
    rw [balance src W k b j,mul_add]
    exact Nat.add_lt_add_left small _
  have bound (j) : r*mass src ≤ r*mass (A j) + j*mass rows := by
    induction j with
    | zero => simp [A,Cove.peel]
    | succ j ih => have := step j; rw [Nat.succ_mul]; omega
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero pd.ne'
  change r*mass src < r*mass (A (j+1)) + j.succ*mass rows
  rw [Nat.succ_mul]
  have := bound j
  have pay := step j
  omega

end OnlineReachabilityPreservers.Crest
