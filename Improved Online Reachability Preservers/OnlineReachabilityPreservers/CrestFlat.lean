import OnlineReachabilityPreservers.CrestSample
import OnlineReachabilityPreservers.CoveBoundary

/-! Apply the numerical estimate to arbitrary half-free pieces, then
to positions marked on the original grid. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Crest
open Finset Comparison RowBand HalfCrossing
local notation "Before" => SourceAudit.BeforeIn
variable {n p k M c b W r : ℕ} {rows : Family n p}

theorem flat {J : Type*} [Fintype J] [LinearOrder J] (pieces : J → List (Fin n))
    (ss : ∀ j, (pieces j).Nodup) (ok : HalfBridgeFree (Before pieces) k)
    (pm : 0 < M) (pb : 0 < b) (slots : Fintype.card J ≤ c*p)
    (room : Fintype.card J * W ≤ b * ∑ j, (pieces j).length)
    (cap : ∀ j, (pieces j).length ≤ W) (low : M ≤ r * ∑ j, (pieces j).length) :
    Flat n p k M (r * Crest.loss c b) := by
  obtain ⟨q,fit,e,h,pq,ph,big,keep⟩ := sample (fun j => (pieces j).length)
    pb slots room cap (Nat.pos_of_mul_pos_left (pm.trans_le low))
  have allowed : HalfBridgeFree (Before (fun i => pieces (e i))) k := by
    intro d le u early
    exact ok le (u.mapPaths e e.injective (fun _ _ _ step => step)) (e.strictMono early)
  exact ⟨n,le_rfl,q,fit,h,pq,ph,by rw [mul_assoc]; exact low.trans (Nat.mul_le_mul_left _ keep),
    shorten (fun i => ss (e i)) allowed big⟩

def fee (r : ℕ) := r * Crest.loss 3 (2*r)

theorem trim (ss : ∀ i, (rows i).Nodup) (hp : 0 < p) (long : p ≤ M) (cap : mass rows ≤ M)
    (T : Fin p → Finset (Fin n)) (incl : ∀ i, T i ⊆ (rows i).toFinset)
    (share : M ≤ r * ∑ i, (T i).card)
    (legal : HalfBridgeFree (Before (marked rows (M/p) T)) k) :
    Flat n p k M (fee r) := by
  let W := M/p
  have pos : 0 < W := Nat.div_pos long hp
  let pieces := marked rows W T
  have inside (j) : (pieces j).Sublist (splitListPaths rows W j) := List.filter_sublist
  have simple (j) : (pieces j).Nodup := (inside j).nodup (List.filter_sublist.nodup (ss _))
  have total : (∑ j, (pieces j).length) = ∑ i, (T i).card := by
    change (∑ j : Σ i : Fin p, Fin (blockCount (rows i).toFinset W),
      (pieces j).length) = _
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => MixedBlock.mass _ (ss i) _ (incl i) W
  have bound := blockIndex_card_precise (fun i => (rows i).toFinset) pos
  simp only [Fintype.card_fin,List.toFinset_card_of_nodup (ss _)] at bound
  change Fintype.card (ListBlockIndex rows W) ≤ p + mass rows / W at bound
  have spare := Nat.div_mul_le_self (mass rows) W
  have slots : Fintype.card (ListBlockIndex rows W)*W ≤ 2*M := by
    refine (Nat.mul_le_mul_right W bound).trans ?_
    rw [Nat.add_mul]
    have : p*W ≤ M := Nat.mul_div_le M p
    omega
  have supply : M ≤ 2*p*W := by
    have a : M < p*(W+1) := Nat.lt_mul_div_succ M hp
    have b := Nat.le_mul_of_pos_right p pos
    rw [mul_add,mul_one] at a
    rw [mul_assoc]
    omega
  have count : mass rows / W ≤ 2*p :=
    Nat.le_of_mul_le_mul_right (spare.trans (cap.trans supply)) pos
  rw [← total] at share
  have pr := Nat.pos_of_mul_pos_right ((hp.trans_le long).trans_le share)
  exact flat pieces simple legal (hp.trans_le long) (Nat.mul_pos (by decide : 0 < 2) pr)
    (by omega)
    (slots.trans ((Nat.mul_le_mul_left 2 share).trans_eq (mul_assoc 2 r _).symm))
    (fun j => (inside j).length_le.trans (localPathBlock_length _ (ss _) pos _)) share

end OnlineReachabilityPreservers.Crest
