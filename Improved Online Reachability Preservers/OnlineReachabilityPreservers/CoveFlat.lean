import OnlineReachabilityPreservers.CoveSplit

/-! Trim the separated blocks to a common length at any cutoff from six up. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Cove
open Finset Detour HalfCrossing Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p W M k b h r : ℕ} {rows src sel : Family n p}
theorem trim (ss : ∀ i, (rows i).Nodup) (hp : 0 < p) (long : p ≤ M) (cap : mass rows ≤ M)
    (T : Fin p → Finset (Fin n)) (incl : ∀ i, T i ⊆ (rows i).toFinset)
    (share : M ≤ r * ∑ i, (T i).card)
    (legal : HalfBridgeFree (Before (marked rows (M/p) T)) k) :
    Flat n p k M (8*r^2) := by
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
  have upper : (∑ j, (pieces j).length) ≤ M :=
    (sum_le_sum fun j _ => (inside j).length_le).trans
      ((splitListPaths_size rows ss W).trans_le cap)
  have bound := blockIndex_card_precise (fun i => (rows i).toFinset) pos
  simp only [Fintype.card_fin,List.toFinset_card_of_nodup (ss _)] at bound
  change Fintype.card (ListBlockIndex rows W) ≤ p + mass rows / W at bound
  have slots : Fintype.card (ListBlockIndex rows W)*W ≤ 2*M := by
    refine (Nat.mul_le_mul_right W bound).trans ?_
    rw [Nat.add_mul]
    have a : p*W ≤ M := Nat.mul_div_le M p
    have b := Nat.div_mul_le_self (mass rows) W
    omega
  have supply : M ≤ 2*(p*W) := by
    have a : M < p*(W+1) := Nat.lt_mul_div_succ M hp
    have b := Nat.le_mul_of_pos_right p pos
    rw [mul_add,mul_one] at a
    omega
  rw [← total] at share
  have pr := Nat.pos_of_mul_pos_right ((hp.trans_le long).trans_le share)
  obtain ⟨q,fit,e,h,ph,big,keep⟩ := capacity_sample (p := p) (fun j => (pieces j).length)
    pos (Nat.mul_pos (by decide : 0 < 2) pr)
    (slots.trans ((Nat.mul_le_mul_left 2 share).trans_eq (mul_assoc 2 r _).symm))
    (fun j => (inside j).length_le.trans (localPathBlock_length _ (ss _) pos _))
    (upper.trans supply)
  have low : M ≤ 8*r^2*(q*h) := by
    exact share.trans ((Nat.mul_le_mul_left r keep).trans_eq (by ring))
  have pq := Nat.pos_of_mul_pos_right (Nat.pos_of_mul_pos_left ((hp.trans_le long).trans_le low))
  have allowed : HalfBridgeFree (Before (fun i => pieces (e i))) k := by
    intro d le b early
    exact legal le (b.mapPaths e e.injective (fun _ _ _ step => step)) (e.strictMono early)
  exact ⟨n,le_rfl,q,fit,h,pq,ph,low,shorten (fun i => simple (e i)) allowed big⟩

theorem Apart.flat (ok : Apart src (M/p) k (fun i => (sel i).toFinset))
    (ss : ∀ i, (src i).Nodup) (free : HalfBridgeFree (Before src) k) (lo : 6 ≤ k)
    (sub : ∀ i, (sel i).Sublist (src i))
    (hp : 0 < p) (long : p ≤ M) (cap : mass src ≤ M) (share : M ≤ r * mass sel) :
    Flat n p k M (8*r^2) := by
  apply trim ss hp long cap (fun i => (sel i).toFinset)
    (fun i _ m => List.mem_toFinset.mpr ((sub i).subset (List.mem_toFinset.mp m)))
    _ (ok.split ss free lo)
  simpa only [mass,List.toFinset_card_of_nodup ((sub _).nodup (ss _))] using share

end OnlineReachabilityPreservers.Cove
