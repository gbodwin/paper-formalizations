import OnlineReachabilityPreservers.ZFixedBands

/-! Sample whole pieces under the original budgets. Distinct pieces
of one parent are disjoint, so the marked degree bound still applies. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.FixedReturn
open Finset HalfCrossing Comparison RowBand
local notation "Before" => SourceAudit.BeforeIn
variable {n p M k r d : ℕ} {rows : Family n p} {S : Fin p → Finset (Fin n)}

theorem sample (ss : ∀ i, (rows i).Nodup) (free : HalfBridgeFree (Before rows) k)
    (one : Unique rows) (hp : 0 < p) (long : p ≤ M) (cap : mass rows ≤ M)
    (T : Fin p → Finset (Fin n)) (incl : ∀ i, T i ⊆ (rows i).toFinset)
    (share : M ≤ r * ∑ i, (T i).card)
    (quiet : ∀ i x, x ∈ T i → ¬ Cross rows (M/p) i x (k-4))
    (spread : Spread S M d) (sub : ∀ i, T i ⊆ S i) :
    Clean n p k M (charge d (8*r^2)) := by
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
  have legal : HalfBridgeFree (Before pieces) k :=
    HalfCrossing.split ss one free (by omega) quiet
  have supply : M ≤ 2*(p*W) := by
    have a : M < p*(W+1) := Nat.lt_mul_div_succ M hp
    have b := Nat.le_mul_of_pos_right p pos
    rw [mul_add,mul_one] at a
    omega
  rw [← total] at share
  have pr := Nat.pos_of_mul_pos_right ((hp.trans_le long).trans_le share)
  obtain ⟨q,fit,e,h,_,big,keep⟩ := capacity_sample (p := p) (fun j => (pieces j).length)
    pos (Nat.mul_pos (by decide : 0 < 2) pr)
    (slots.trans ((Nat.mul_le_mul_left 2 share).trans_eq (mul_assoc 2 r _).symm))
    (fun j => (inside j).length_le.trans (localPathBlock_length _ (ss _) pos _))
    (upper.trans supply)
  have low : M ≤ 8*r^2*(q*h) := by
    exact share.trans ((Nat.mul_le_mul_left r keep).trans_eq (by ring))
  have allowed : HalfBridgeFree (Before (fun i => pieces (e i))) k := by
    intro d le b early
    exact legal le (b.mapPaths e e.injective (fun _ _ _ step => step)) (e.strictMono early)
  let paths (i : Fin q) := pieces (e i)
  have enough : M ≤ 8*r^2*mass paths := by
    have hle : q*h ≤ mass paths := by
      simpa [mass,paths] using sum_le_sum (s := univ) (fun i _ => big i)
    exact low.trans (Nat.mul_le_mul_left _ hle)
  refine regular (fun i => simple (e i)) allowed fit (hp.trans_le long) enough
    (W := W) (fun i => (inside (e i)).length_le.trans (localPathBlock_length _ (ss _) pos _))
    (Nat.mul_div_le M p) ?_
  refine inherit_spread spread (fun i => (e i).fst) (fun i x m =>
    sub _ (mem_marked.mp m).2.2) ?_
  intro i j x eq left right
  by_contra ne
  exact splitListPaths_disjoint (e.injective.ne ne) eq
    (List.mem_of_mem_filter left) (List.mem_of_mem_filter right)

end OnlineReachabilityPreservers.FixedReturn
