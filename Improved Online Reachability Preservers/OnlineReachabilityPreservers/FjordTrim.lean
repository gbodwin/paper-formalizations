import OnlineReachabilityPreservers.FjordPartition
import OnlineReachabilityPreservers.RiverChoice
import OnlineReachabilityPreservers.RiverSplit

/-! One fixed width works after opposite intersections and triangles are removed. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Fjord
open River Finset MixedBlock
local notation "Before" => SourceAudit.BeforeIn
variable {n p : ℕ}

theorem trim (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ rows i → x ∈ rows j →
      y ∈ rows i → y ∈ rows j → x = y)
    (safe : NoDirectedComparisonTriangle rows) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ ∑ i, (rows i).length)
    (long : p ≤ ∑ i, (rows i).length) :
    let M := ∑ i, (rows i).length
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 8 ∧
      M ≤ 1152*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  intro M
  let W := M/p
  have pos : 0 < W := Nat.div_pos long hp
  obtain ⟨T,sub,share,side⟩ := Fjord.third ss (@unique) safe free W
  let pieces := marked rows W T
  have inside (j) : (pieces j).Sublist (splitListPaths rows W j) := List.filter_sublist
  have simple (j) : (pieces j).Nodup := (inside j).nodup (List.filter_sublist.nodup (ss _))
  have total : (∑ j, (pieces j).length) = ∑ i, (T i).card := by
    change (∑ j : Σ i : Fin p, Fin (blockCount (rows i).toFinset W),
      (pieces j).length) = _
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => MixedBlock.mass _ (ss i) _ (sub i) W
  have upper : (∑ j, (pieces j).length) ≤ M :=
    (sum_le_sum fun j _ => (inside j).length_le).trans_eq (splitListPaths_size rows ss W)
  rw [← total] at share
  have slots : Fintype.card (ListBlockIndex rows W)*W ≤ 2*M := by
    have bound := blockIndex_card_precise (fun i => (rows i).toFinset) pos
    simp only [Fintype.card_fin,List.toFinset_card_of_nodup (ss _)] at bound
    refine (Nat.mul_le_mul_right W bound).trans ?_
    rw [Nat.add_mul]
    change p*W + M/W*W ≤ 2*M
    have a : p*W ≤ M := Nat.mul_div_le M p
    have b := Nat.div_mul_le_self M W
    omega
  exact fullEight_capacity_trim (r := 3) pieces simple side
    hn hp dense long le_rfl (by decide : 0 < 6)
    (slots.trans (by unfold M; omega))
    (fun j => (inside j).length_le.trans (localPathBlock_length _ (ss _) pos _)) share upper

end OnlineReachabilityPreservers.Fjord
