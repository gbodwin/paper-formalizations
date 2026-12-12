import OnlineReachabilityPreservers.DiamondSelect
import OnlineReachabilityPreservers.DiamondHalf

/-! Convert safe marked blocks at one width into four output caps. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour
open Finset MixedBlock
local notation "Before" => SourceAudit.BeforeIn
variable {n p W B M : ℕ} {rows : Fin p → List (Fin n)}

theorem diamond_trim (ss : ∀ i, (rows i).Nodup)
    (hp : 0<p) (budget : M ≤ p*W) (long : p ≤ M) (wide : M/p ≤ W)
    (cost : p*W ≤ B*M) (upper : (∑ i, (rows i).length) ≤ M)
    (T : Fin p → Finset (Fin n)) (sub : ∀ i, T i ⊆ (rows i).toFinset)
    (enough : M ≤ 12800 * ∑ i, (T i).card) (ok : HalfBridgeFree (Before (marked rows W T)) 6) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ HalfBridgeFree (Before clean) 6 ∧
      M ≤ diamondRootLoss B*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  let J := ListBlockIndex rows W
  let pieces := marked rows W T
  have pos := (Nat.div_pos long hp).trans_le wide
  have total : (∑ j, (pieces j).length) = ∑ i, (T i).card := by
    change (∑ j : Σ i : Fin p, Fin (blockCount (rows i).toFinset W), (pieces j).length) = _
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => mass _ (ss i) _ (sub i) _
  have room : Fintype.card J * W ≤ 2*p*W := by
    rw [← smul_eq_mul,← card_univ,← sum_const]
    change (∑ _ : Σ i : Fin p, Fin (blockCount (rows i).toFinset W), W) ≤ _
    rw [Fintype.sum_sigma]
    apply (sum_le_sum (g := fun i => (rows i).length + W) ?_).trans
    · rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin,mul_assoc]
      omega
    intro i _
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,blockCount,
      List.toFinset_card_of_nodup (ss i),add_mul,one_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) le_rfl
  have below (j : J) : (pieces j).Sublist (splitListPaths rows W j) := List.filter_sublist
  have count := Nat.le_of_mul_le_mul_right room pos
  obtain ⟨q,fit,e,big,le⟩ := half_selection pieces count
  let out (i) := pieces (e i)
  have nd (j : J) := (below j).nodup (List.filter_sublist.nodup (ss j.fst))
  have legal : HalfBridgeFree (Before out) 6 := by
    intro k hk b early
    exact ok hk (b.mapPaths e e.injective (fun _ _ _ h => h)) (e.strictMono early)
  have gain : M ≤ 25600*∑ i, (out i).length := by
    rw [total] at big
    unfold out
    omega
  have small : (∑ i, (out i).length) ≤ M := by
    apply le.trans
    rw [total]
    exact (sum_le_sum fun i _ => (card_le_card (sub i)).trans (List.toFinset_card_le _)).trans upper
  have nonzero : 0 < ∑ i, (out i).length := by omega
  obtain ⟨v,hv,u,hu,clean,simple,free,lower,cap,caps⟩ :=
    regularization_list_output_average_half_six_sqrt_log_capped (D := W) out
      (fun i => nd (e i)) legal nonzero
      (fun i => (below (e i)).length_le.trans (localPathBlock_length _ (ss (e i).fst) pos _))
  refine ⟨v,hv,u,hu.trans fit,clean,simple,free,?_,cap.trans small,caps⟩
  apply gain.trans
  apply (Nat.mul_le_mul_left _ lower).trans
  rw [← mul_assoc]
  exact Nat.mul_le_mul_right _ (diamond_ratio cost fit gain)

end OnlineReachabilityPreservers.Detour
