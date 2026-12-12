import OnlineReachabilityPreservers.ForkCore
import OnlineReachabilityPreservers.DiamondHalf

/-! Convert safe marked blocks at one width into a bounded-length family within the row budget. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Fork
open Finset MixedBlock
local notation "Before" => SourceAudit.BeforeIn
variable {n p W A M k : ℕ} {rows : Fin p → List (Fin n)}

theorem trim (ss : ∀ i, (rows i).Nodup)
    (hp : 0<p) (budget : M ≤ p*W) (long : p ≤ M) (wide : M/p ≤ W)
    (upper : (∑ i, (rows i).length) ≤ M)
    (T : Fin p → Finset (Fin n)) (sub : ∀ i, T i ⊆ (rows i).toFinset)
    (enough : 2*M ≤ A * ∑ i, (T i).card) (ok : BridgeFree (Before (marked rows W T)) k) :
    ∃ q ≤ p, ∃ out : Fin q → List (Fin n),
      (∀ i, (out i).Nodup) ∧ BridgeFree (Before out) k ∧
      M ≤ A*(∑ i, (out i).length) ∧ (∑ i, (out i).length) ≤ M ∧
      ∀ i, (out i).length ≤ W := by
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
  have legal : BridgeFree (Before out) k := by
    intro d hd
    exact ⟨fun b => (ok hd).false (b.mapPaths e e.injective (fun _ _ _ h => h))⟩
  refine ⟨q,fit,out,fun i => nd (e i),legal,?_,?_,
    fun i => (below (e i)).length_le.trans (localPathBlock_length _ (ss (e i).fst) pos _)⟩
  · rw [total] at big
    have t := enough.trans (Nat.mul_le_mul_left A big)
    rw [mul_left_comm A 2] at t
    exact Nat.le_of_mul_le_mul_left t (by decide)
  apply le.trans
  rw [total]
  exact (sum_le_sum fun i _ => (card_le_card (sub i)).trans (List.toFinset_card_le _)).trans upper

end OnlineReachabilityPreservers.Detour.Fork
