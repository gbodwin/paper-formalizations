import OnlineReachabilityPreservers.SynchronizedFullCleaning

/-! With width four times the input average, at most a quarter of the
remaining mass need be sacrificed to fit the original row budget. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Detour.Ledger
open Finset
open scoped Sigma.Lex
local notation "Before" => SourceAudit.BeforeIn
variable {n p M k : ℕ}

theorem trim {rows : Fin p → List (Fin n)} (ss : ∀ i, (rows i).Nodup)
    (hn : 0 < n) (hp : 0 < p) (dense : 8*n ≤ M) (long : p ≤ M)
    (upper : (∑ i, (rows i).length) ≤ M) (room : 3*M ≤ p*(4*M/p))
    (pieces : ListBlockIndex rows (4*M/p) → List (Fin n))
    (nd : ∀ j, (pieces j).Nodup) (free : BridgeFree (Before pieces) k)
    (width : ∀ j, (pieces j).length ≤ 4*M/p)
    (cap : (∑ j, (pieces j).length) ≤ M) (gain : 9*M ≤ 10*∑ j, (pieces j).length) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) k ∧
      M ≤ 16*(∑ i, (clean i).length) ∧ (∑ i, (clean i).length) ≤ M ∧
      frozenListCaps n p M clean := by
  classical
  let W := 4*M/p
  let J := ListBlockIndex rows W
  have pos : 0 < W := Nat.div_pos (by omega) hp
  have slots : Fintype.card J * W ≤ M+p*W := by
    rw [← smul_eq_mul,← card_univ,← sum_const]
    change (∑ _ : Σ i : Fin p, Fin (blockCount (rows i).toFinset W), W) ≤ _
    rw [Fintype.sum_sigma]
    apply (sum_le_sum (g := fun i => (rows i).length + W) ?_).trans
    · rw [sum_add_distrib,sum_const,smul_eq_mul,card_univ,Fintype.card_fin]
      omega
    intro i _
    rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,blockCount,
      List.toFinset_card_of_nodup (ss i),add_mul,one_mul]
    exact Nat.add_le_add (Nat.div_mul_le_self _ _) le_rfl
  have expansion : 3*(univ : Finset J).card ≤ 4*p := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [card_univ,mul_assoc,mul_assoc]
    change 3*M ≤ p*W at room
    omega
  obtain ⟨B,_,rowFit,rowPaid⟩ := trim_weights_ratio univ (fun i => (pieces i).length)
    (show 3 ≤ 4 by decide) expansion
  let kept (i : B) := pieces i.val
  let T := ∑ i, (kept i).length
  have keptMass : T = ∑ i ∈ B, (pieces i).length := B.sum_coe_sort (fun i => (pieces i).length)
  have massUpper : T ≤ M := by
    rw [keptMass]
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ B) (fun _ _ _ => Nat.zero_le _)).trans cap
  rw [← keptMass] at rowPaid
  have paid : (3/5:ℝ)*M ≤ T := by
    have e : 3*M ≤ 5*T := by omega
    have f : (3:ℝ)*M ≤ 5*(T:ℝ) := by exact_mod_cast e
    linarith
  have legal : BridgeFree (Before kept) k := by
    intro t size
    exact ⟨fun b => (free size).false
      (b.mapPaths Subtype.val Subtype.val_injective (fun _ _ _ step => step))⟩
  exact regularization_list_frozen_full_of_width_capped_rows kept (fun i => nd i.val) legal
    hn hp dense long (by decide) (by simpa only [Fintype.card_coe] using rowFit)
    (fun i => width i.val) massUpper paid (by norm_num)

end OnlineReachabilityPreservers.Detour.Ledger
