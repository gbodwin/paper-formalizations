import OnlineReachabilityPreservers.RiverFrozen

/-! The complementary choice keeps all positions with no crossing
return. Its path budget requires a trim but allows a larger initial share. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.River
open Finset MixedBlock
local notation "Before" => SourceAudit.BeforeIn
variable {n p M W : ℕ} {rows : Fin p → List (Fin n)}

theorem complement (rows : Fin p → List (Fin n)) (ss : ∀ i, (rows i).Nodup) (W : ℕ) :
    ∃ A : Fin p → Finset (Fin n), (∀ i, A i ⊆ (rows i).toFinset) ∧ (∀ i, ∀ x ∈ A i, ¬ Crossing rows W i x) ∧
      (∑ i, (rows i).length) = tally rows W + ∑ i, (A i).card := by
  classical
  let A (i) := (rows i).toFinset.filter fun x => ¬ Crossing rows W i x
  let F (i) := (rows i).toFinset.filter fun x => Crossing rows W i x
  have eq : tally rows W = ∑ i, (F i).card := by
    have mem (i x) : x ∈ F i ↔ i ∈ column rows W x := by
      simp [F,mem_column]
    have same (i) : F i = univ.filter fun x => i ∈ column rows W x := by
      ext x
      simp [mem]
    conv_rhs => arg 2; ext i; rw [same]
    simp only [card_filter]
    rw [sum_comm]
    simp [tally]
  refine ⟨A,fun _ => filter_subset ..,fun _ _ h => (mem_filter.mp h).2,?_⟩
  rw [eq,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [← List.toFinset_card_of_nodup (ss i)]
  exact (card_filter_add_card_filter_not ..).symm

theorem unmarked (ss : ∀ i, (rows i).Nodup) (meet : LinearMeet rows)
    (safe : NoDirectedComparisonTriangle rows) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : 8*n ≤ M) (long : 8*p ≤ M)
    (upper : (∑ i, (rows i).length) ≤ M)
    (gain : 33*M + 50*tally rows (4*M/p) ≤ 50*∑ i, (rows i).length) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ out : Fin q → List (Fin v),
      (∀ i, (out i).Nodup) ∧ BridgeFree (Before out) 8 ∧ M ≤ 512*∑ i, (out i).length ∧
      (∑ i, (out i).length) ≤ M ∧ frozenListCaps n p M out := by
  classical
  let W := 4*M/p
  have pos : 0 < W := Nat.div_pos (by omega) hp
  obtain ⟨T,sub,off,count⟩ := complement rows ss W
  let pieces := marked rows W T
  have inside (j) : (pieces j).Sublist (splitListPaths rows W j) := List.filter_sublist
  have simple (j) : (pieces j).Nodup := (inside j).nodup (List.filter_sublist.nodup (ss _))
  have total : (∑ j, (pieces j).length) = ∑ i, (T i).card := by
    change (∑ j : Σ i : Fin p, Fin (blockCount (rows i).toFinset W),
      (pieces j).length) = _
    rw [Fintype.sum_sigma]
    exact sum_congr rfl fun i _ => MixedBlock.mass _ (ss i) _ (sub i) W
  have mass : (∑ j, (pieces j).length) ≤ M :=
    (sum_le_sum fun j _ => (inside j).length_le).trans
      ((splitListPaths_size rows ss W).trans_le upper)
  have legal : BridgeFree (Before pieces) 8 :=
    local_split ss (@meet) safe free (.inl off)
  have slots : 31*(univ : Finset (ListBlockIndex rows W)).card ≤ 39*p := by
    have cap := blockIndex_card_precise (fun i => (rows i).toFinset) pos
    simp only [Fintype.card_fin,List.toFinset_card_of_nodup (ss _)] at cap
    have few := River.slots hp long (Nat.div_mul_le_self M W)
    rw [card_univ]
    have lim := cap.trans (Nat.add_le_add_left (Nat.div_le_div_right (c:=W) upper) _)
    change Fintype.card (ListBlockIndex rows W) ≤ p + M/W at lim
    omega
  obtain ⟨B,_,fit,pay⟩ := trim_weights_ratio univ (fun j => (pieces j).length)
    (by decide : 31 ≤ 39) slots
  let out (j : B) := pieces j.val
  let K := ∑ j, (out j).length
  have eq : K = ∑ j ∈ B, (pieces j).length := B.sum_coe_sort (fun j => (pieces j).length)
  have cap : K ≤ M := eq.trans_le ((sum_le_sum_of_subset (subset_univ B)).trans mass)
  have ok : BridgeFree (Before out) 8 := by
    intro d size
    exact ⟨fun b => (legal size).false
      (b.mapPaths Subtype.val Subtype.val_injective (fun _ _ _ e => e))⟩
  have enough : (131/250:ℝ)*M ≤ K := by
    rw [← eq] at pay
    change 33*M + 50*tally rows W ≤ _ at gain
    have qa : 131*M ≤ 250*K := by omega
    have ra : (131:ℝ)*M ≤ 250*K := by exact_mod_cast qa
    linarith
  exact regularization_list_frozen_full_of_width_capped_rows out (fun j => simple j.val) ok
    hn hp dense (by omega) (by decide) (by simpa only [Fintype.card_coe] using fit)
    (fun j => (inside j.val).length_le.trans (localPathBlock_length _ (ss _) pos _))
    cap enough (by norm_num)

end OnlineReachabilityPreservers.River
