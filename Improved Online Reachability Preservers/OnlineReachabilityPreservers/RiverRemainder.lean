import OnlineReachabilityPreservers.RiverColumn

/-! Every marked position is outside its initial block. The empty
initial slots need not be charged against the lower length bound. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.River
open Finset MixedBlock
local notation "Before" => SourceAudit.BeforeIn
variable {n p M W : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}

theorem remainder_double (ss : ∀ i, (rows i).Nodup) (meet : LinearMeet rows)
    (safe : NoDirectedComparisonTriangle rows) (free : BridgeFree (Before rows) 8)
    (sub : ∀ i, T i ⊆ (rows i).toFinset) (cross : ∀ i, ∀ x ∈ T i, Crossing rows W i x)
    (localTest : AvoidDouble rows W T) (pos : 0 < W)
    (upper : (∑ i, (rows i).length) ≤ M) :
    ∃ A : Finset (ListBlockIndex rows W), A.card*W ≤ M ∧
      ∃ pieces : A → List (Fin n), (∀ j, (pieces j).Nodup) ∧ BridgeFree (Before pieces) 8 ∧
        (∀ j, (pieces j).length ≤ W) ∧ (∑ j, (pieces j).length) = ∑ i, (T i).card := by
  classical
  let J := ListBlockIndex rows W
  let first : Fin p → J := fun i => ⟨i,0,Nat.succ_pos _⟩
  let A := univ \ (univ.image first)
  have inj : Function.Injective first := fun _ _ eq => congrArg Sigma.fst eq
  have fit : A.card * W ≤ M := by
    have cap := blockIndex_card_precise (fun i => (rows i).toFinset) pos
    simp only [Fintype.card_fin,List.toFinset_card_of_nodup (ss _)] at cap
    have small : A.card ≤ M / W := by
      unfold A
      rw [card_sdiff_of_subset (subset_univ _),card_image_of_injective _ inj,card_univ,card_univ,
        Fintype.card_fin]
      apply Nat.sub_le_iff_le_add.mpr
      refine cap.trans ?_
      rw [add_comm]
      exact Nat.add_le_add_right (Nat.div_le_div_right upper) _
    exact (Nat.mul_le_mul_right W small).trans (Nat.div_mul_le_self ..)
  let all := marked rows W T
  let pieces (j : A) := all j.val
  have inside (j) : (all j).Sublist (splitListPaths rows W j) := List.filter_sublist
  have legal : BridgeFree (Before all) 8 :=
    split_of_avoid_double ss (@meet) safe free (.inr ⟨cross,localTest⟩)
  have valid : BridgeFree (Before pieces) 8 := by
    intro d size
    exact ⟨fun b => (legal size).false
      (b.mapPaths Subtype.val Subtype.val_injective (fun _ _ _ e => e))⟩
  refine ⟨A,fit,pieces,fun j => (inside j.val).nodup (List.filter_sublist.nodup (ss _)),valid,
    fun j => (inside j.val).length_le.trans (localPathBlock_length _ (ss _) pos _),?_⟩
  have empty (i) : all (first i) = [] := by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x on
    obtain ⟨_,eq,hit⟩ := mem_marked.mp on
    obtain ⟨_,_,_,_,_,lt⟩ := cross _ _ hit
    rw [eq] at lt
    exact (Nat.not_lt_zero _ lt)
  have eq : (∑ j, (pieces j).length) = ∑ j, (all j).length := by
    rw [show (∑ j, (pieces j).length) = ∑ j ∈ A, (all j).length from
      A.sum_coe_sort (fun j => (all j).length)]
    apply sum_subset (subset_univ A)
    intro j m off
    obtain ⟨i,_,rfl⟩ := mem_image.mp (by
      by_contra bad
      exact off (mem_sdiff.mpr ⟨m,bad⟩) : j ∈ univ.image first)
    rw [empty,List.length_nil]
  rw [eq]
  change (∑ j : Σ i : Fin p, Fin (blockCount (rows i).toFinset W), (all j).length) = _
  rw [Fintype.sum_sigma]
  exact sum_congr rfl fun i _ => MixedBlock.mass _ (ss i) _ (sub i) W

theorem remainder (ss : ∀ i, (rows i).Nodup) (meet : LinearMeet rows)
    (safe : NoDirectedComparisonTriangle rows) (free : BridgeFree (Before rows) 8)
    (sub : ∀ i, T i ⊆ (rows i).toFinset) (cross : ∀ i, ∀ x ∈ T i, Crossing rows W i x)
    (localTest : LocalReserve rows W T) (pos : 0 < W)
    (upper : (∑ i, (rows i).length) ≤ M) :
    ∃ A : Finset (ListBlockIndex rows W), A.card*W ≤ M ∧
      ∃ pieces : A → List (Fin n), (∀ j, (pieces j).Nodup) ∧ BridgeFree (Before pieces) 8 ∧
        (∀ j, (pieces j).length ≤ W) ∧ (∑ j, (pieces j).length) = ∑ i, (T i).card := by
  exact remainder_double ss meet safe free sub cross localTest.avoid pos upper

end OnlineReachabilityPreservers.River
