import OnlineReachabilityPreservers.FjordPartition

/-! Skip any one unoccupied slot per original row. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Fjord
open River Finset MixedBlock
local notation "Before" => SourceAudit.BeforeIn
variable {n p M W : ℕ} {rows : Fin p → List (Fin n)} {T : Fin p → Finset (Fin n)}

theorem spare (ss : ∀ i, (rows i).Nodup)
    (sub : ∀ i, T i ⊆ (rows i).toFinset)
    (legal : BridgeFree (Before (marked rows W T)) 8)
    (skip : ∀ i, ∃ b : Fin (blockCount (rows i).toFinset W),
      ∀ x ∈ T i, (rows i).idxOf x/W ≠ b.val) (pos : 0 < W)
    (upper : (∑ i, (rows i).length) ≤ M) :
    ∃ A : Finset (ListBlockIndex rows W), A.card*W ≤ M ∧
      ∃ pieces : A → List (Fin n), (∀ j, (pieces j).Nodup) ∧ BridgeFree (Before pieces) 8 ∧
        (∀ j, (pieces j).length ≤ W) ∧ (∑ j, (pieces j).length) = ∑ i, (T i).card := by
  classical
  let J := ListBlockIndex rows W
  choose b miss using skip
  let first : Fin p → J := fun i => ⟨i,b i⟩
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
    exact miss i x hit eq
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


theorem apply_spare (ss : ∀ i, (rows i).Nodup)
    (sub : ∀ i, T i ⊆ (rows i).toFinset)
    (legal : BridgeFree (Before (marked rows (4*M/p) T)) 8)
    (skip : ∀ i, ∃ b : Fin (blockCount (rows i).toFinset (4*M/p)),
      ∀ x ∈ T i, (rows i).idxOf x/(4*M/p) ≠ b.val)
    (hn : 0 < n) (hp : 0 < p) (dense : 8*n ≤ M) (long : 8*p ≤ M)
    (upper : (∑ i, (rows i).length) ≤ M) (share : 97*M ≤ 300*∑ i, (T i).card) :
    Result n p M := by
  have pos : 0 < 4*M/p := Nat.div_pos (by omega) hp
  obtain ⟨A,fit,pieces,nd,ok,width,mass⟩ := spare ss sub legal skip pos upper
  have cap : (∑ j, (pieces j).length) ≤ M := by
    rw [mass]
    apply le_trans _ upper
    exact sum_le_sum fun i _ => (card_le_card (sub i)).trans_eq (List.toFinset_card_of_nodup (ss i))
  exact clean pieces nd ok hn hp dense long (by simpa only [Fintype.card_coe] using fit)
    width cap (by rw [mass]; exact share)

end OnlineReachabilityPreservers.Fjord
