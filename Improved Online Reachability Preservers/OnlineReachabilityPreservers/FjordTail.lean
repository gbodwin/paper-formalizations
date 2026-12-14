import OnlineReachabilityPreservers.FjordSpare

/-! For unmarked positions the final slot is expendable. Its cost is
bounded by the sum of the row-length residues at the chosen width. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Fjord
open River MixedBlock Finset
local notation "Before" => SourceAudit.BeforeIn
variable {n p W M K : ℕ} {rows : Fin p → List (Fin n)}

theorem selection_bound (ss : ∀ i, (rows i).Nodup)
    (hn : 0 < n) (hp : 0 < p) (dense : 8*n ≤ M) (long : 8*p ≤ M)
    (upper : (∑ i, (rows i).length) ≤ M) (fail : ¬ Result n p M)
    (sel : Selection rows (4*M/p) K) : 300*K < 97*M := by
  obtain ⟨T,sub,legal,count,cross⟩ := sel
  by_contra! share
  apply fail
  apply apply_spare ss sub legal _ hn hp dense long upper (by rw [count]; exact share)
  intro i
  refine ⟨⟨0,Nat.succ_pos _⟩,?_⟩
  intro x on eq
  obtain ⟨_,_,_,_,_,lt⟩ := cross i x on
  rw [eq] at lt
  exact Nat.not_lt_zero _ lt

def completeMass (rows : Fin p → List (Fin n)) (W : ℕ) : ℕ :=
  ∑ i, ((rows i).length/W)*W

theorem tail_bound (ss : ∀ i, (rows i).Nodup) (meet : LinearMeet rows)
    (safe : NoDirectedComparisonTriangle rows) (free : BridgeFree (Before rows) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : 8*n ≤ M) (long : 8*p ≤ M)
    (upper : (∑ i, (rows i).length) ≤ M) (fail : ¬ Result n p M) :
    300*completeMass rows (4*M/p) < 97*M + 300*tally rows (4*M/p) := by
  classical
  let W := 4*M/p
  have pos : 0 < W := Nat.div_pos (by omega) hp
  obtain ⟨C,sub,off,count⟩ := River.complement rows ss W
  let k (i) := (rows i).length/W*W
  let A (i) := ((rows i).take (k i)).toFinset
  let T (i) := C i ∩ A i
  have inside (i) : T i ⊆ C i := inter_subset_left
  have incl (i) : T i ⊆ (rows i).toFinset := (inside i).trans (sub i)
  have small : 300*(∑ i, (T i).card) < 97*M := by
    by_contra! share
    apply fail
    apply apply_spare ss incl (local_split ss (@meet) safe free
      (.inl fun i x h => off i x (inside i h))) _ hn hp dense long upper share
    intro i
    refine ⟨⟨(rows i).length/W,by unfold blockCount; rw [List.toFinset_card_of_nodup (ss i)]
                                  exact Nat.lt_succ_self _⟩,?_⟩
    intro x h
    have mem := List.mem_toFinset.mp (incl i h)
    have lt : (rows i).idxOf x < k i :=
      (List.mem_take_iff_idxOf_lt mem).mp (List.mem_toFinset.mp (mem_inter.mp h).2)
    exact ((Nat.div_lt_iff_lt_mul pos).mpr lt).ne
  have sum : (∑ i, (C i).card) + completeMass rows W ≤
      (∑ i, (rows i).length) + ∑ i, (T i).card := by
    unfold completeMass
    rw [← sum_add_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro i _
    have ac : (A i).card = k i := by
      rw [show A i = ((rows i).take (k i)).toFinset from rfl,
        List.toFinset_card_of_nodup (ss i).take,List.length_take,
        min_eq_left (Nat.div_mul_le_self ..)]
    have bound : (C i ∪ A i).card ≤ (rows i).length := by
      rw [← List.toFinset_card_of_nodup (ss i)]
      exact card_le_card (union_subset (sub i)
        (fun _ h => List.mem_toFinset.mpr (List.mem_of_mem_take (List.mem_toFinset.mp h))))
    change (C i).card + k i ≤ _ + (C i ∩ A i).card
    rw [← ac,← card_union_add_card_inter]
    exact Nat.add_le_add_right bound _
  change 300*completeMass rows W < 97*M + 300*tally rows W
  omega

end OnlineReachabilityPreservers.Fjord
