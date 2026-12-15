import OnlineReachabilityPreservers.RungsWidth
import OnlineReachabilityPreservers.RungsTrim
import OnlineReachabilityPreservers.RowBandCleaning

/-! Concatenate in parent order before choosing a common prefix length. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers.Rungs
open Finset
local notation "Before" => SourceAudit.BeforeIn
open scoped Sigma.Lex

/-- The packing can use unmarked positions too. The marked subset
certifies the size of the available classes at the selected width. -/
theorem output {n p t M : ℕ} (kept : Fin p → List (Fin n))
    (nd : ∀ i, (kept i).Nodup) (ok : HalfBridgeFree (Before kept) 6)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j → y ∈ kept i → y ∈ kept j → x = y)
    (safe : ∀ P z B, ¬ SharedDeparture kept P z B)
    (hn : 0<n) (hp : 0<p) (dense : n≤M) (long : p≤M)
    (upper : (∑ i, (kept i).length) ≤ M)
    (T : Fin p → Finset (Fin n)) (sub : ∀ i, T i ⊆ (kept i).toFinset)
    (big : M ≤ 20*∑ i, (T i).card) (ht : 0 < t)
    (no : ¬ Chain (ceiling kept (M/p)) (levels kept (M/p) T) t t t) :
    RowBand.Clean n p 6 M (loss t) := by
  obtain ⟨W,wide,m,c,cover,overhead,cost,pack⟩ := select_width nd ok unique safe hp long upper sub big ht no
  choose q bound parts inside disj width retained arc river using pack
  let J := Σₗ i : Fin p, Fin (q i)
  let parent (j : J) := j.fst
  let pieces (j : J) := parts j.fst j.snd
  have below (j : J) : (pieces j).Sublist (kept (parent j)) := inside _ _
  have mono : Monotone parent := by
    rintro ⟨i,a⟩ ⟨j,b⟩ h
    rcases Sigma.Lex.le_def.mp h with lt | ⟨eq,_⟩
    · exact lt.le
    · exact eq.le
  have separate {starts : (Fin p → List (Fin n)) → Fin p → Fin n → Fin n → Prop}
      (test : ∀ i, RowScoreSeparated kept (parts i) (fun _ => i) starts) :
      RowScoreSeparated kept pieces parent starts := by
    rintro ⟨i,a⟩ ⟨j,b⟩ x y z w ne same
    change i = j at same
    subst j
    exact @test i a b x y z w
      (fun eq => ne (by subst b; rfl)) rfl
  have legal : HalfBridgeFree (Before pieces) 6 := by
    refine halfSixFree_of_row_scores parent mono
      (fun {j _ _} h => listBefore_of_sublist (paths := fun j => kept (parent j)) (cut := pieces) (nd _) (below j) h) ?_ ok
      (fun {_ _ _ _} ne => unique ne) safe (separate arc) (separate river)
    rintro ⟨i,a⟩ ⟨j,b⟩ x ne same
    change i = j at same
    subst j
    exact disj i (a := a) (b := b) (x := x) (fun eq => ne (by subst b; rfl))
  have total : (∑ j, (pieces j).length) = ∑ i, ∑ j, (parts i j).length := by
    rw [Fintype.sum_equiv (ofLex : J ≃ (Σ i : Fin p, Fin (q i))) (fun j => (pieces j).length) (fun j => (parts j.fst j.snd).length) (fun _ => rfl),
      Fintype.sum_sigma]
  have keep := sum_le_sum (s := univ) fun i _ => retained i
  rw [← mul_sum,← total] at keep
  have room : Fintype.card J * W ≤ 64100 * ∑ j, (pieces j).length := by
    simp only [J,Fintype.card_lex,Fintype.card_sigma,Fintype.card_fin,sum_mul]
    have h := sum_le_sum (s := univ) fun i _ => bound i
    rw [sum_add_distrib,← mul_sum] at h
    exact h.trans ((Nat.add_le_add cost le_rfl).trans ((show 1280*(∑ i, m i) + 2*(∑ i, m i) = 1282*(∑ i, m i) by ring).le.trans ((Nat.mul_le_mul_left 1282 keep).trans_eq (by ring))))
  have count : Fintype.card J * W ≤ 8*M + 100*∑ j, (pieces j).length := by
    simp only [J,Fintype.card_lex,Fintype.card_sigma,Fintype.card_fin,sum_mul]
    have h := sum_le_sum (s := univ) fun i _ => bound i
    rw [sum_add_distrib,← mul_sum] at h
    rw [total];omega
  refine trim pieces (fun j => (below j).nodup (nd _)) legal hn hp dense long
    wide ht count room (fun j => width j.fst j.snd) ?_ ?_
  · exact cover.trans ((Nat.mul_le_mul_left _ keep).trans_eq (by ring))
  · rw [total]
    refine le_trans (sum_le_sum ?_) upper
    intro i _
    let marks (j : Fin (q i)) := (parts i j).toFinset
    have sep : (↑(univ : Finset (Fin (q i))) : Set (Fin (q i))).PairwiseDisjoint marks := by
      intro a _ b _ ne
      exact disjoint_left.mpr fun _ ha hb => disj i ne (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)
    have within : univ.biUnion marks ⊆ (kept i).toFinset := by
      intro x hx
      obtain ⟨j,_,on⟩ := mem_biUnion.mp hx
      exact List.mem_toFinset.mpr ((inside i j).subset (List.mem_toFinset.mp on))
    have h := card_le_card within
    rw [card_biUnion sep,List.toFinset_card_of_nodup (nd i)] at h
    simpa only [marks,List.toFinset_card_of_nodup ((inside i _).nodup (nd i))] using h

end OnlineReachabilityPreservers.Rungs
