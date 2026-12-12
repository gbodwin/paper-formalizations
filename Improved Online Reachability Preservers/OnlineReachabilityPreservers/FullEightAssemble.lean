import OnlineReachabilityPreservers.FullEightCapacity

/-! Assemble the pieces across parents, then trim within the two budgets. -/
set_option autoImplicit false
namespace OnlineReachabilityPreservers
open Finset
local notation "Before" => SourceAudit.BeforeIn
open scoped Sigma.Lex

theorem EightRanked.assemble {n p M t : ℕ} {kept : Fin p → List (Fin n)}
    {f : Fin p → Fin n → ℕ} (ranked : EightRanked kept f)
    (nd : ∀ i, (kept i).Nodup)
    (unique : ∀ ⦃i j x y⦄, i ≠ j → x ∈ kept i → x ∈ kept j →
      y ∈ kept i → y ∈ kept j → x = y)
    (safe : NoDirectedComparisonTriangle kept) (free : BridgeFree (Before kept) 8)
    (hn : 0 < n) (hp : 0 < p) (dense : n ≤ M) (long : p ≤ M)
    (mass : (∑ i, (kept i).length) = M)
    (ht : 0 < t) (size : ∀ i, (kept i).length/(M/p) < 2^(t*t)) :
    ∃ v ≤ n, ∃ q ≤ p, ∃ clean : Fin q → List (Fin v),
      (∀ i, (clean i).Nodup) ∧ BridgeFree (Before clean) 8 ∧
      M ≤ (16*((3200*t)*(4*6420)))*(∑ i, (clean i).length) ∧
      (∑ i, (clean i).length) ≤ M ∧ listOutputAverageCaps clean := by
  have upper := mass.le
  obtain ⟨W,wide,m,c,cover,cost,pack⟩ := landing_select kept nd ranked hp long mass ht size
  choose q bound outer parts contiguous sub width retained sep using pack
  let J := Σₗ i : Fin p, Fin (q i)
  let parent (j : J) := j.fst
  let enclose (j : J) := outer j.fst j.snd
  let pieces (j : J) := parts j.fst j.snd
  have intervals : DisjointContiguousPieces kept enclose parent := by
    refine ⟨fun j => (contiguous j.fst).1 j.snd,?_⟩
    rintro ⟨i,a⟩ ⟨j,b⟩ x ne same
    change i = j at same
    subst j
    exact @(contiguous i).2 a b x (fun e => ne (by subst b; rfl)) rfl
  have inside (i) (j) : (parts i j).Sublist (kept i) := by
    obtain ⟨lo,hi,h⟩ := (contiguous i).1 j
    refine (sub i j).trans ?_
    change outer i j = listIndexInterval (kept i) lo hi at h
    rw [h]
    exact List.filter_sublist
  have below (j : J) : (pieces j).Sublist (kept (parent j)) := inside _ _
  have disj (i) {a b : Fin (q i)} {x} (ne : a ≠ b) (ha : x ∈ parts i a)
      (hb : x ∈ parts i b) : False :=
    (contiguous i).2 ne rfl ((sub i a).subset ha) ((sub i b).subset hb)
  have legal : BridgeFree (Before pieces) 8 := by
    refine ranked.split nd (@unique) safe free intervals (fun j => sub j.fst j.snd) ?_
    rintro ⟨i,a⟩ ⟨j,b⟩ u x y v ne same
    change i = j at same
    subst j
    exact @sep i a b u x y v (fun e => ne (by subst b; rfl))
  have total : (∑ j, (pieces j).length) = ∑ i, ∑ j, (parts i j).length := by
    rw [Fintype.sum_equiv (ofLex : J ≃ (Σ i : Fin p, Fin (q i))) (fun j => (pieces j).length) (fun j => (parts j.fst j.snd).length) (fun _ => rfl),
      Fintype.sum_sigma]
  have keep := sum_le_sum (s := univ) fun i _ => retained i
  rw [← mul_sum,← total] at keep
  have room : Fintype.card J * W ≤ 6420 * ∑ j, (pieces j).length := by
    simp only [J,Fintype.card_lex,Fintype.card_sigma,Fintype.card_fin,sum_mul]
    have h := sum_le_sum (s := univ) fun i _ => bound i
    rw [sum_add_distrib,← mul_sum] at h
    exact h.trans ((Nat.add_le_add cost le_rfl).trans ((show 640*(∑ i, m i) + 2*(∑ i, m i) = 642*(∑ i, m i) by ring).le.trans ((Nat.mul_le_mul_left 642 keep).trans_eq (by ring))))
  refine fullEight_capacity_trim (r := 3200*t) pieces
    (fun j => (below j).nodup (nd _)) legal hn hp dense long wide (by decide : 0 < 6420)
    room (fun j => width j.fst j.snd) ?_ ?_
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

end OnlineReachabilityPreservers
