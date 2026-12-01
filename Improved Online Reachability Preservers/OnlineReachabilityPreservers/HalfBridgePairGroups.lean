import OnlineReachabilityPreservers.IntersectionOrder

/-! An ordered construction with groups shared by two rows. -/

namespace OnlineReachabilityPreservers

variable {I V : Type*} [LinearOrder I]

private def pairGroupOwner (pair : I × I) (row : I) : Prop := row=pair.1 ∨ row=pair.2

private theorem pairGroupFirst_le {left right : I × I} (before : toLex left≤toLex right) : left.1≤right.1 := by
  rcases lt_or_eq_of_le before with earlier | same
  · rcases Prod.Lex.toLex_lt_toLex.mp earlier with first | ⟨first,_⟩
    · exact first.le
    · exact first.le
  · exact (congrArg (fun p : I ×ₗ I => (ofLex p).1) same).le

private theorem pairGroupSecond_le {left right : I × I} (before : toLex left≤toLex right)
    (first : left.1=right.1) : left.2≤right.2 := by
  rcases lt_or_eq_of_le before with earlier | same
  · rcases Prod.Lex.toLex_lt_toLex.mp earlier with smaller | ⟨_,second⟩
    · exact (smaller.ne first).elim
    · exact second.le
  · exact (congrArg (fun p : I ×ₗ I => (ofLex p).2) same).le

private theorem pairGroupOrderedOwners {pair : I × I} {a b : I} (ordered : pair.1<pair.2)
    (earlier : a<b) (left : pairGroupOwner pair a) (right : pairGroupOwner pair b) : pair=(a,b) := by
  rcases left with first | first <;> rcases right with second | second
  · exact (earlier.ne (first.trans second.symm)).elim
  · exact Prod.ext first.symm second.symm
  · rw [first,second] at earlier
    exact (earlier.not_gt ordered).elim
  · exact (earlier.ne (first.trans second.symm)).elim

private theorem pairGroupsUpperEndpoint_le {left right : I × I} {river row : I}
    (ordered : right.1<right.2) (before : toLex left≤toLex right)
    (above : river≤left.2) (below : right.1<river)
    (ownerLeft : pairGroupOwner left row) (ownerRight : pairGroupOwner right row) : left.2≤right.2 := by
  rcases ownerLeft with a | a <;> rcases ownerRight with b | b
  · exact pairGroupSecond_le before (a.symm.trans b)
  · have tooSmall : right.1<left.1 := ordered.trans_eq (b.symm.trans a)
    exact (tooSmall.not_ge (pairGroupFirst_le before)).elim
  · have impossible : river≤right.1 := above.trans (a.symm.trans b).le
    exact (below.not_ge impossible).elim
  · exact (a.symm.trans b).le

/-- Rows can share many vertices in a block. With lexicographic order on the endpoint pairs of
groups, every bridge with an earlier final arc would have to stay in one group. -/
theorem halfBridgeFree_of_pair_group_order {before : I → V → V → Prop} (group : V → I × I)
    (ordered : ∀ v,(group v).1<(group v).2)
    (owns : ∀ {r x y},before r x y →
      (r=(group x).1 ∨ r=(group x).2) ∧ (r=(group y).1 ∨ r=(group y).2))
    (advances : ∀ {r x y},before r x y → toLex (group x)≤toLex (group y))
    (reverseWithin : ∀ {a b x y},a≠b → group x=group y → before a x y → before b x y → False)
    (cutoff : ℕ) : HalfBridgeFree before cutoff := by
  intro k _ bridge earlier
  let pair (i : Fin (k+2)) := group (bridge.vertex i)
  let root := bridge.river
  let tail := Fin.last (k+1)
  have steps : Monotone (fun i => toLex (pair i)) :=
    Fin.monotone_iff_le_succ.mpr fun i => advances (bridge.arcStep i)
  have lastPair : pair tail=(bridge.arc (Fin.last k),root) :=
    pairGroupOrderedOwners (ordered (bridge.vertex tail)) earlier (owns (bridge.arcStep (Fin.last k))).2
      (owns bridge.riverStep).2
  have low (i : Fin (k+2)) : (pair i).1<root := by
    have relation := pairGroupFirst_le (steps (Fin.le_last i))
    change (pair i).1≤(pair tail).1 at relation
    rw [lastPair] at relation
    exact relation.trans_lt earlier
  have firstHigh : (pair 0).2=root :=
    ((owns bridge.riverStep).1.resolve_left ((low 0).ne')).symm
  have high (i : Fin (k+2)) : root≤(pair i).2 := by
    induction i using Fin.induction with
    | zero => exact firstHigh.ge
    | succ j seen =>
      have owners := owns (bridge.arcStep j)
      exact seen.trans (pairGroupsUpperEndpoint_le (ordered (bridge.vertex j.succ)) (advances (bridge.arcStep j))
        seen (low j.succ) owners.1 owners.2)
  have increasing : Monotone (fun i => (pair i).2) :=
    Fin.monotone_iff_le_succ.mpr fun i =>
      pairGroupsUpperEndpoint_le (ordered (bridge.vertex i.succ)) (advances (bridge.arcStep i))
        (high i.castSucc) (low i.succ) (owns (bridge.arcStep i)).1 (owns (bridge.arcStep i)).2
  have top (i : Fin (k+2)) : (pair i).2=root := by
    have relation := increasing (Fin.le_last i)
    change (pair i).2≤(pair tail).2 at relation
    rw [lastPair] at relation
    exact le_antisymm relation (high i)
  have left (i : Fin (k+1)) : (pair i.castSucc).1=bridge.arc i :=
    ((owns (bridge.arcStep i)).1.resolve_right (fun h =>
      bridge.river_ne_arc i ((top i.castSucc).symm.trans h.symm))).symm
  have right (i : Fin (k+1)) : (pair i.succ).1=bridge.arc i :=
    ((owns (bridge.arcStep i)).2.resolve_right (fun h =>
      bridge.river_ne_arc i ((top i.succ).symm.trans h.symm))).symm
  have sameGroup (i : Fin (k+2)) : pair i=pair 0 := by
    induction i using Fin.induction with
    | zero => rfl
    | succ j prior =>
      have second : (pair j.succ).2=(pair j.castSucc).2 := (top j.succ).trans (top j.castSucc).symm
      exact (Prod.ext ((right j).trans (left j).symm) second).trans prior
  have arcSame : bridge.arc 0=bridge.arc (Fin.last k) := by
    have first : (pair 0).1=bridge.arc 0 := left 0
    calc
      _ = (pair 0).1 := first.symm
      _ = (pair tail).1 := congrArg Prod.fst (sameGroup tail).symm
      _ = _ := (congrArg Prod.fst lastPair)
  have zeroComparison := congrArg Fin.val (bridge.distinctArcs arcSame)
  have zero : k=0 := by simpa using zeroComparison.symm
  subst k
  exact reverseWithin (bridge.river_ne_arc 0) (sameGroup tail).symm bridge.riverStep (bridge.arcStep 0)

end OnlineReachabilityPreservers
